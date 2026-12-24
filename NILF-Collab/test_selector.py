import unittest
from dataclasses import replace
from tempfile import TemporaryDirectory
from pathlib import Path
from selector import Score, Proposal, choose, digest, enumerate_plans, export_overlay, PREFIX

class TestTournament(unittest.TestCase):
    def setUp(self):
        self.ma,self.mb,self.mc=[PREFIX[0]+n for n in 'ABC']
        self.base={m:digest(m.encode()) for m in (self.ma,self.mb,self.mc)}
        self.a=Proposal('1','a',('lemma-7',),{self.ma:digest(b'a')})
        self.b=Proposal('2','b',('lemma-5',),{self.mb:digest(b'b')})
        self.c=Proposal('3','c',('lemma-7',),{self.mc:digest(b'c')})
        self.old=Score(100,180,110)
    def plans(self,*ps):
        return list(enumerate_plans(self.base,'base','rules',ps))
    def test_exclusive_target(self):
        self.assertEqual(len(self.plans(self.a,self.c)),2)
    def test_file_collision(self):
        self.assertEqual(len(self.plans(self.a,replace(self.b,edits=self.a.edits))),2)
    def test_joint_win_when_singletons_fail(self):
        a,b,ab=self.plans(self.a,self.b)
        p,s,u=choose(self.old,[a,b,ab],{a.key:None,b.key:Score(105,180,110),ab.key:Score(80,155,90)})
        self.assertEqual((p.names,u),(('1','2'),[]))
    def test_verified_together_can_be_worse_than_one(self):
        a,b,ab=self.plans(self.a,self.b)
        winner=choose(self.old,[a,b,ab],{a.key:Score(88,170,98),b.key:Score(92,159,102),
                                                ab.key:Score(97,162,107)})[0]
        self.assertEqual(winner,a)
    def test_do_not_add_savings(self):
        a,b,ab=self.plans(self.a,self.b)
        winner,_,pend=choose(self.old,[a,b,ab],{a.key:Score(95,174,105),b.key:Score(98,150,108)})
        self.assertEqual((winner,pend),(a,[ab.names]))
    def test_stale_or_changed_rules(self):
        a,=self.plans(self.a)
        keys={a.key:Score(88,170,98)}
        for commit,rules,p in [('new','rules',self.a),('base','new',self.a),('base','rules',replace(self.a,head='new'))]:
            self.assertIsNone(choose(self.old,enumerate_plans(self.base,commit,rules,[p]),keys)[0])
    def test_blocked_scope(self):
        for name in ['MathGenome.Internal.ExponentialMapsRigidity.Specs.F','Outside',self.ma+'.../F']:
            with self.assertRaises(ValueError):
                self.plans(replace(self.a,edits={name:digest(b'new')}))
    def test_no_regression(self):
        for score in [self.old,Score(90,181,105),Score(101,120,109),Score(90,179,111)]:
            self.assertFalse(score.improves(self.old))
        self.assertTrue(Score(100,175,110).improves(self.old))
    def test_needs(self):
        self.assertEqual([x.names for x in self.plans(self.a,replace(self.b,needs=('1',)))],[('1',),('1','2')])
    def test_bad_blob(self):
        a,=self.plans(self.a)
        with TemporaryDirectory() as t, self.assertRaises(ValueError):
            export_overlay(a,self.base,{digest(b'a'):b'wrong'},Path(t)/'overlay')
    def test_order_and_cap(self):
        self.assertEqual(self.plans(self.a,self.b),self.plans(self.b,self.a))
        with self.assertRaises(ValueError):
            self.plans(*(replace(self.a,name=str(i)) for i in range(7)))
if __name__=='__main__':
    unittest.main()
