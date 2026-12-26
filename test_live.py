import unittest
from live import REPO, queue, reviewed, pin, stamp

def pull(n=23,sha="a",draft=False,base="main",repo=REPO):
    return dict(number=n,user={"login":"tester"},head={"sha":sha*40,"repo":{"full_name":repo}},
                base={"ref":base},draft=draft)

class TestQueue(unittest.TestCase):
    def test_sources(self):
        a,b=pull(),pull(24)
        pins=[pin(a),pin(b)]
        self.assertEqual(reviewed(list(map(stamp,pins)),[a,b]),pins)

    def test_reject(self):
        tag=stamp(pin(pull()))
        for ps in [[],[pull(24)],[pull(sha="b")],[pull(draft=True)],[pull(repo="elsewhere")],[pull(base="progress")]]:
            with self.assertRaises(ValueError):reviewed([tag],ps)
        for args in [[tag,tag],[tag.replace("tester","abc")],[tag[:-1]],["23:x:HEAD"]]:
            with self.assertRaises(ValueError):reviewed(args,[pull()])

    def test_queue(self):
        rows=[dict(sources=[pin(pull())])]
        items=list(queue([pull(),pull(sha="b"),pull(draft=True,sha="c")],
                         [{"pull_request":{}},{"number":5,"updated_at":"2026-12-26"}],rows))
        self.assertEqual(len(items),4)
        for text,entry in zip(["Issue #5","已记录来源","待独立核验","草稿"],items):
            self.assertIn(text,entry)
if __name__=="__main__":unittest.main()
