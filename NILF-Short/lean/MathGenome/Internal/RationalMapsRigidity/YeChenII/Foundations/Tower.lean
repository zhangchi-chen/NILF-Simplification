import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Tower
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.PathSpace
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LoopSeparation
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Topology
open scoped ContinuousMap unitInterval

namespace YeChenII

open DiskSpec CoverdefsSpec LoopSeparationSpec LiftSpec PathSpaceSpec TowerSpec
open P202Specs.Topology
open P202.Topology.SubgroupCoverConstruction

open private semilocal locally_path_connected disk_small disk_coverNeighborhood
  mem_chart_target plane_domain countable_loop_classes
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.PathSpace
open private holomorphic_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift

namespace Tower

private theorem id_cover {U : Set S} (hU : IsOpen U) :
    IsUnbranchedHolomorphicCover U U id := by
  refine ⟨holomorphic_id (B := .sphere) hU, hU, ⟨mapsTo_id _, surjective_id, ?_⟩, ?_⟩
  · change IsCoveringMap (id : U → U)
    intro x
    have hh : IsEvenlyCovered (id : U → U) x PUnit.{1} :=
      ⟨inferInstance, univ, trivial, isOpen_univ, isOpen_univ.preimage continuous_id,
        (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩
    exact hh.to_isEvenlyCovered_preimage
  · intro x hx
    exact ⟨U, U, id, hU, hU, hx, hx, Subset.rfl, Subset.rfl, mapsTo_id _, mapsTo_id _,
      fun _ _ => rfl, fun _ _ => rfl, holomorphic_id (B := .sphere) hU⟩

private theorem composite_cover {V U : Set S} {p : S → S}
    (h : FiniteComposite V U p) (hU : IsOpen U) :
    IsUnbranchedHolomorphicCover V U p := by
  induction h with
  | id => exact id_cover hU
  | step _ _ hr _ ih =>
    exact Lift.holomorphic_cover_comp (A := .sphere) (E := .sphere) (B := .sphere) hr (ih hU)

private theorem composite_comp {W V U : Set S} {r p : S → S}
    (hr : FiniteComposite W V r) (hp : FiniteComposite V U p) :
    FiniteComposite W U (p ∘ r) := by
  induction hr with
  | id => exact hp
  | @step A B C k j hC hO hcov _ ih =>
    change FiniteComposite C U ((p ∘ k) ∘ j)
    exact FiniteComposite.step hC hO hcov (ih hp)

private structure PointedCover {U : Set S} (u : U) where
  domain : Set S
  isOpen_domain : IsOpen domain
  isConnected_domain : IsConnected domain
  omitsThree_domain : OmitsThree domain
  point : domain
  map : S → S
  composite : FiniteComposite domain U map
  map_point : map point.val = u.val

private theorem PointedCover.cover {U : Set S} {u : U} (P : PointedCover u)
    (hU : IsOpen U) : IsUnbranchedHolomorphicCover P.domain U P.map :=
  composite_cover P.composite hU

private def PointedCover.project {U : Set S} {u : U} (P : PointedCover u)
    (hU : IsOpen U) : P.domain → U :=
  fun x => ⟨P.map x.val, (P.cover hU).2.2.1.choose x.property⟩

private theorem PointedCover.topCover {U : Set S} {u : U} (P : PointedCover u)
    (hU : IsOpen U) : SurjectiveCover (P.project hU) :=
  (P.cover hU).2.2.1.choose_spec

private theorem PointedCover.project_point {U : Set S} {u : U} (P : PointedCover u)
    (hU : IsOpen U) : P.project hU P.point = u :=
  Subtype.ext P.map_point

private def PointedCover.identity {U : Set S} (u : U) (hU : IsOpen U) (hC : IsConnected U)
    (hO : OmitsThree U) : PointedCover u :=
  ⟨U, hU, hC, hO, u, id, .id U, rfl⟩

private abbrev PointedCover.comp {U : Set S} {u : U} (P : PointedCover u)
    (R : PointedCover P.point) : PointedCover u :=
  ⟨R.domain, R.isOpen_domain, R.isConnected_domain, R.omitsThree_domain, R.point,
    P.map ∘ R.map, composite_comp R.composite P.composite, (congrArg P.map R.map_point).trans P.map_point⟩

private theorem PointedCover.project_comp {U : Set S} {u : U} (P : PointedCover u)
    (R : PointedCover P.point) (hU : IsOpen U) :
    (P.comp R).project hU = P.project hU ∘ R.project P.isOpen_domain :=
  rfl

open private InGeneralPosition realLift_polygonal closedPath coincidencePairs_subset
  inGeneralPosition_of_closed_lift regular_return_in_general_position
  chart_return_of_regular_representative cover_step_of_odd_return
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LoopSeparation

private theorem minimal_lift {U : Set S} {u : U} (hU : IsOpen U)
    (hC : IsConnected U) (hO : OmitsThree U) (a : Path u u)
    (hf : (coincidencePairs a).Finite) (hg : InGeneralPosition U a.toContinuousMap) :
    ∃ (R : PointedCover u) (γ : C(I, R.domain)), R.project hU ∘ γ = a ∧ γ 0 = R.point ∧
      (γ 0 = γ 1 → (coincidencePairs γ).Finite ∧ InGeneralPosition R.domain γ ∧
        ∀ (W : Set S) (η : C(I, W)), CoverStep R.domain γ W η →
          sphereInfty ∉ W → ¬ coincidencePairs η ⊂ coincidencePairs γ) := by
  classical
  let good (n : ℕ) := ∃ (R : PointedCover u) (γ : C(I, R.domain)),
    R.project hU ∘ γ = a ∧ γ 0 = R.point ∧ (γ 0 = γ 1 → InGeneralPosition R.domain γ) ∧
    (coincidencePairs γ).ncard = n
  have ex : ∃ n, good n :=
    ⟨(coincidencePairs a).ncard, .identity u hU hC hO, a.toContinuousMap, rfl, a.source,
      fun _ => hg, rfl⟩
  obtain ⟨R, γ, hγ, h₀, hr, hn⟩ := Nat.find_spec ex
  have hfin := hf.subset (coincidencePairs_subset (p := R.project hU) (α := a) (β := γ)
    (fun t => congrFun hγ t))
  refine ⟨R, γ, hγ, h₀, fun hc => ⟨hfin, hr hc, ?_⟩⟩
  intro W η step hW hlt
  have he := inGeneralPosition_of_closed_lift _ _ _ _ step hW (hr hc)
  obtain ⟨hcW, hoW, p, hp, hpη⟩ := step
  let Q : PointedCover u :=
    ⟨W, hp.1.1, hcW, hoW, η 0, R.map ∘ p, .step hcW hoW hp R.composite,
      (congrArg R.map ((hpη 0).trans (congrArg Subtype.val h₀))).trans R.map_point⟩
  have hq : Q.project hU ∘ η = a := funext fun t => Subtype.ext
    ((congrArg R.map (hpη t)).trans (congrArg Subtype.val (congrFun hγ t)))
  exact Nat.find_min ex ((Set.ncard_lt_ncard hlt hfin).trans_eq hn)
    ⟨Q, η, hq, rfl, he, rfl⟩

private theorem regular_representative {U : Set S} (hU : IsOpen U) (hC : IsConnected U)
    (hO : OmitsThree U) {u : U} (a : Path u u) :
    ∃ b : Path u u, a.Homotopic b ∧ (coincidencePairs b).Finite ∧
      InGeneralPosition U b.toContinuousMap := by
  obtain ⟨x, _, y, _, z, hz, hxy, hxz, hyz⟩ := hO
  obtain ⟨T, hT, H, e, E, hE, he, hi, hH⟩ := plane_domain hU hC hz hxy hxz hyz
  let v := H.symm u
  let a₀ : Path v v := a.map H.symm.continuous
  obtain ⟨q, n, p, hq, hp, hg, _, hf⟩ := polygonalRepresentative T hT v a₀
  let h := (H.apply_symm_apply u).symm
  let b : Path u u := (q.map H.continuous).cast h h
  have hab := (hq.some.map ⟨H, H.continuous⟩).pathCast h h
  have hround : ((a₀.map H.continuous).cast h h) = a :=
    Path.ext (funext fun t => H.apply_symm_apply (a t))
  rw [hround] at hab
  obtain ⟨c, hc, hcp⟩ := realLift_polygonal hp hg hf
  refine ⟨b, ⟨hab⟩, hf.subset ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨hst, hst'⟩
    exact ⟨hst, H.injective (show H (q s) = H (q t) from hst')⟩
  · refine ⟨e, E, c, hE, he, ?_, hc, ?_⟩
    · rwa [hi]
    · intro t
      rw [hcp]
      exact hH (q t)

private theorem local_surface {U : Set S} (hU : IsOpen U) (hC : IsConnected U) (u : U) :
    LocallyPathConnectedSpace (Surface u) := by
  let : LocallyPathConnectedSpace U := locally_path_connected hU
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hC
  let : PathConnectedSpace U := PathConnectedSpace.of_locallyPathConnectedSpace
  exact P202.Topology.SubgroupCoverConstruction.locallyPathConnected U (semilocal hU) u ⊥

private theorem endpoint_exists {U : Set S} {u : U} (hU : IsOpen U) (hC : IsConnected U)
    (P : PointedCover u) :
    ∃! q : C(Surface u, P.domain), q (basepoint u) = P.point ∧ P.project hU ∘ q = projection := by
  let : LocallyPathConnectedSpace U := locally_path_connected hU
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hC
  let : PathConnectedSpace U := PathConnectedSpace.of_locallyPathConnectedSpace
  have hsemi := semilocal hU
  let : SimplyConnectedSpace (Surface u) := simplyConnected U hsemi u
  let : LocallyPathConnectedSpace (Surface u) := local_surface hU hC u
  let p : C(Surface u, U) := ⟨projection, endpoint_continuous ⊥ hsemi⟩
  exact Lift.pointed_lift (P.topCover hU) p (basepoint u) P.point (P.project_point hU)

private def endpoint {U : Set S} {u : U} (hU : IsOpen U) (hC : IsConnected U)
    (P : PointedCover u) : C(Surface u, P.domain) :=
  (endpoint_exists hU hC P).exists.choose

private theorem endpoint_point {U : Set S} {u : U} (hU : IsOpen U) (hC : IsConnected U)
    (P : PointedCover u) :
    endpoint hU hC P (basepoint u) = P.point :=
  (endpoint_exists hU hC P).exists.choose_spec.1

private theorem endpoint_over {U : Set S} {u : U} (hU : IsOpen U) (hC : IsConnected U)
    (P : PointedCover u) :
    P.project hU ∘ endpoint hU hC P = projection :=
  (endpoint_exists hU hC P).exists.choose_spec.2

private theorem endpoint_path {U : Set S} {u y : U} (hU : IsOpen U)
    {P : PointedCover u} {q : C(Surface u, P.domain)}
    (hq₀ : q (basepoint u) = P.point) (hq : P.project hU ∘ q = projection) (a : Path u y) :
    ∃ β : C(I, P.domain), P.project hU ∘ β = a ∧ β 0 = P.point ∧ β 1 = q (classOf a) := by
  let : LocallyPathConnectedSpace U := locally_path_connected hU
  let H : Subgroup (Pi1 U u) := ⊥
  let α : C(I, Surface u) :=
    ⟨SubgroupCover.prefixClasses H a, prefixClasses_continuous H (semilocal hU) a⟩
  refine ⟨q.comp α, funext fun t => congrFun hq (α t), ?_, ?_⟩
  · exact (congrArg q (prefixClasses_zero H a)).trans hq₀
  · exact congrArg q (prefixClasses_one H a)

private theorem endpoint_monodromy {U : Set S} {u y : U} (hU : IsOpen U)
    {P : PointedCover u} {q : C(Surface u, P.domain)}
    (hq₀ : q (basepoint u) = P.point) (hq : P.project hU ∘ q = projection) (a : Path u y) :
    ((P.topCover hU).2.monodromy (.mk a) ⟨P.point, P.project_point hU⟩).val = q (classOf a) := by
  obtain ⟨γ, hγ, hγ₀, hγ₁⟩ := endpoint_path (P := P) hU hq₀ hq a
  exact ((P.topCover hU).2.monodromy_eq_apply_one
    (e := ⟨P.point, P.project_point hU⟩) hγ hγ₀).trans hγ₁

private theorem endpoint_comp {U : Set S} {u : U} (hU : IsOpen U) (hC : IsConnected U)
    (P : PointedCover u) (R : PointedCover P.point) :
    R.project P.isOpen_domain ∘ endpoint hU hC (P.comp R) = endpoint hU hC P := by
  let q : C(Surface u, P.domain) :=
    ⟨_, (R.topCover P.isOpen_domain).2.continuous.comp (endpoint hU hC (P.comp R)).continuous⟩
  have hq : q (basepoint u) = P.point :=
    (congrArg (R.project P.isOpen_domain) (endpoint_point hU hC (P.comp R))).trans
      (R.project_point P.isOpen_domain)
  have hp : P.project hU ∘ q = projection := endpoint_over hU hC (P.comp R)
  have he : q = endpoint hU hC P := (endpoint_exists hU hC P).unique
    ⟨hq, hp⟩ ⟨endpoint_point hU hC P, endpoint_over hU hC P⟩
  exact congrArg (fun F : C(Surface u, P.domain) => (F : Surface u → P.domain)) he

/-- A closed lift of a non-null loop is still non-null in the current domain.
A loop that is already open requires only the identity refinement. -/
private theorem refine_for_loop {U : Set S} {u : U} (hU : IsOpen U)
    (hC : IsConnected U) (P : PointedCover u) (a : Path u u) :
    ∃ R : PointedCover P.point, ¬ a.Homotopic (Path.refl u) →
      endpoint hU hC (P.comp R) (classOf a) ≠ (P.comp R).point := by
  classical
  by_cases ht : ¬ a.Homotopic (Path.refl u) ∧ endpoint hU hC P (classOf a) = P.point
  case neg =>
    exact ⟨.identity P.point P.isOpen_domain P.isConnected_domain P.omitsThree_domain,
      fun ha he => ht ⟨ha, he⟩⟩
  obtain ⟨β, hβ, hβ₀, hβ₁⟩ := endpoint_path (P := P) hU
    (endpoint_point hU hC P) (endpoint_over hU hC P) a
  let b : Path P.point P.point := ⟨β, hβ₀, hβ₁.trans ht.2⟩
  obtain ⟨b', hbb', hf, hg⟩ :=
    regular_representative P.isOpen_domain P.isConnected_domain P.omitsThree_domain b
  let f : C(P.domain, U) := ⟨P.project hU, (P.topCover hU).2.continuous⟩
  let h := (P.project_point hU).symm
  let c := (b'.map f.continuous).cast h h
  have hmap : (b.map f.continuous).cast h h = a := Path.ext hβ
  have hac : a.Homotopic c := by
    rw [← hmap]
    exact ⟨(hbb'.some.map f).pathCast h h⟩
  obtain ⟨R, γ, hRγ, h₀, hmin⟩ :=
    minimal_lift P.isOpen_domain P.isConnected_domain P.omitsThree_domain b' hf hg
  have hproj : (P.comp R).project hU ∘ γ = c := by
    rw [P.project_comp, comp_assoc]
    exact congrArg (fun g : I → P.domain => P.project hU ∘ g) hRγ
  refine ⟨R, fun _ he => ?_⟩
  have hm := endpoint_monodromy (P := P.comp R) hU (endpoint_point hU hC (P.comp R))
    (endpoint_over hU hC (P.comp R)) c
  rw [(PathSpace.quotient_eq a c).mpr hac] at he
  have hc : γ 0 = γ 1 := h₀.trans ((hm.trans he).symm.trans
    (((P.comp R).topCover hU).2.monodromy_eq_apply_one
      (e := ⟨(P.comp R).point, (P.comp R).project_point hU⟩) hproj h₀))
  have hn : ¬ (closedPath γ hc).Homotopic (Path.refl _) := by
    rintro ⟨H⟩
    let g : C(R.domain, U) := ⟨(P.comp R).project hU, ((P.comp R).topCover hU).2.continuous⟩
    have hbase : u = g (γ 0) := c.source.symm.trans (congrFun hproj 0).symm
    have hγ : ((closedPath γ hc).map g.continuous).cast hbase hbase = c := Path.ext hproj
    have hi : ((Path.refl (γ 0)).map g.continuous).cast hbase hbase = Path.refl u :=
      Path.ext (funext fun _ => hbase.symm)
    apply ht.1
    refine hac.trans ?_
    rw [← hγ, ← hi]
    exact ⟨(H.map g).pathCast hbase hbase⟩
  obtain ⟨hfin, hreg, hstop⟩ := hmin hc
  obtain ⟨s, t, hst, hret, δ, hb, chart, M, d, hr, hh, hM, hchart, hd⟩ :=
    regular_return_in_general_position _ R.isOpen_domain _ (closedPath γ hc) hn hfin hreg
  obtain ⟨e, E, hE, he', hz, hi, θ, hθ, htθ, hw⟩ :=
    chart_return_of_regular_representative R.isOpen_domain (α := closedPath γ hc)
      hret hr δ hb hh chart M hM hchart d hd
  obtain ⟨W, η, step, hW, hlt⟩ :=
    cover_step_of_odd_return R.isOpen_domain R.isConnected_domain R.omitsThree_domain
      γ hst hret e E hE he' hz hi θ hθ htθ hw
  exact hstop W η step hW hlt

private theorem loops_countable {U : Set S} (hU : IsOpen U) (hC : IsConnected U)
    (hO : OmitsThree U) (u : U) : Countable (Path.Homotopic.Quotient u u) := by
  obtain ⟨a, _, b, _, c, hc, hab, hac, hbc⟩ := hO
  obtain ⟨V, hV, e, _⟩ := plane_domain hU hC hc hab hac hbc
  exact countable_loop_classes e.symm u (YeChenII.countableBasedLoops V hV (e.symm u))

private theorem same_endpoint_opens_difference {U : Set S} {u y : U} (hU : IsOpen U)
    {P : PointedCover u} {q : C(Surface u, P.domain)}
    (hq₀ : q (basepoint u) = P.point) (hq : P.project hU ∘ q = projection) (a b : Path u y)
    (he : q (classOf a) = q (classOf b)) :
    q (classOf (a.trans b.symm)) = P.point := by
  let cov := (P.topCover hU).2
  let e : P.project hU ⁻¹' {u} := ⟨P.point, P.project_point hU⟩
  have hab : cov.monodromy (.mk a) e = cov.monodromy (.mk b) e :=
    Subtype.ext ((endpoint_monodromy (P := P) hU hq₀ hq a).trans
      (he.trans (endpoint_monodromy (P := P) hU hq₀ hq b).symm))
  rw [← endpoint_monodromy (P := P) hU hq₀ hq (a.trans b.symm)]
  change (cov.monodromy ((Path.Homotopic.Quotient.mk a).trans
    (Path.Homotopic.Quotient.mk b).symm) e).val = P.point
  rw [cov.monodromy_trans_apply, hab, ← cov.monodromy_trans_apply,
    Path.Homotopic.Quotient.trans_symm]
  exact congrArg Subtype.val (congrFun cov.monodromy_refl e)

private theorem endpoint_injOn {U : Set S} {u y : U} (hU : IsOpen U)
    {P : PointedCover u} {q : C(Surface u, P.domain)} (hq : P.project hU ∘ q = projection)
    (D : CoordinateDisk U) (a : Path.Homotopic.Quotient u y) (hy : y ∈ D.carrier) :
    InjOn q (sheet a D.carrier) := by
  intro x hx z hz h
  exact (sheet_bijOn (⊥ : Subgroup (Pi1 U u)) a (disk_coverNeighborhood D) hy).2.1 hx hz
    ((congrFun hq x).symm.trans ((congrArg (P.project hU) h).trans (congrFun hq z)))

private theorem sheets_apart {U : Set S} {u y : U} (hU : IsOpen U)
    {P : PointedCover u} {q : C(Surface u, P.domain)}
    (hq₀ : q (basepoint u) = P.point) (hq : P.project hU ∘ q = projection)
    (D : CoordinateDisk U) (hy : y ∈ D.carrier) (a b : Path u y)
    (hne : q (classOf a) ≠ q (classOf b)) :
    Disjoint (q '' sheet (.mk a) D.carrier) (q '' sheet (.mk b) D.carrier) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨w, hw, he⟩
  obtain ⟨η, hη, hxa⟩ := hx
  have hx' : classOf (a.trans η) = x := hxa
  have hw' : classOf (b.trans η) = w := by
    have hmem : classOf (b.trans η) ∈ sheet (.mk b) D.carrier := ⟨η, hη, rfl⟩
    apply (sheet_bijOn (⊥ : Subgroup (Pi1 U u)) (.mk b)
      (disk_coverNeighborhood D) hy).2.1 hmem hw
    exact (congrFun hq x).symm.trans ((congrArg (P.project hU) he.symm).trans (congrFun hq w))
  have he' : q (classOf (a.trans η)) = q (classOf (b.trans η)) := by
    rw [hx', hw']
    exact he.symm
  let cov := (P.topCover hU).2
  let e : P.project hU ⁻¹' {u} := ⟨P.point, P.project_point hU⟩
  have hab : cov.monodromy (.mk a) e = cov.monodromy (.mk b) e := by
    apply (cov.monodromy_bijective (.mk η)).1
    rw [← cov.monodromy_trans_apply, ← cov.monodromy_trans_apply]
    exact Subtype.ext ((endpoint_monodromy (P := P) hU hq₀ hq (a.trans η)).trans
      (he'.trans (endpoint_monodromy (P := P) hU hq₀ hq (b.trans η)).symm))
  apply hne
  exact (endpoint_monodromy (P := P) hU hq₀ hq a).symm.trans
    ((congrArg Subtype.val hab).trans (endpoint_monodromy (P := P) hU hq₀ hq b))

private theorem endpoint_holomorphic {U : Set S} {u : U} (hU : IsOpen U)
    {P : PointedCover u} {q : C(Surface u, P.domain)} (hq : P.project hU ∘ q = projection) :
    HolomorphicEndpointMap q := by
  classical
  intro y D a hy e he
  let B := Metric.ball D.center D.radius
  let f : ℂ → S := (D12Complex.sphereCoordinate D.coord).symm
  let g₀ : B → S := Subtype.val ∘ q ∘ Subtype.val ∘ e.symm
  let g : ℂ → S := fun z => if hz : z ∈ B then g₀ ⟨z, hz⟩ else P.point.val
  have hg (z : B) : g z.val = g₀ z := dite_eq_left z.property
  have hgc : ContinuousOn g B := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (q.continuous.comp
      (continuous_subtype_val.comp e.symm.continuous))).congr fun z => (hg z).symm
  have hf : PlaneSphereHolomorphicOn B f := by
    refine ⟨Metric.isOpen_ball, fun z _ => ?_⟩
    have ht := mem_chart_target D.coord z
    have hs := (D12Complex.sphereCoordinate D.coord).map_target ht
    refine ⟨?_, D.coord, hs, ?_⟩
    · have hfcont (c : D12Complex.SphereCoordinate) :
          Continuous (D12Complex.sphereCoordinate c).symm := by
        cases c
        · exact D12Complex.continuous_sphereFinite
        · exact D12Complex.continuous_infinityParametrization
      exact (hfcont D.coord).continuousAt
    · have h := D12Complex.sphereCoordinate_transition D.coord D.coord (f z) hs hs
      rwa [(D12Complex.sphereCoordinate D.coord).right_inv ht] at h
  refine ⟨g, Lift.holomorphic_lift (A := .plane) (E := .sphere) (B := .sphere)
      (P.cover hU) hf hgc (fun z hz => ?_) (fun z hz => ?_), hg⟩
  · rw [hg ⟨z, hz⟩]
    exact (q (e.symm ⟨z, hz⟩).val).property
  · have hx := sheet_endpoint_mem (⊥ : Subgroup (Pi1 U u)) a (e.symm ⟨z, hz⟩).property
    have hcoord := he (e.symm ⟨z, hz⟩)
    rw [e.apply_symm_apply] at hcoord
    change z = D12Complex.sphereCoordinate D.coord (projection (e.symm ⟨z, hz⟩).val).val at hcoord
    change P.map (g z) = f z
    rw [hg ⟨z, hz⟩]
    exact (congrArg Subtype.val (congrFun hq (e.symm ⟨z, hz⟩).val)).trans
      (by rw [show f z = _ from congrArg f hcoord]; exact
        ((D12Complex.sphereCoordinate D.coord).left_inv hx.1).symm)


private theorem sequence_separates {U : Set S} {u : U} (hU : IsOpen U)
    (hC : IsConnected U) (P : ℕ → PointedCover u)
    (hs : ∀ a : Path u u, ¬ a.Homotopic (Path.refl u) →
      ∃ N, ∀ n ≥ N, endpoint hU hC (P n) (classOf a) ≠ (P n).point)
    (x y : Surface u) (hxy : x ≠ y) :
    ∃ (D E : CoordinateDisk U) (v w : U) (a : Path.Homotopic.Quotient u v)
      (b : Path.Homotopic.Quotient u w) (N : ℕ),
      v ∈ D.carrier ∧ w ∈ E.carrier ∧ x ∈ sheet a D.carrier ∧ y ∈ sheet b E.carrier ∧
      ∀ n ≥ N, Disjoint (endpoint hU hC (P n) '' sheet a D.carrier)
        (endpoint hU hC (P n) '' sheet b E.carrier) := by
  classical
  obtain ⟨v, a, rfl⟩ : ∃ (v : U) (a : Path u v), classOf a = x := by
    obtain ⟨a, ha⟩ := representatives U u (⊥ : Subgroup (Pi1 U u)) x
    exact ⟨_, a, ha⟩
  obtain ⟨w, b, rfl⟩ : ∃ (w : U) (b : Path u w), classOf b = y := by
    obtain ⟨b, hb⟩ := representatives U u (⊥ : Subgroup (Pi1 U u)) y
    exact ⟨_, b, hb⟩
  by_cases hvw : v = w
  · subst w
    let α := a.trans b.symm
    have hα : ¬ α.Homotopic (Path.refl u) := by
      intro h
      have hclass := Path.Homotopic.Quotient.eq.mpr h
      change (Path.Homotopic.Quotient.mk a).trans
        (Path.Homotopic.Quotient.mk b).symm = .refl u at hclass
      have he := congrArg (fun k => k.trans (.mk b)) hclass
      apply hxy
      apply congrArg (SubgroupCover.mkClass (⊥ : Subgroup (Pi1 U u)))
      simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using he
    obtain ⟨N, hN⟩ := hs α hα
    obtain ⟨D, hv, _⟩ := disk_small hU isOpen_univ (mem_univ v)
    refine ⟨D, D, v, v, .mk a, .mk b, N, hv, hv, center_mem_sheet ⊥ _ hv,
      center_mem_sheet ⊥ _ hv, fun n hn => ?_⟩
    apply sheets_apart (P := P n) hU (endpoint_point hU hC (P n))
      (endpoint_over hU hC (P n)) D hv a b
    intro he
    exact hN n hn (same_endpoint_opens_difference (P := P n) hU
      (endpoint_point hU hC (P n)) (endpoint_over hU hC (P n)) a b he)
  · let : T2Space U := inferInstance
    obtain ⟨G, H, hG, hH, hv, hw, hGH⟩ := t2_separation hvw
    obtain ⟨D, hvD, hDG⟩ := disk_small hU hG hv
    obtain ⟨E, hwE, hEH⟩ := disk_small hU hH hw
    refine ⟨D, E, v, w, .mk a, .mk b, 0, hvD, hwE, center_mem_sheet ⊥ _ hvD,
      center_mem_sheet ⊥ _ hwE, fun n _ => disjoint_left.mpr ?_⟩
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have h := endpoint_over hU hC (P n)
    have he' := (congrFun h y).symm.trans
      ((congrArg ((P n).project hU) he).trans (congrFun h x))
    have hyH : projection y ∈ H := hEH (sheet_endpoint_mem ⊥ _ hy)
    have hxH : projection x ∈ H := by rw [← he']; exact hyH
    exact disjoint_left.mp hGH (hDG (sheet_endpoint_mem ⊥ _ hx)) hxH

end Tower

open Tower in
/-- The tower starts with the identity cover, and the bonding maps carry
each lifted endpoint to the lifted endpoint one level down. -/
theorem tower_with_compatible_endpoints {U : Set S} (hU : IsOpen U)
    (hC : IsConnected U) (hO : OmitsThree U) (u : U) :
    ∃ T : PointedTower u,
      (∀ x : T.domain 0, (T.projectionToBase 0 x).val = x.val) ∧
      ∀ n, T.bonding n ∘ T.endpoint (n + 1) = T.endpoint n := by
  classical
  let : Countable (Path.Homotopic.Quotient u u) := loops_countable hU hC hO u
  let : Nonempty (Path.Homotopic.Quotient u u) := ⟨.refl u⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Path.Homotopic.Quotient u u)
  let a (n : ℕ) : Path u u := Quotient.out (f n)
  have ha (n : ℕ) : Path.Homotopic.Quotient.mk (a n) = f n := Quotient.out_eq _
  let R (n : ℕ) (P : PointedCover u) : PointedCover P.point :=
    (refine_for_loop hU hC P (a n)).choose
  let P : ℕ → PointedCover u :=
    Nat.rec (.identity u hU hC hO) (fun n prev => prev.comp (R n prev))
  let q := fun n => endpoint hU hC (P n)
  have hr (n : ℕ) :
      (R n (P n)).project (P n).isOpen_domain ∘ q (n + 1) = q n :=
    endpoint_comp hU hC (P n) (R n (P n))
  refine ⟨{
    domain := fun n => (P n).domain
    initial := rfl
    isOpen_domain := fun n => (P n).isOpen_domain
    isConnected_domain := fun n => (P n).isConnected_domain
    omitsThree_domain := fun n => (P n).omitsThree_domain
    point := fun n => (P n).point
    projectionToBase := fun n => (P n).project hU
    projectionCover := fun n => ⟨(P n).map, (P n).composite, (P n).cover hU, fun _ => rfl⟩
    bonding := fun n => (R n (P n)).project (P n).isOpen_domain
    bondingCover := fun n => ⟨(R n (P n)).map, (R n (P n)).composite,
      (R n (P n)).cover (P n).isOpen_domain, fun _ => rfl⟩
    point_over_base := fun n => (P n).project_point hU
    bonding_point := fun n => (R n (P n)).project_point _
    bonding_over_base := fun _ => rfl
    endpoint := q
    endpoint_over_base := fun n => endpoint_over hU hC (P n)
    endpoint_lift := fun n _ a => endpoint_path hU
      (endpoint_point hU hC (P n)) (endpoint_over hU hC (P n)) a
    endpoint_holomorphic := fun n => endpoint_holomorphic hU (endpoint_over hU hC (P n))
    endpoint_injOn_sheet := fun n _ D a hy => endpoint_injOn hU (endpoint_over hU hC (P n)) D a hy
    endpoint_separates := sequence_separates hU hC P ?_
  }, fun _ => rfl, hr⟩
  intro b hne
  obtain ⟨n, hn⟩ := hf (Path.Homotopic.Quotient.mk b)
  have hab : (a n).Homotopic b := Path.Homotopic.Quotient.eq.mp ((ha n).trans hn)
  have hnon : ¬ (a n).Homotopic (Path.refl u) := fun h => hne (hab.symm.trans h)
  have hopen : q (n + 1) (classOf b) ≠ (P (n + 1)).point :=
    (PathSpace.quotient_eq _ _).mpr hab ▸ (refine_for_loop hU hC (P n) (a n)).choose_spec hnon
  refine ⟨n + 1, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact hopen
  | succ k hk ih =>
    intro he
    apply ih
    exact (congrFun (hr k) _).symm.trans
      ((congrArg ((R k (P k)).project (P k).isOpen_domain) he).trans
        ((R k (P k)).project_point _))

theorem tower : TowerSpec.tower_type := by
  intro U hU hC hO u
  obtain ⟨T, _, _⟩ := tower_with_compatible_endpoints hU hC hO u
  exact ⟨T⟩

end YeChenII
