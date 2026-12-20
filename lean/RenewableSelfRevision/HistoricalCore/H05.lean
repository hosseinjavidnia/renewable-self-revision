import RenewableSelfRevision.Boundary.Wait
import RenewableSelfRevision.Boundary.Distance

/-! H05. Finite weighted mutual reachability, including repeated levels.
The level set at zero completes the missing edges. Positive levels do not. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore.Bottleneck
open Relation Set MeasureTheory Real Filter Topology
open RenewableSelfRevision.Boundary
open scoped Classical

theorem extrema {E : Set ℝ} (hf : E.Finite) (he : E.Nonempty) :
    (∃ x, IsLeast E x) ∧ (∃ y, IsGreatest E y) := by
  have hn : hf.toFinset.Nonempty := by simpa using he
  exact ⟨⟨_,by simpa using hf.toFinset.isLeast_min' hn⟩,
    ⟨_,by simpa using hf.toFinset.isGreatest_max' hn⟩⟩

structure Weights (V : Type*) where
  w : V → V → ℝ
  scale : ∀ i j, w i j ∈ Icc 0 1

variable {V U : Type*}

namespace Weights
variable (G : Weights V) (x y : V)

def reach (r : ℝ) := ReflTransGen (fun i j => r ≤ G.w i j) x y
def join (r : ℝ) := G.reach x y r ∧ G.reach y x r
def b := sSup {r | r ≤ 1 ∧ G.reach x y r}
def strength := min (G.b x y) (G.b y x)

theorem nesting {r t : ℝ} (h : r ≤ t) (hj : G.join x y t) : G.join x y r :=
  ⟨ReflTransGen.mono (fun _ _ hp => h.trans hp) hj.1,
    ReflTransGen.mono (fun _ _ hp => h.trans hp) hj.2⟩

theorem equivalence (r : ℝ) : Equivalence (fun i j => G.join i j r) :=
  ⟨fun _ => ⟨.refl,.refl⟩,fun h => h.symm,fun h k => ⟨h.1.trans k.1,k.2.trans h.2⟩⟩

variable [Finite V]

theorem attained : IsGreatest {r | r ≤ 1 ∧ G.reach x y r} (G.b x y) := by
  let L : Set ℝ := insert 1 (insert 0 (range (fun e : V × V => G.w e.1 e.2)))
  have hf : L.Finite := ((finite_range _).insert _).insert _
  let E := {r | r ≤ 1 ∧ G.reach x y r}
  have hz : (0:ℝ) ∈ L ∩ E := ⟨.inr (.inl rfl),zero_le_one,
    ReflTransGen.single (G.scale _ _).1⟩
  obtain ⟨a,ha⟩ := (extrema (hf.inter_of_left E) ⟨_,hz⟩).2
  have hm : IsGreatest E a := by
    refine ⟨ha.1.2,?_⟩
    intro r hr
    have hu : (1:ℝ) ∈ L ∩ Ici r := ⟨.inl rfl,hr.1⟩
    obtain ⟨q,hq⟩ := (extrema (hf.inter_of_left (Ici r)) ⟨_,hu⟩).1
    have hp : G.reach x y q := by
      exact ReflTransGen.mono
        (fun i j hij => hq.2 ⟨.inr (.inr ⟨(i,j),rfl⟩),hij⟩) hr.2
    exact (mem_Ici.mp hq.1.2).trans (ha.2 ⟨hq.1.1,hq.2 hu,hp⟩)
  rw [b,hm.csSup_eq]
  exact hm

theorem directed {r : ℝ} (hr : r ≤ 1) : G.reach x y r ↔ r ≤ G.b x y := by
  constructor
  · exact fun h => (G.attained x y).2 ⟨hr,h⟩
  exact fun h => ReflTransGen.mono (fun _ _ he => h.trans he) (G.attained x y).1.2

theorem same {r : ℝ} (hr : r ≤ 1) : G.join x y r ↔ r ≤ G.strength x y := by
  rw [join,G.directed _ _ hr,G.directed _ _ hr,strength,le_min_iff]

theorem diagonal : G.strength x x = 1 :=
  le_antisymm ((min_le_left _ _).trans (G.attained x x).1.1)
    ((G.same _ _ le_rfl).mp ⟨.refl,.refl⟩)

theorem scaleM : G.strength x y ∈ Icc (0:ℝ) 1 :=
  ⟨(G.same _ _ zero_le_one).mp ⟨.single (G.scale x y).1,.single (G.scale y x).1⟩,
    (min_le_left _ _).trans (G.attained x y).1.1⟩

theorem mapBound [Finite U] (H : Weights U) (e : V → U)
    {δ : ℝ} (hd : 0 ≤ δ) (hw : ∀ i j, G.w i j - H.w (e i) (e j) ≤ δ) :
    G.b x y - H.b (e x) (e y) ≤ δ := by
  suffices hh : G.b x y - δ ≤ H.b (e x) (e y) by linarith
  apply (H.directed _ _ ((sub_le_self _ hd).trans (G.attained x y).1.1)).mp
  exact ReflTransGen.lift e (fun i j h => by linarith [hw i j]) (G.attained x y).1.2

theorem rename [Finite U] (H : Weights U) (e : V ≃ U)
    (hw : ∀ i j, G.w i j = H.w (e i) (e j)) :
    G.strength x y = H.strength (e x) (e y) := by
  have hb (i j : V) : G.b i j = H.b (e i) (e j) := by
    have h := G.mapBound i j H e le_rfl (fun u v => by rw [hw,sub_self])
    have k := H.mapBound (e i) (e j) G e.symm le_rfl (fun u v => by simp [hw])
    simp only [Equiv.symm_apply_apply] at k
    linarith
  rw [strength,strength,hb,hb]

theorem perturb (H : Weights V) {δ : ℝ} (hd : 0 ≤ δ)
    (hw : ∀ i j, |G.w i j - H.w i j| ≤ δ) :
    |G.strength x y - H.strength x y| ≤ δ := by
  have hg (i j) := G.mapBound i j H (fun x => x) hd
    (fun u v => (abs_sub_le_iff.mp (hw u v)).1)
  have hh (i j) := H.mapBound i j G (fun x => x) hd
    (fun u v => (abs_sub_le_iff.mp (hw u v)).2)
  rw [abs_sub_le_iff,strength,strength]
  constructor
  · rcases min_choice (H.b x y) (H.b y x) with he|he
    · rw [he]; linarith [hg x y,min_le_left (G.b x y) (G.b y x)]
    rw [he]; linarith [hg y x,min_le_right (G.b x y) (G.b y x)]
  rcases min_choice (G.b x y) (G.b y x) with he|he
  · rw [he]; linarith [hh x y,min_le_left (H.b x y) (H.b y x)]
  rw [he]; linarith [hh y x,min_le_right (H.b x y) (H.b y x)]


def inside (S : Set V) := {e : V × V | e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2}
def outside (S : Set V) := {e : V × V | e.1 ∈ S ∧ e.2 ∉ S}
def level (e : V × V) := G.strength e.1 e.2
def separate (S : Set V) (r : ℝ) :=
  ∀ i ∈ S, ∀ j, G.join i j r ↔ j ∈ S

variable {S : Set V} {a b' d e r : ℝ}
def gapData (S : Set V) (a b' : ℝ) :=
  IsLeast (G.level '' inside S) a ∧ IsGreatest (G.level '' outside S) b'

theorem existence (hi : ∃ i ∈ S, ∃ j ∈ S, i ≠ j) (ho : ∃ k, k ∉ S) :
    ∃ a b', G.gapData S a b' := by
  obtain ⟨i,h,j,hj,hij⟩ := hi
  obtain ⟨k,hk⟩ := ho
  obtain ⟨a,ha⟩ := (extrema ((toFinite (inside S)).image G.level)
    ⟨_,(i,j),⟨h,hj,hij⟩,rfl⟩).1
  obtain ⟨b,hb⟩ := (extrema ((toFinite (outside S)).image G.level)
    ⟨_,(i,k),⟨h,hk⟩,rfl⟩).2
  exact ⟨a,b,ha,hb⟩

theorem interval (hd : G.gapData S a b') (hr : r ≤ 1) :
    G.separate S r ↔ b' < r ∧ r ≤ a := by
  constructor
  · intro hs
    constructor
    · obtain ⟨⟨i,j⟩,hij,rfl⟩ := hd.2.1
      exact lt_of_not_ge (fun h => hij.2 ((hs i hij.1 j).mp ((G.same i j hr).mpr h)))
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := hd.1.1
    exact (G.same i j hr).mp ((hs i hij.1 j).mpr hij.2.1)
  rintro ⟨hb,ha⟩ i hi j
  rw [G.same _ _ hr]
  constructor
  · intro h
    by_contra hj
    exact (not_le.mpr hb) (h.trans (hd.2.2 ⟨(i,j),⟨hi,hj⟩,rfl⟩))
  intro hj
  by_cases h : i = j
  · rw [h,G.diagonal]
    exact hr
  exact ha.trans (hd.1.2 ⟨(i,j),⟨hi,hj,h⟩,rfl⟩)

theorem iffPositive (hd : G.gapData S a b') :
    (∃ r ∈ Ioc (0:ℝ) 1, G.separate S r) ↔ 0 < a-b' := by
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨hh,h'⟩ := (G.interval hd hr.2).mp h
    exact sub_pos.mpr (hh.trans_le h')
  intro hp
  have ha : a ≤ 1 := by
    obtain ⟨x,_,rfl⟩ := hd.1.1
    exact (G.scaleM _ _).2
  have hb : 0 ≤ b' := by
    obtain ⟨x,_,rfl⟩ := hd.2.1
    exact (G.scaleM _ _).1
  exact ⟨a,⟨by linarith,ha⟩,(G.interval hd ha).mpr ⟨by linarith,le_rfl⟩⟩

omit [Finite V] in
theorem stays {i j k : V} (h : G.separate S r) (hi : i ∈ S)
    (hj : j ∈ S) (hx : G.reach i k r) (hy : G.reach k j r) : k ∈ S :=
  (h i hi k).mp ⟨hx,hy.trans ((h i hi j).mpr hj).2⟩

theorem gapPerturb (H : Weights V) (hg : G.gapData S a b') (hh : H.gapData S d e)
    {δ : ℝ} (hd : 0 ≤ δ) (hw : ∀ i j, |G.w i j - H.w i j| ≤ δ) :
    |(a-b') - (d-e)| ≤ 2*δ := by
  have h (x : V × V) : |G.level x - H.level x| ≤ δ :=
    G.perturb x.1 x.2 H hd hw
  obtain ⟨u,hu,rfl⟩ := hg.1.1
  obtain ⟨v,hv,rfl⟩ := hg.2.1
  obtain ⟨w,hw',rfl⟩ := hh.1.1
  obtain ⟨z,hz,rfl⟩ := hh.2.1
  have hw'' := hg.1.2 (mem_image_of_mem _ hw')
  have hz' := hg.2.2 (mem_image_of_mem _ hz)
  have hu' := hh.1.2 (mem_image_of_mem _ hu)
  have hv' := hh.2.2 (mem_image_of_mem _ hv)
  rw [abs_sub_le_iff]
  constructor
  · linarith [(abs_sub_le_iff.mp (h w)).1,(abs_sub_le_iff.mp (h z)).2]
  linarith [(abs_sub_le_iff.mp (h u)).2,(abs_sub_le_iff.mp (h v)).1]

theorem survives {ι : Type*} {L : Filter ι} (H : ι → Weights V) (δ : ι → ℝ)
    (hg : G.gapData S a b') (hp : 0 < a - b')
    (hd : Tendsto δ L (𝓝 0)) (hn : ∀ i, 0 ≤ δ i)
    (hw : ∀ i x y, |G.w x y - (H i).w x y| ≤ δ i) :
    ∀ᶠ i in L, ∃ r ∈ Ioc (0:ℝ) 1, (H i).separate S r := by
  filter_upwards [hd.eventually_lt_const (half_pos hp)] with i hi
  obtain ⟨⟨x,y⟩,hx,_⟩ := hg.1.1
  obtain ⟨⟨_,z⟩,hz,_⟩ := hg.2.1
  obtain ⟨d,e,hh⟩ := (H i).existence (S:=S) ⟨x,hx.1,y,hx.2⟩ ⟨z,hz.2⟩
  apply ((H i).iffPositive hh).mpr
  linarith [(abs_le.mp (G.gapPerturb (H i) hg hh (hn i) (hw i))).2]

/-- Exact two-block calibration. Values within a block are equal on
distinct vertices and every cross weight is the same. -/
theorem blocks (side : V → Bool) {c : ℝ} (hc : c ≤ a)
    (hw : ∀ i j, G.w i j = if side i = side j then a else c)
    (hxy : x ≠ y) : G.strength x y = G.w x y := by
  have cap (u v : V) (hne : u ≠ v) : G.b u v ≤ a := by
    by_contra! h
    suffices ∀ z, G.reach u z (G.b u v) → u = z from
      hne (this v (G.attained u v).1.2)
    intro z hz
    induction hz with
    | refl => rfl
    | tail _ hw' _ =>
      rw [hw] at hw'
      split at hw' <;> linarith
  apply le_antisymm
  · apply (min_le_left _ _).trans
    rw [hw]
    split
    · exact cap x y hxy
    rename_i hne
    by_contra! h
    suffices ∀ z, G.reach x z (G.b x y) → side x = side z from
      hne (this y (G.attained x y).1.2)
    intro z hz
    induction hz with
    | refl => rfl
    | tail _ hw' ih =>
      rw [hw] at hw'
      split at hw' <;> first | exact ih.trans (by assumption) | linarith
  apply (G.same x y (G.scale _ _).2).mp
  exact ⟨.single le_rfl,.single (by rw [hw,hw]; cases side x <;> cases side y <;> simp)⟩

end Weights

namespace Cross
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ρ T : ℝ}

theorem upper (hr : 0 ≤ ρ) (ht : 0 ≤ T)
    {u v : Ω × (Bool → ℝ) → X} (hu : Measurable u) (hv : Measurable v)
    (agree : ∀ x w, w ∈ Clock.none (fun _ : Bool => ρ) T → u (x,w) = v (x,w)) :
    let m := μ.prod (Clock.clocks (fun _ : Bool => ρ))
    Distance.tv (m.map u) (m.map v) ≤ 1 - exp (-(2*ρ*T)) := by
  let a := fun _ : Bool => ρ
  let s := (univ : Set Ω) ×ˢ Clock.none a T
  have hs : MeasurableSet s := MeasurableSet.univ.prod <|
    MeasurableSet.pi (countable_univ) (fun _ _ => Clock.quiet_measurable _ _)
  have hi : {w | u w ≠ v w} ⊆ sᶜ := fun x hx hh => hx (agree x.1 x.2 hh.2)
  apply (Distance.coupled _ _ hu hv rfl rfl).trans
  apply (measureReal_mono hi).trans
  rw [measureReal_compl hs,measureReal_univ_eq_one,measureReal_def,Measure.prod_prod,
    measure_univ,one_mul,←measureReal_def,Clock.no_event_real (fun _ => hr) ht,
    Fintype.sum_bool,two_mul]

theorem vanishes (T : ℝ) :
    Tendsto (fun ρ : ℝ => 1-exp (-(2*ρ*T))) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun ρ : ℝ => 1-exp (-(2*ρ*T))) := by fun_prop
  simpa using (h.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto

end Cross
end RenewableSelfRevision.HistoricalCore.Bottleneck
