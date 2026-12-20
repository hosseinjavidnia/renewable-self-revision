import RenewableSelfRevision.JointLearning.Hidden
import RenewableSelfRevision.Latches.Match
import RenewableSelfRevision.Latches.Schedule

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Latches RenewableSelfRevision.Predictor RenewableSelfRevision.Commit
variable (B : Tank) {r k q h d g t p : ℝ}

def mixedBase (r k h d g t q p : ℝ) (i : Fin 4) :=
  blend p (baseline (B.model r (k+q) h d g 0 0) i t)
    (baseline (B.model r (k+ -q) h d g 0 0) i t)

def mixedColumn (r k h d g t q p a b : ℝ) (i : Fin 4) :=
  blend p (physicalRow (B.model r (k+q) h d g a b) i t)
    (physicalRow (B.model r (k+ -q) h d g a (-b)) i t)

theorem aliquot (hr : 0 < r) (hk : q < k) (hq : 0 < q) (hh : 0 < h)
    (hd : 0 ≤ d) (hg : 0 ≤ g) (ht : 0 ≤ t)
    {c : ℝ} (hc : c ∈ Set.Ioc 0 1) (u : Bool → ℝ)
    (hu : ∀ j, u j ∈ Set.Ioc 0 1) :
    ∃ C : Cell B.State, C.pre = c ∧ C.productive = u ∧
      ∀ i, ∃ hv : ∀ x, |B.values i x| ≤ 1,
        (C.instrument (B.values i) hv).value = mixedBase B r k h d g t q
          (flip (u true) (u false)) i := by
  let k' := fun b : Bool => if b then k+ -q else k+q
  have hp (b : Bool) : 0 ≤ k' b := by unfold k';split <;> linarith
  let f := fun b => kernel (NormedSpace.exp ℝ (t • B.dynamics r (k' b) h d g)) B.startState
  have he (b : Bool) (i : Fin 4) := observation B hr.le (hp b) hh.le hd hg ht 0 0 i
  let C : Cell B.State := ⟨c,hc,u,hu,f,fun b => (he b 0).1⟩
  refine ⟨C,rfl,rfl,fun i => ⟨(he true i).2.1,?_⟩⟩
  rw [C.instrument_value]
  change flip (u true) (u false)*expectation (f true) _ +
    (1-flip (u true) (u false))*expectation (f false) _ = _
  have hx (b : Bool) : expectation (f b) (B.values i) =
      baseline (B.model r (k' b) h d g 0 0) i t := (he b i).2.2
  rw [hx,hx,add_comm]
  rfl

theorem physical_table (hr : 0 < r) (hk : q < k) (hq : 0 < q)
    (hh : 0 < h) (d g t p : ℝ) :
    let S := blend p (survive (k+q) h t) (survive (k+ -q) h t)
    let A := fun u => 2*repair u h t+3/2*noProbeYet u h t
    let V := mixedBase B r k h d g t q p
    V 0 = blend p (baseline (B.model r (k+q) h d g 0 0) 0 t)
      (baseline (B.model r (k+ -q) h d g 0 0) 0 t) ∧
    V 1 = 2*exp (-(d*t))*survive r h t*S - 1 ∧
    V 2 = exp (-(d*t))*A r*S - 1 ∧
    V 3 = exp (-(d*t))*survive r h t*blend p (A (k+q)) (A (k+ -q)) - 1 := by
  obtain ⟨e,f,l⟩ := B.signed hr (by linarith : 0 < k+q) hh d g t 0 0
  obtain ⟨e',f',l'⟩ := B.signed hr (by linarith : 0 < k+ -q) hh d g t 0 0
  refine ⟨rfl,?_,?_,?_⟩ <;>
    simp only [mixedBase,e,e',f,f',l,l',blend,vital,damage] <;> ring

def firstRates (W a b r k h d q p : ℝ) :=
  switchRate ⟨W,a,b,r,k,h,d⟩ ((1-2*p)*q)

theorem mixed_table {M : ℝ} (hm : 0 < M) :
    ∃ C > (0:ℝ), ∀ᶠ W : ℝ in atTop, ∀ B : Tank,
      ∀ r k h d g a b q p : ℝ, p ∈ Set.Icc (0:ℝ) 1 →
      Tank.majorant r (k+q) h d g a b ≤ M →
      Tank.majorant r (k+ -q) h d g a (-b) ≤ M →
      let t := Scaling.forecast W
      rows (firstRates B.W B.a B.b r k h d q p) a (-b*(2*p-1)) C t
        (mixedBase B r k h d g t q p) (mixedColumn B r k h d g t q p a b) := by
  obtain ⟨C,hC,h⟩ := Tank.growing hm
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with W hw
  intro B r k h d g a b q p hp h1 h2
  exact mixed (p:=B.rateTable r k h d) (q:=q) (α:=a) (β:=b)
    hp (hw B _ _ _ _ _ _ _ h1) (hw B _ _ _ _ _ _ _ h2)


theorem signs {s m : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hq : 0 < q) (hk : q < k) (h2 : k+q < 6*h+3*d)
    (h1 : 6*h+3*d < r) (hp : p ∈ Set.Ioc (1/2) 1) (hs : |s|=1)
    (hm : 0 < m) (g : ℝ) :
    ∃ G > (0:ℝ), ∀ᶠ W : ℝ in atTop, ∀ B : Tank, (B.W:ℝ)=W → B.a=a → B.b=b →
      let t := Scaling.forecast W
      let F := mixedBase B r k h d g t q p
      let X := firstRates W a b r k h d q p
      ∀ u ∈ Set.Icc m 1, ∀ L,
        (∀ i, 0 ≤ F i-L i ∧ F i-L i ≤ t^2) →
        G/W^3 ≤ Scaling.reading X u L (mixedColumn B r k h d g t q p 1 0) ∧
        G/W^2 ≤ s*Scaling.reading X u L (mixedColumn B r k h d g t q p 0 s) := by
  let R : Rates := ⟨0,a,b,r,k,h,d⟩
  let X := firstRates 0 a b r k h d q p
  have hh : Urgent X := urgency (p:=R) (by exact_mod_cast ha : (0:ℝ)<a)
    (by exact_mod_cast hb : (0:ℝ)<b) hq.le hp.1 hp.2 hk h2 h1
  let β := -s*(2*p-1)
  have he : 0 < 2*p-1 := by linarith [hp.1]
  have hβ : |β| = 2*p-1 := by unfold β;rw [abs_mul,abs_neg,hs,abs_of_pos he,one_mul]
  have hn := abs_pos.mp (hβ.symm ▸ he : 0 < |β|)
  have ht : -(β/|β|) = s := by rw [hβ];unfold β;field_simp
  let c := Tank.majorant r (k+q) h d g 1 0
  let d' := Tank.majorant r (k+ -q) h d g 1 (-0)
  let e := Tank.majorant r (k+q) h d g 0 s
  let f := Tank.majorant r (k+ -q) h d g 0 (-s)
  let M := max 1 (max (max c d') (max e f))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  obtain ⟨C,hC,hc⟩ := mixed_table hM
  obtain ⟨G,hG,hg⟩ := Scaling.scale hh hm hn hC
  refine ⟨G,hG,?_⟩
  filter_upwards [hc,hg] with W hw hw'
  intro B hW hA hB t F Y u hu L hl
  have hp' : p ∈ Set.Icc 0 1 := ⟨by linarith [hp.1],hp.2⟩
  have hJ := hw B r k h d g 1 0 q p hp'
    (le_max_of_le_right (le_max_of_le_left (le_max_left c d')))
    (le_max_of_le_right (le_max_of_le_left (le_max_right c d')))
  have hK := hw B r k h d g 0 s q p hp'
    (le_max_of_le_right (le_max_of_le_right (le_max_left e f)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right e f)))
  dsimp only at hJ hK
  rw [hW,hA,hB,neg_zero,zero_mul] at hJ
  rw [hW,hA,hB] at hK
  have hi := hw' u hu F L _ _ hJ hK hl
  rw [ht] at hi
  exact hi


end RenewableSelfRevision.JointLearning

