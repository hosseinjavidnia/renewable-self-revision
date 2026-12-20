import RenewableSelfRevision.Response.Route
import RenewableSelfRevision.Response.Duo
import RenewableSelfRevision.Response.Transaction

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def importance (A : E →L[ℝ] E) (B : E →L[ℝ] V) (g : E) :=
  min 1 (‖B (A g)‖^2 / (1+‖A g‖^2))

theorem unsigned (A : E →L[ℝ] E) (B : E →L[ℝ] V) (g : E) :
    importance A B (-g) = importance A B g := by simp [importance]

def average (rate x : ℝ) (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => (1-rate)*average rate x s n + rate*s n

theorem identical {R W : Type*} (A : ℕ → E →L[ℝ] E) (B : ℕ → E →L[ℝ] V)
    (g : ℕ → E) (r : R) (policy : R → (ℝ → ℝ → ℕ → ℝ) → W) :
    policy r (fun a x => average a x (fun i => importance (A i) (B i) (-(g i)))) =
      policy r (fun a x => average a x (fun i => importance (A i) (B i) (g i))) := by
  simp only [unsigned]

def repairResponse (t a b x : ℝ) :=
  let r := inverseRate t (a+b*x)
  payoff basePair (flow (cells r r) t) (readPair false)

theorem repair_law {t a b x : ℝ} (ht : 0 < t) (hx : a+b*x ∈ Set.Ioo 0 1) :
    let r := inverseRate t (a+b*x)
    0 < r ∧ Killed (cells r r) ∧ repairResponse t a b x = a+b*x := by
  let r := inverseRate t (a+b*x)
  have he : 0 < 1-(a+b*x) := sub_pos.mpr hx.2
  have hr : 0 < r := div_pos (neg_pos.mpr (log_neg he (by linarith [hx.1]))) ht
  refine ⟨hr,cells_killed hr.le hr.le,?_⟩
  have hh : repairResponse t a b x = coupon t r := pair_payoff (fun _ => r) ht.le false
  rw [hh,coupon,show -(r*t) = log (1-(a+b*x)) by unfold r inverseRate;field_simp,exp_log he]
  ring

theorem repair_gradient {t a b : ℝ} (ht : 0 < t) (ha : a ∈ Set.Ioo 0 1) :
    HasDerivAt (repairResponse t a b) b 0 := by
  have hf : Continuous (fun x : ℝ => a+b*x) := by fun_prop
  have hg : HasDerivAt (fun x => a+b*x) b 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul b).const_add a
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [(hf.tendsto 0).eventually (isOpen_Ioo.mem_nhds (by simpa using ha))]
    with x hx
  exact (repair_law ht hx).2.2

theorem opposite {t a b x : ℝ} (ht : 0 < t) (ha : a ∈ Set.Ioo 0 1)
    (hbx : 0 < b*x) (hl : a-b*x > 0) (hu : a+b*x < 1) :
    HasDerivAt (repairResponse t a b) b 0 ∧ HasDerivAt (repairResponse t a (-b)) (-b) 0 ∧
    repairResponse t a b 0 < repairResponse t a b x ∧
    repairResponse t a (-b) x < repairResponse t a (-b) 0 := by
  refine ⟨repair_gradient ht ha,repair_gradient ht ha,?_⟩
  have he (c : ℝ) : repairResponse t a c 0 = a := by
    simpa using (repair_law (b:=c) (x:=0) (a:=a) ht (by simpa using ha)).2.2
  rw [he,he,(repair_law ht (show a+b*x ∈ Set.Ioo 0 1 from ⟨by linarith,hu⟩)).2.2,
    (repair_law ht (show a+(-b)*x ∈ Set.Ioo 0 1 from ⟨by linarith,by linarith⟩)).2.2]
  constructor <;> linarith

def reopen {I X : Type*} (i : I) (s : X × Finset I) : X × Finset I := (s.1,s.2.erase i)

theorem registry {I X V : Type*} (i : I) (s : X × Finset I) (g : X → V) :
    g (reopen i s).1 = g s.1 ∧ i ∉ (reopen i s).2 ∧
      ∀ j ≠ i, (j ∈ (reopen i s).2 ↔ j ∈ s.2) :=
  ⟨rfl,notMem_erase _ _,fun _ hj => by simp [reopen,hj]⟩

end RenewableSelfRevision.Response


