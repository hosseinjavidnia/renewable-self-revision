import RenewableSelfRevision.JointLearning.Thinning
import RenewableSelfRevision.JointLearning.Mark

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor

/-- Only the entry indicator and the report are observed. Hidden mode
and opportunity outcome are law coordinates, including when a potential
record is ignored because entry was not achieved. -/
structure Cell (Y : Type) [Fintype Y] where
  pre : ℝ
  ready : pre ∈ Set.Ioc 0 1
  productive : Bool → ℝ
  success : ∀ i, productive i ∈ Set.Ioc 0 1
  response : Bool → Y → ℝ
  legal : ∀ i, Law (response i)

theorem no_feed {h ρ τ c : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ ρ) (ht : 0 ≤ τ)
    (hc : c ∈ Set.Ioc 0 1) :
    exp (-(h*τ))*exp (-(ρ*τ))*c = exp (-((h+ρ)*τ))*c ∧
    exp (-((h+ρ)*τ))*c ∈ Set.Ioc 0 1 := by
  rw [←exp_add,←neg_add,←add_mul]
  exact ⟨rfl,mul_pos (exp_pos _) hc.1,mul_le_one₀
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) hc.1.le hc.2⟩

namespace Cell
variable {Y : Type} [Fintype Y] (C : Cell Y)

def law (s : Bool × Bool × Y) :=
  (1/2)*weight (C.pre*C.productive s.1) s.2.1 * C.response s.1 s.2.2

theorem normalized : Law C.law := by
  constructor
  · rintro ⟨b,i,y⟩
    have hc := C.ready
    have hp := C.success b
    refine mul_nonneg (mul_nonneg (by norm_num) ?_) ((C.legal _).nn _)
    cases i
    · exact sub_nonneg.mpr (mul_le_one₀ hc.2 hp.1.le hp.2)
    exact (mul_pos hc.1 hp.1).le
  simp only [Fintype.sum_prod_type,law,←mul_sum,fun b => (C.legal b).sum,mul_one]
  simp [weight]

def opportunity : Window (Bool × Bool × Y) Y where
  density := C.law
  law := C.normalized
  enters x := x.2.1
  report x := x.2.2

theorem measurement (f : Y → ℝ) :
    C.opportunity.observe f =
    C.pre/2*(C.productive true * expectation (C.response true) f +
      C.productive false * expectation (C.response false) f) := by
  simp only [Window.observe,opportunity,Fintype.sum_prod_type,Fintype.sum_bool,law,
    Bool.false_eq_true,if_false,if_true,weight,sum_const_zero,add_zero,mul_assoc,
    ←mul_sum,expectation]
  ring

theorem loaded :
    C.opportunity.entry = C.pre*(C.productive true+C.productive false)/2 := by
  rw [Window.entry,C.measurement]
  simp only [expectation,mul_one,fun b => (C.legal b).sum]
  ring

theorem entered : 0 < C.opportunity.entry := by
  rw [C.loaded]
  exact div_pos (mul_pos C.ready.1 (add_pos (C.success _).1 (C.success _).1)) (by norm_num)

theorem observed (y : Y) :
    C.opportunity.marked y =
      let p := flip (C.productive true) (C.productive false)
      p*C.response true y+(1-p)*C.response false y := by
  rw [Window.marked,C.measurement,C.loaded]
  have h := add_pos (C.success true).1 (C.success false).1
  have hn := C.ready.1
  simp [expectation,flip]
  field_simp
  ring

def instrument (v : Y → ℝ) (hv : ∀ i, |v i| ≤ 1) : Commit.Device :=
  ⟨Y,‹_›,C.opportunity.marked,v,C.opportunity.marked_law C.entered,hv⟩

theorem instrument_value (v : Y → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    (C.instrument v hv).value =
      let p := flip (C.productive true) (C.productive false)
      p*expectation (C.response true) v + (1-p)*expectation (C.response false) v := by
  simp only [Commit.Device.value,instrument,expectation,C.observed,add_mul,mul_assoc,
    sum_add_distrib,←mul_sum]

theorem actual (v : Y → ℝ) (hv : ∀ i, |v i| ≤ 1)
    {n : ℕ} (y : Fin n → Y) (hp : 0 < (C.instrument v hv).probability y) :
    ∃ x : Fin n → Bool × Bool × Y,
      (∀ i, (x i).2.1 = true ∧ (x i).2.2 = y i) ∧ 0 < ∏ i, C.law (x i) :=
  C.opportunity.realised y hp C.entered

end Cell
end RenewableSelfRevision.JointLearning

