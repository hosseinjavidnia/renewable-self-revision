import RenewableSelfRevision.HistoricalSignalAudit.Theorem

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Responses
open Set Filter Topology
open scoped Classical

variable {m p q u v r : ℝ} {A : Type*}

theorem Bayes (hm : 0 < m) (hp : m ≤ p) (hq : m ≤ q)
    (hv : 0 ≤ v) (hvq : v ≤ q) (he : |u-v| ≤ r) (hf : |p-q| ≤ r) :
    |u/p-v/q| ≤ 2*r/m := by
  have hp' := hm.trans_le hp
  have hq' := hm.trans_le hq
  have hr := (abs_nonneg _).trans he
  rw [div_sub_div _ _ hp'.ne' hq'.ne',abs_div,abs_of_pos (mul_pos hp' hq'),
    show u*q-p*v = (u-v)*q+(q-p)*v by ring]
  apply le_trans (div_le_div_of_nonneg_right (abs_add_le _ _) (mul_pos hp' hq').le)
  rw [abs_mul,abs_mul,abs_of_pos hq',abs_of_nonneg hv,abs_sub_comm q p]
  apply le_trans (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right he hq'.le) (mul_le_mul hf hvq hv hr)) (mul_pos hp' hq').le)
  rw [show (r*q+r*q)/(p*q) = 2*r/p by field_simp;ring]
  exact div_le_div_of_nonneg_left (by positivity) hm hp

def oscillation (f : A → ℝ) := ⨆ z : A × A,|f z.1 - f z.2|

theorem perturb [Nonempty A] {f g : A → ℝ} (hf : ∀ a,f a ∈ Icc (0:ℝ) 1)
    (hg : ∀ a,g a ∈ Icc (0:ℝ) 1) (h : ∀ a,|f a-g a| ≤ r) :
    |oscillation f - oscillation g| ≤ 2*r := by
  have aux (F G : A → ℝ) (hG : ∀ a,G a ∈ Icc (0:ℝ) 1) (he : ∀ a,|F a-G a| ≤ r) :
      oscillation F ≤ oscillation G + 2*r := by
    have hu : BddAbove (range fun z : A × A => |G z.1-G z.2|) := by
      refine ⟨1,forall_mem_range.mpr ?_⟩
      intro z
      exact abs_le.mpr ⟨by linarith [(hG z.1).1,(hG z.2).2],
        by linarith [(hG z.1).2,(hG z.2).1]⟩
    apply ciSup_le
    intro z
    have hx : |G z.1-G z.2| ≤ oscillation G := le_ciSup hu z
    obtain ⟨ha,hb⟩ := abs_le.mp hx
    obtain ⟨hc,hd⟩ := abs_le.mp (he z.1)
    obtain ⟨he,hf⟩ := abs_le.mp (he z.2)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hh := aux f g hg h
  have he := aux g f hf (fun a => by rw [abs_sub_comm];exact h a)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Two states have the same probabilities for the trigger and the forecast
bit. In one state a trigger rewrites that predicted bit, in the other the
same input leaves the forecast constant. -/
def before (_ : Bool) : ℝ := 1/2
def after (h : Bool) : ℝ := if h then 1 else 1/2
def shift (h : Bool) := |before h - after h|

theorem hidden :
    (∀ x,before x ∈ Icc (1/2:ℝ) 1) ∧ before true=before false ∧
    shift true=1/2 ∧ shift false=0 ∧ ¬∃ g : ℝ → ℝ,∀ x,shift x=g (before x) := by
  refine ⟨by simp [before];norm_num,rfl,by norm_num [shift,before,after],
    by norm_num [shift,before,after],?_⟩
  rintro ⟨g,hg⟩
  have he := (hg true).trans (hg false).symm
  norm_num [shift,before,after] at he

theorem update {p' q' : ℝ} (he : |p-q| ≤ r) (hu : |p'-q'| ≤ v) :
    abs (|p-p'| - |q-q'|) ≤ r+v := by
  have hh := abs_abs_sub_abs_le_abs_sub (p-p') (q-q')
  rw [show p-p'-(q-q') = p-q+(q'-p') by ring] at hh
  exact hh.trans ((abs_add_le _ _).trans (add_le_add he (by rwa [abs_sub_comm])))




end RenewableSelfRevision.HistoricalSignalAudit.Responses
