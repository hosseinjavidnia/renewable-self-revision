import RenewableSelfRevision.Kinetic.Volterra

/-! The two-parameter propagator, its uniqueness at both ends, Duhamel's
identity and the restriction and concatenation rules. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic
open Predictor Set Real Finset Filter MeasureTheory intervalIntegral
open scoped Classical Matrix Matrix.Norms.Operator NNReal Topology

variable {S : Type*} [Fintype S] {a b c d t : ℝ} {Q R : ℝ → Mat S}
    (hab : a ≤ b) (h : Bounded Q c) (k : Bounded R d)

def run (hab : a ≤ b) (h : Bounded Q c) := solution true hab h b

theorem stochastic : Stochastic (run hab h) := probability true hab h b

theorem interchange {L V : ℝ → Mat S}
    (hl : Continuous L) (hv : Continuous V)
    (hu : ∀ t ∈ Icc a b, L t = 1 + ∫ u in a..t, L u * Q u)
    (hw : ∀ t ∈ Icc a b, V t = 1 + ∫ u in t..b, R u * V u)
    (hq : IntervalIntegrable Q volume a b) (hr : IntervalIntegrable R volume a b)
    (he : a ≤ b) :
    L b - V a = ∫ u in a..b, L u * (Q u - R u) * V u := by
  rw [cancel he (hq.continuousOn_mul hl.continuousOn)
      (hr.mul_continuousOn hv.continuousOn) hu hw]
  simp only [mul_sub,sub_mul,mul_assoc]

theorem reverse :
    run hab h - solution false hab k a =
      ∫ u in a..b, solution true hab h u * (Q u - R u) * solution false hab k u :=
  interchange (solution true hab h).continuous (solution false hab k).continuous
    (fun _ => forward hab h) (fun _ => backward hab k) (h.integrable _ _) (k.integrable _ _) hab

theorem same {R' : ℝ → Mat S} (k' : Bounded R' d) (he : EqOn Q R' (Icc a b)) :
    run hab h = solution false hab k' a := by
  rw [←sub_eq_zero,reverse hab h k']
  refine Eq.trans (b:=∫ _ in a..b, (0:Mat S)) ?_ (by simp)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro x hx
  simp only [he hx,sub_self,mul_zero,zero_mul]

theorem equal : run hab h = solution false hab h a := same hab h h fun _ _ => rfl

theorem constant {P : Mat S} (hP : Generator P) (hc : 0 < c) (hb : ‖P‖ ≤ c) :
    run hab (show Bounded (fun _ => P) c from
      ⟨hc,stronglyMeasurable_const,fun _ => hP,fun _ => hb⟩) = flow P (b-a) := by
  let k : Bounded (fun _ => P) c :=
    ⟨hc,stronglyMeasurable_const,fun _ => hP,fun _ => hb⟩
  let L (t : ℝ) := flow P (t-a)
  have hc' : Continuous L := by unfold L flow; fun_prop
  have he (t : ℝ) (_ : t ∈ Icc a b) : L t = 1 + ∫ u in a..t, L u * P := by
    have hd (x : ℝ) : HasDerivAt L (L x * P) x := by
      simpa only [mul_one,one_smul] using (Predictor.forward P (x-a)).scomp x
        ((hasDerivAt_id' x).sub_const a)
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((hc'.mul continuous_const).intervalIntegrable _ _),show L a = 1 by
        simp [L,flow_zero],add_sub_cancel]
  have hu := interchange hc' (solution false hab k).continuous he
    (fun _ => backward hab k) (k.integrable _ _) (k.integrable _ _) hab
  simp only [sub_self,mul_zero,zero_mul,intervalIntegral.integral_zero,sub_eq_zero] at hu
  exact (equal hab k).trans hu.symm

theorem front (ht : t ∈ Icc a b) : solution true hab h t = run ht.1 h := by
  have hu := interchange (solution true hab h).continuous (solution false ht.1 h).continuous
    (fun _ hs => forward hab h ⟨hs.1,hs.2.trans ht.2⟩) (fun _ => backward ht.1 h)
    (h.integrable _ _) (h.integrable _ _) ht.1
  simp only [sub_self,mul_zero,zero_mul,intervalIntegral.integral_zero,sub_eq_zero] at hu
  exact hu.trans (equal _ _).symm

theorem rear (ht : t ∈ Icc a b) : solution false hab h t = run ht.2 h := by
  have hu := interchange (solution true ht.2 h).continuous (solution false hab h).continuous
    (fun _ => forward ht.2 h) (fun _ hs => backward hab h ⟨ht.1.trans hs.1,hs.2⟩)
    (h.integrable _ _) (h.integrable _ _) ht.2
  simp only [sub_self,mul_zero,zero_mul,intervalIntegral.integral_zero,sub_eq_zero] at hu
  exact hu.symm

theorem duhamel : run hab h - run hab k =
    ∫ u in a..b, solution true hab h u * (Q u - R u) * solution false hab k u := by
  rw [equal hab k]
  exact reverse hab h k

theorem perturb : ‖run hab h - run hab k‖ ≤ ∫ u in a..b, ‖Q u - R u‖ := by
  rw [duhamel]
  refine intervalIntegral.norm_integral_le_of_norm_le hab
    (Eventually.of_forall fun x _ => ?_) (((h.integrable _ _).sub (k.integrable _ _)).norm)
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm false hab k x)).trans
    ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (norm true hab h x))))

end RenewableSelfRevision.Kinetic
