import RenewableSelfRevision.Supply.PurgeGap

noncomputable section
namespace RenewableSelfRevision.Supply.Drive
open Finset Real Entry Entry.Graph Filter Topology Menu UnitLaw Matrix Sparse
open scoped Classical
variable {S E : Type} [Fintype E] [Fintype S] (D : Drive S E)
  {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1) {L : ℕ → ℝ} {k : ℕ}

def returnMass (δ : ℝ) (L : ℕ → ℝ) (M : ℕ) (i : Site S M) (n : ℕ) :=
  D.draw δ n i.1 (fun w _ => D.b^(n-funded M i.2.val w)*L (funded M i.2.val w))

theorem scalar_eq (M : ℕ) (i : Site S M) (n : ℕ) :
    survival (D.flush M δ hd).matrix (dirac i) n =
      D.draw δ n i.1 (fun w _ => D.pay n (funded M i.2.val w)) := by
  rw [survival,dirac_id,show (1:Site S M → ℝ) = contract M 1 from rfl,D.expansion]
  simp

theorem scalar_compare (hL : powerBounds L D.v k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (M : ℕ) (i : Site S M) (n : ℕ),
      c * survival (D.flush M δ hd).matrix (dirac i) n ≤ D.returnMass δ L M i n ∧
      D.returnMass δ L M i n ≤ C*(1+(n:ℝ))^k * survival (D.flush M δ hd).matrix (dirac i) n := by
  obtain ⟨c,C,hc,hC,hh⟩ := hL
  refine ⟨c,C,hc,hC,fun M i n => ?_⟩
  rw [D.scalar_eq,returnMass,←D.draw_mul,←D.draw_mul]
  constructor
  · apply D.draw_le hd
    intro w hw _
    let j := funded M i.2.val w
    have hj : j ≤ n := (funded_le _ _ _).trans hw.le
    rw [D.pay_eq hj,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (pow_pos D.blind _).le
    exact (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hc.le (one_le_pow₀ (by simp))) (pow_pos D.powered _).le).trans (hh j).1
  apply D.draw_le hd
  intro w hw _
  let j := funded M i.2.val w
  have hj : j ≤ n := (funded_le _ _ _).trans hw.le
  rw [D.pay_eq hj,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_pos D.blind _).le
  exact (hh j).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast Nat.add_le_add_left hj 1) _) hC.le) (pow_pos D.powered _).le)

theorem powered_limit (hL : powerBounds L D.v k) (M : ℕ) (i : Site S M) :
    Tendsto (fun n : ℕ => D.returnMass δ L M i n ^ (1/(n:ℝ)))
      atTop (𝓝 (peak (D.flush M δ hd).matrix (dirac i))) := by
  obtain ⟨c,C,hc,hC,hh⟩ := D.scalar_compare hd hL
  have hn := roots (D.flush M δ hd).nn (dirac_nn i)
  have hc' : Tendsto (fun n : ℕ => c^(1/(n:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=c)).rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl hc.ne')
  have hC' : Tendsto (fun n : ℕ => (C*(1+(n:ℝ))^k)^(1/(n:ℝ))) atTop (𝓝 1) := by
    have hu := ((tendsto_const_div_atTop_nhds_zero_nat (log C)).add
      (log_poly_limit one_pos k)).rexp
    simp only [one_mul,add_zero,exp_zero] at hu
    exact hu.congr fun n => by rw [rpow_def_of_pos (by positivity),log_mul hC.ne' (by positivity),
      mul_one_div,add_div]
  have hs (n : ℕ) : 0 ≤ survival (D.flush M δ hd).matrix (dirac i) n :=
    sum_nonneg fun j _ => mul_nonneg (dirac_nn i j)
      (positive.vec (pow_nn (D.flush M δ hd).nn _)
        (show (0:Site S M → ℝ) ≤ 1 from fun _ => zero_le_one) j)
  have hl := hc'.mul hn
  have hu := hC'.mul hn
  rw [one_mul] at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => ?_) (fun n => ?_)
  · rw [←mul_rpow hc.le (hs _)]
    exact rpow_le_rpow (mul_nonneg hc.le (hs _)) (hh M i n).1 (by positivity)
  rw [←mul_rpow (by positivity) (hs _)]
  exact rpow_le_rpow ((mul_nonneg hc.le (hs _)).trans (hh M i n).1) (hh M i n).2 (by positivity)

end RenewableSelfRevision.Supply.Drive
