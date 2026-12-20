import RenewableSelfRevision.Boundary.Wait

/-! S12.9, H04 and S12.17. The positive-probability path witness uses
exponential holding laws with no deterministic wait. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore
open Set MeasureTheory Real Filter Topology
open RenewableSelfRevision.Boundary.Clock
open scoped ENNReal Classical

theorem repeated {p : ℝ} {q : ℕ → ℝ} (hp : 0 ≤ p) (h0 : q 0 = 1)
    (h : ∀ i, q i * p ≤ q (i+1)) (n : ℕ) : p^n ≤ q n := by
  simpa [h0] using Boundary.conditional_product (c:=fun _ => p) (fun _ => hp) h n

theorem mortality {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    (∀ n : ℕ, 0 < p^n) ∧ Tendsto (fun n : ℕ => p^n) atTop (𝓝 (0:ℝ)) :=
  ⟨fun n => pow_pos hp n,tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hu⟩

namespace Slots
variable {n : ℕ} (a b : Fin n → ℝ) (T : ℝ)
def gap (n : ℕ) (T : ℝ) := T/(n+1)
def races := Measure.pi (fun i => (timer (a i)).prod (timer (b i)))
def wins := univ.pi (fun i : Fin n => Ioc (0:ℝ) (gap n T) ×ˢ quiet (b i) (gap n T))

theorem enough (ht : 0 < T) {w : Fin n → ℝ × ℝ} (h : w ∈ wins b T) :
    (∀ i, 0 < (w i).1 ∧ (0 < b i → (w i).1 < (w i).2)) ∧
    ∑ i, (w i).1 < T := by
  have win (i : Fin n) : (w i).1 ∈ Ioc (0:ℝ) (gap n T) ∧ (w i).2 ∈ quiet (b i) (gap n T) :=
    h i (mem_univ _)
  refine ⟨fun i => ⟨(win i).1.1,fun hb => (win i).1.2.trans_lt ((win i).2 hb)⟩,?_⟩
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (win i).1.2)
  apply he.trans_lt
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,gap]
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  linarith

theorem positive (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i) (ht : 0 < T) :
    0 < (races a b).real (wins b T) := by
  have hδ : 0 < gap n T := by unfold gap; positivity
  rw [races,wins,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  apply Finset.prod_pos
  intro i _
  rw [Measure.prod_prod, ENNReal.toReal_mul, one (hb i) hδ.le,
    ENNReal.toReal_ofReal (exp_pos _).le]
  apply mul_pos _ (exp_pos _)
  rw [timer,if_pos (ha i),show Ioc (0:ℝ) (gap n T) = Ioi 0 \ Ioi (gap n T) by
    ext; simp,measure_diff (Ioi_subset_Ioi hδ.le) measurableSet_Ioi.nullMeasurableSet]
  · rw [Remote.Entry.tail (ha i) le_rfl,Remote.Entry.tail (ha i) hδ.le,mul_zero,
      neg_zero,exp_zero,ENNReal.toReal_sub_of_le,ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (exp_pos _).le]
    · exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (ha i) hδ)))
    · exact ENNReal.ofReal_le_ofReal (exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_pos (ha i) hδ).le))
    · exact ENNReal.ofReal_ne_top
  · rw [Remote.Entry.tail (ha i) hδ.le]
    exact ENNReal.ofReal_ne_top

/-- A terminal hold through a fixed decision time is also available
in the finite-rate pure jump case. Include no competing transition
for a whole extra window after arrival. -/
theorem hold (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i) (ht : 0 < T)
    {k : ℝ} (hk : 0 ≤ k) :
    0 < ((races a b).prod (timer k)).real (wins b T ×ˢ quiet k T) := by
  rw [padded _ hk ht.le]
  exact mul_pos (positive a b T ha hb ht) (exp_pos _)

end Slots

theorem protectedWait {c r h k L : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hl : 0 ≤ L) :
    let q := c * (clocks (fun j : Bool => if j then k else h)).real
      (RenewableSelfRevision.Boundary.Clock.none (fun j : Bool => if j then k else h) L) * r
    q = c*exp (-((h+k)*L))*r ∧ 0 < q := by
  dsimp only
  rw [no_event_real (fun j => by split <;> assumption) hl,Fintype.sum_bool]
  simp only [Bool.false_eq_true,if_false,if_true,add_comm k h]
  exact ⟨trivial,mul_pos (mul_pos hc (exp_pos _)) hr⟩

theorem restartLimit {h T : ℝ} (hh : 0 < h) :
    Tendsto (fun r : ℝ => Renewal.pulse r h T) (𝓝[>] 0) (𝓝 0) := by
  let f := fun r : ℝ => r/(r+h) * (1-exp (-(r+h)*T))
  have hc : ContinuousAt f 0 := by
    have hu : (0:ℝ)+h ≠ 0 := by linarith
    unfold f
    fun_prop (disch := assumption)
  have he : f 0 = 0 := by simp [f]
  have ht := hc.continuousWithinAt (s:=Ioi 0)
  rw [ContinuousWithinAt,he] at ht
  exact ht.congr' (by filter_upwards [self_mem_nhdsWithin] with r hr
                       using (Renewal.pulse_eq T hr hh.le).symm)

end RenewableSelfRevision.HistoricalCore
