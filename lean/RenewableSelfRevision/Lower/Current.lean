import RenewableSelfRevision.Lower.Funded

/-! No per-block rounding of a current. A single terminal correction and
one truncated block suffice for the empirical mark test. -/
noncomputable section
namespace RenewableSelfRevision.Lower
open Markov Markov.Law Coefficient Finset
variable {S A κ X E U V W : Type*} [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (L : κ → S → A → List ℝ)
  {T : ℝ} (ht : 0 < T) {i : S} {C : ℝ} {w : List A}
  (G : Set (X × C(Time T,E))) (update : X → C(Time T,E) → X)
  (pos : X → U) (H : E →L[ℝ] U)
  (J : E →L[ℝ] V) (P : E →L[ℝ] W)
  {k : ℕ} {s : S × X}

omit [Fintype S] in
theorem tail_charge {K : ℝ} (hk : ∀ i a, ‖P (Y i a)‖ ≤ K) (i : S) (w : List A) :
    ‖P (Q.accumulated Y i w)‖ ≤ w.length*K := by
  induction w generalizing i with
  | nil => simp [accumulated]
  | cons a w ih =>
    rw [accumulated,map_add,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm ((w.length:ℝ) * K)]
    exact (norm_add_le ..).trans (add_le_add (hk i a) (ih _))

theorem prefix_charge (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i w n, w.length ≤ n+N →
      ‖P (Q.accumulated Y i (w.take n))‖ ≤
      ‖P (Q.accumulated (Q.correct o Y) i w)‖ + D := by
  obtain ⟨K,hK,h⟩ := finite_bound (fun p : S × A => ‖P (Y p.1 p.2)‖)
  obtain ⟨U,hU,hu⟩ := finite_bound (fun i => ‖P (Q.corrector o (Q.row Y) i)‖)
  have he (i a) : ‖P (Y i a)‖ ≤ K := (le_abs_self _).trans (h (i,a))
  have hd (i) : ‖P (Q.corrector o (Q.row Y) i)‖ ≤ U := (le_abs_self _).trans (hu i)
  refine ⟨N*K+2*U,by positivity,?_⟩
  intro i w n hw
  have hn : (w.drop n).length ≤ N := by rw [List.length_drop]; omega
  have ht := (tail_charge Q Y P he (Q.last i (w.take n)) (w.drop n)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hK.le)
  have hfull : Q.accumulated Y i w =
      Q.accumulated Y i (w.take n) + Q.accumulated Y (Q.last i (w.take n)) (w.drop n) := by
    rw [← accumulated_append,List.take_append_drop]
  have hid : P (Q.accumulated Y i (w.take n)) =
      P (Q.accumulated (Q.correct o Y) i w) + P (Q.corrector o (Q.row Y) i) -
      P (Q.corrector o (Q.row Y) (Q.last i w)) -
      P (Q.accumulated Y (Q.last i (w.take n)) (w.drop n)) := by
    rw [telescope,hfull,map_sub,map_add,map_add]
    abel
  rw [hid]
  refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add (le_refl _) (hd _))) (hd _))) ht).trans ?_)
  linarith

def decomposes : Prop :=
  ∃ (A : V →L[ℝ] W) (D : U →L[ℝ] W), ∀ v ∈ support Q o (Q.correct o Y),
    P v = A (J v) + D (H v)

theorem projected_bound (hC : 0 < C) (hm : moves Q o (Q.correct o Y) ht G update pos H)
    {K : ℝ} (hk : 0 ≤ K) (hz : ∀ x, ‖pos x‖ ≤ K)
    (hd : decomposes Q o Y H J P) :
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ (k : ℕ) (s : S × X) (w : List A) (n : ℕ) (r : ℝ),
      Route Q (Q.correct o Y) L G update C k s w → w.length ≤ n+horizon T C →
      ‖C⁻¹ • J (Q.accumulated (Q.correct o Y) s.1 w)‖ ≤ r →
        ‖P (Q.accumulated Y s.1 (w.take n))‖ ≤ a*r+b := by
  obtain ⟨A',D,he⟩ := hd
  obtain ⟨d,hd,h⟩ := prefix_charge Q o Y P (horizon T C)
  refine ⟨C*‖A'‖ + 1,C*(‖D‖*(K+K))+d,by positivity,by positivity,?_⟩
  intro k s w n r hr hn hj
  let v := Q.accumulated (Q.correct o Y) s.1 w
  have hv : v ∈ support Q o (Q.correct o Y) :=
    driver_path Q o _ (hr.admissible Q _ L G update C)
  obtain ⟨y,hy⟩ := route_displacement Q o _ ht L G update pos H hm hr
  have hi : C⁻¹ • H v = pos y - pos s.2 := by rw [hy,add_sub_cancel_left]
  have hf : ‖C⁻¹ • H v‖ ≤ K+K := by rw [hi]; exact (norm_sub_le ..).trans (add_le_add (hz _) (hz _))
  have hbound : ‖C⁻¹ • P v‖ ≤ ‖A'‖*r + ‖D‖*(K+K) := by
    rw [he _ hv,smul_add,← map_smul A',← map_smul D]
    exact (norm_add_le ..).trans (add_le_add
      ((A'.le_opNorm _).trans (mul_le_mul_of_nonneg_left hj (norm_nonneg _)))
      ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _))))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hC),inv_mul_le_iff₀ hC] at hbound
  apply (h s.1 w n hn).trans
  change ‖P v‖ + d ≤ _
  linarith only [hbound,(norm_nonneg _).trans hj]

end RenewableSelfRevision.Lower
