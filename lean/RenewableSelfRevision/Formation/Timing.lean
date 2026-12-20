import RenewableSelfRevision.Formation.Test

open RenewableSelfRevision.Perron Filter Topology
noncomputable section
namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype S] [Nonempty S] [Fintype A]
  (s : Supply) (P : Block S A)

/-- A decision may ignore an opportunity. The production flag is
subsequent and unobserved, common to all successor states of the move. -/
def attempt (free : Bool) (B : ℕ) (g : S → ℕ → ℝ) (i : S) (k : ℕ) :=
  let v := s.b * s.load B (g i) k
  let w := if k = 0 then v else s.a * s.load B (g i) k +
    s.u*P.op (fun j => s.load B (g j) (k-1)) i
  if free then max v w else w

def value (free : Bool) (B : ℕ) : ℕ → S → ℕ → ℝ
  | 0 => fun _ _ => 1
  | n+1 => s.attempt P free B (value free B n)

omit [Fintype S] [Nonempty S] in
theorem attempt_mono (free : Bool) (B : ℕ) {g h : S → ℕ → ℝ}
    (hgh : ∀ i k, k ≤ B → g i k ≤ h i k) (i : S) (k : ℕ) (hk : k ≤ B) :
    s.attempt P free B g i k ≤ s.attempt P free B h i k := by
  have h1 := s.load_mono B (hgh i) hk
  have h2 := P.op_mono (x := fun j => s.load B (g j) (k-1))
    (y := fun j => s.load B (h j) (k-1))
    (fun j => s.load_mono B (hgh j) (by omega))
  have hm := mul_le_mul_of_nonneg_left h1 s.hb.le
  have hw := add_le_add (mul_le_mul_of_nonneg_left h1 s.apos.le)
    (mul_le_mul_of_nonneg_left (h2 i) s.hu.le)
  unfold attempt
  dsimp only
  split
  · apply max_le_max hm
    split <;> assumption
  split <;> assumption

theorem on_vector (root : P.eigen.root = s.v) (free : Bool) (B : ℕ) (g : ℕ → ℝ)
    (i : S) (k : ℕ) (d : ℝ) :
    s.attempt P free B (fun j l => d*P.eigen.v j*g l) i k =
    if free then max (d*P.eigen.v i*(s.b*s.load B g k)) (d*P.eigen.v i*s.step B g k)
    else d*P.eigen.v i*s.step B g k := by
  have he (j : S) (l : ℕ) :
      s.load B (fun t => d*P.eigen.v j*g t) l = d*P.eigen.v j*s.load B g l := by
    unfold load
    ring
  have h (l : ℕ) :
      P.op (fun j => d*P.eigen.v j*s.load B g l) i = d*s.v*P.eigen.v i*s.load B g l := by
    calc
      _ = P.op ((d * s.load B g l) • P.eigen.v) i := by
        apply congrArg (fun x => P.op x i)
        funext j
        simp only [Pi.smul_apply,smul_eq_mul]
        ring
      _ = _ := by
        rw [map_smul, Pi.smul_apply,smul_eq_mul,P.eigen.row,root]
        ring
  simp only [attempt, step, he,h,c]
  by_cases hk : k = 0 <;> cases free <;> simp only [hk, if_true, if_false, Bool.false_eq_true]
    <;> first | ring1 | congr 1 <;> ring

end RenewableSelfRevision.Formation.Supply

namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype S] [Nonempty S] [Fintype A]
  (s : Supply) (P : Block S A)

theorem upper (root : P.eigen.root = s.v) (free : Bool) (B : ℕ)
    (i : S) (k : ℕ) (hk : k ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, s.value P free B n i k ≤ C * s.price s.choice ^ n := by
  let z := s.choice
  have hz : z ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨s.pivot_range.1.trans_le s.chosen.range.1,s.chosen.range.2⟩
  let g := fun j : ℕ => 1/z^j
  have hg (j : ℕ) : 1 ≤ g j := by
    exact (one_le_div (pow_pos hz.1 _)).mpr (pow_le_one₀ hz.1.le hz.2)
  obtain ⟨i₀,_,h0⟩ := Finset.exists_min_image Finset.univ P.eigen.v Finset.univ_nonempty
  let c := (P.eigen.v i₀)⁻¹
  have hc : 0 < c := inv_pos.mpr (P.eigen.positive i₀)
  have he (j : S) : 1 ≤ c*P.eigen.v j :=
    (one_le_inv_mul₀ (P.eigen.positive _)).mpr (h0 _ (Finset.mem_univ _))
  have hu (n : ℕ) (j : S) (l : ℕ) (hl : l ≤ B) :
      s.value P free B n j l ≤ (c*s.price z^n)*P.eigen.v j*g l := by
    induction n generalizing j l with
    | zero =>
      rw [value, pow_zero,mul_one]
      exact one_le_mul_of_one_le_of_one_le (he _) (hg _)
    | succ n ih =>
      rw [value]
      apply (s.attempt_mono P free B ih j l hl).trans
      rw [s.on_vector P root]
      have hp := mul_pos (mul_pos hc (pow_pos (s.price_pos hz.1) n)) (P.eigen.positive j)
      have h := s.super B hz hl
      have h1 := mul_le_mul_of_nonneg_left h.1 hp.le
      have h2 := mul_le_mul_of_nonneg_left h.2 hp.le
      rw [pow_succ]
      change _ * (s.b * s.load B g l) ≤ _ * (s.price z * g l) at h1
      change _ * s.step B g l ≤ _ * (s.price z * g l) at h2
      split
      · exact max_le (by linarith) (by linarith)
      linarith
  refine ⟨c * P.eigen.v i * g k,
    mul_pos (mul_pos hc (P.eigen.positive i)) (one_pos.trans_le (hg _)), fun n => ?_⟩
  exact (hu n i k hk).trans_eq (by unfold z; ring)

theorem lower (root : P.eigen.root = s.v) (free : Bool) (B : ℕ)
    (i : S) (hB : 0 < B) {r : ℝ} (hr : 0 ≤ r) {g : ℕ → ℝ} (h : s.Sub B r g) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, C * r ^ n ≤ s.value P free B n i 1 := by
  obtain ⟨j₀,_,h0⟩ := Finset.exists_max_image Finset.univ P.eigen.v Finset.univ_nonempty
  obtain ⟨l₀,_,h1⟩ := Finset.exists_max_image (Finset.range (B+1)) g
    (Finset.nonempty_range_iff.mpr (by omega))
  have he (j : S) (l : ℕ) (hl : l ≤ B) : P.eigen.v j*g l ≤ P.eigen.v j₀*g l₀ :=
    mul_le_mul (h0 _ (Finset.mem_univ _)) (h1 _ (Finset.mem_range.mpr (by omega)))
      (h.nn _ hl) (P.eigen.positive _).le
  have hp := mul_pos (P.eigen.positive i) h.pos
  have hc' := hp.trans_le (he i 1 hB)
  let c := (P.eigen.v j₀*g l₀)⁻¹
  have hc : 0 < c := inv_pos.mpr hc'
  have hu (n : ℕ) (j : S) (l : ℕ) (hl : l ≤ B) :
      (c*r^n)*P.eigen.v j*g l ≤ s.value P free B n j l := by
    induction n generalizing j l with
    | zero =>
      rw [value, pow_zero,mul_one,mul_assoc]
      exact (inv_mul_le_one₀ hc').mpr (he j l hl)
    | succ n ih =>
      rw [value]
      apply le_trans _ (s.attempt_mono P free B ih j l hl)
      rw [s.on_vector P root]
      have h2 := mul_le_mul_of_nonneg_left (h.step _ hl)
        (mul_nonneg (mul_nonneg hc.le (pow_nonneg hr n)) (P.eigen.positive j).le)
      rw [pow_succ]
      split
      · apply le_max_of_le_right
        linarith
      linarith
  refine ⟨c*(P.eigen.v i*g 1), mul_pos hc hp, fun n => ?_⟩
  exact le_trans (le_of_eq (by ring)) (hu n i 1 hB)

end RenewableSelfRevision.Formation.Supply

namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype S] [Nonempty S] [Fintype A]
  (s : Supply) (P : Block S A)

omit [Fintype S] [Nonempty S] in
theorem value_nn (free : Bool) (B : ℕ) (n : ℕ) (i : S) (k : ℕ)
    (hk : k ≤ B) : 0 ≤ s.value P free B n i k := by
  induction n generalizing i k with
  | zero => simp [value]
  | succ n ih =>
    rw [value]
    apply le_trans _ (s.attempt_mono P free B (g := fun _ _ => 0) ih i k hk)
    simp [attempt,load,show (fun _ : S => (0:ℝ)) = 0 from rfl]

/-- Starting with the primer alone, the finite-capacity supremum is
attained in the limit by immediate deployment on funded opportunities.
Maximising the conditional value separately at every state and horizon
gives exactly the same limiting factor. -/
theorem supremum (root : P.eigen.root = s.v) (free : Bool) (i : S) :
    IsLUB {r₀ : ℝ | ∃ B : ℕ, 0 < B ∧ r₀ =
      Block.factor (fun n => s.value P free B n i 1)} (s.price s.choice) := by
  have hp := s.price_pos (s.pivot_range.1.trans_le s.chosen.range.1)
  constructor
  · rintro _ ⟨B,hB,rfl⟩
    obtain ⟨C,hC,h⟩ := s.upper P root free B i 1 hB
    exact Block.factor_le hC hp.le (fun n => s.value_nn P free B n i 1 hB) h
  · intro l hl
    by_contra! h
    obtain ⟨r,h1,h2⟩ := exists_between (max_lt h hp)
    obtain ⟨B,hB,g,hg⟩ := ((eventually_gt_atTop 0).and (s.attainable h2)).exists
    obtain ⟨C,hC,hc⟩ := s.upper P root free B i 1 hB
    obtain ⟨D,hD,hd⟩ := s.lower P root free B i hB
      ((le_max_right l (0:ℝ)).trans h1.le) hg
    have hh := (Block.factor_bounds hD hC ((le_max_right _ _).trans h1.le)
      hp.le (fun n => ⟨hd n,hc n⟩)).1
    exact (lt_of_le_of_lt (le_max_left _ _) h1).not_ge (hh.trans (hl ⟨B,hB,rfl⟩))

end RenewableSelfRevision.Formation.Supply
