import RenewableSelfRevision.Spill.Concentrate
noncomputable section
namespace RenewableSelfRevision.Spill
open Markov Markov.Law Coefficient Lower Upper Filter Topology MeasureTheory Real
open scoped Classical InnerProductSpace
variable {κ ι S A E : Type*} [Fintype S] [Fintype A] [Fintype κ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (service : ℝ → S → List A → Prop)
  (L : κ → S → A → List ℝ) (R : ι → S → A → List ℝ)
  (ℓ : ι → E →L[ℝ] ℝ) {D : Set (ι → ℝ)}
  {γ : ℝ} {e : ℝ → ℝ}
variable (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a)) (hd : Joint.Geometry D γ)
    (hr : Joint.Readiness Q service L R D e)
open Reserve

/-- Count the excess of each individual offered deposit over the
currently unfilled space. A debit has zero contribution. -/
def excess (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::w => max 0 (-(x+a)) + excess (max 0 (x+a)) w

theorem excess_nn (x : ℝ) (w : List ℝ) : 0 ≤ excess x w := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons a w ih => exact add_nonneg (le_max_left ..) (ih _)

theorem account (x : ℝ) (w : List ℝ) : run x w = x + w.sum + excess x w := by
  induction w generalizing x with
  | nil => simp [run,excess]
  | cons a w ih =>
    rw [run,List.sum_cons,excess,ih]
    rcases le_total (0:ℝ) (x+a) with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
      ring
    rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]
    ring

def counter (j : ι) (i : S) (w : List A) := excess 0 (Q.book (R j) i w)

include he in
omit [Fintype S] [Fintype ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem lossless (j : ι) (i : S) (w : List A) :
    Q.balances R 0 i w j = ℓ j (Q.accumulated Y i w) + counter Q R j i w := by
  rw [balances,account,Pi.zero_apply,zero_add,book_sum]
  congr 1
  induction w generalizing i with
  | nil => simp [accumulated]
  | cons a w ih => rw [accumulated,accumulated,he,ih,map_add]

include hd hr in
omit [Fintype κ] [Fintype ι] [Fintype S] in
theorem guard :
    ∀ᶠ B in atTop, ∀ i w, Q.admissible i w → service B i w →
      ∀ j, Q.balances R 0 i w j ∈ Set.Icc (0:ℝ) (2*B) := by
  filter_upwards [hr.outer,hr.nonneg,hr.vanish.eventually_lt_const one_pos,
    eventually_gt_atTop (0:ℝ)] with B ho he hb hp i w ha hs j
  obtain ⟨x,hx,h⟩ := ho i w ha hs
  obtain ⟨y,hy,hy'⟩ := h w [] (List.append_nil _).symm
  refine ⟨Q.balances_nn R le_rfl i w j,?_⟩
  have hh : Q.balances R x i w j ≤ 2*B := by
    rw [hy']
    exact le_trans (mul_le_of_le_one_right (by positivity) (hd.cap _ hy _))
      (mul_le_mul_of_nonneg_right (by linarith) hp.le)
  unfold balances at hh ⊢
  obtain ⟨hl,hu⟩ := (run_le (hx j) _ _).mp hh
  exact (run_le (show 0 ≤ (0:ι → ℝ) j from le_rfl) _ _).mpr
    ⟨le_trans (add_le_add_right (hx j) _) hl,hu⟩

def scaled (j : ι) (B : ℝ) (i : S) (w : List A) := B*counter Q R j i w/w.length

include hy he hL hd hr in
theorem measurement (j : ι) {δ : ℝ} (hδ : 0 < δ) :
    rare Q service (fun B i w => δ ≤
      |scaled Q R j B i w - spill (ContinuousLinearMap.pi ℓ) D (lawMap Q o Y) hd j|) := by
  have hf := concentrate Q o Y service L R ℓ hy hL he hd hr (ℓ j) (half_pos hδ)
  apply smaller Q service hf
  filter_upwards [guard Q service L R hd hr,eventually_gt_atTop (0:ℝ)] with B hg hb
  have ht := (tendsto_natCast_atTop_atTop.const_div_atTop (B*(2*B))).eventually_lt_const
    (half_pos hδ)
  filter_upwards [ht,eventually_gt_atTop (0:ℕ)] with n hn hp i w hw ha hs hh
  have hu := hg i w ha hs j
  have hl : 0 ≤ B * Q.balances R 0 i w j / w.length :=
    div_nonneg (mul_nonneg hb.le hu.1) (by positivity)
  have hc : B * Q.balances R 0 i w j / w.length < δ/2 := by
    rw [hw]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 hb.le)
      (by positivity)) hn
  have id : B * Q.balances R 0 i w j / w.length =
      reading Q Y (ℓ j) B i w + scaled Q R j B i w := by
    rw [lossless Q Y R ℓ he,mul_add,add_div]
    rfl
  change δ ≤ |scaled Q R j B i w - -centerAt Q o Y ℓ hd (ℓ j)| at hh
  by_contra! hh'
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hh'
  exact (not_lt.mpr hh) (abs_lt.mpr (by constructor <;> linarith only [id,hc,hl,h₁,h₂,hδ]))

end RenewableSelfRevision.Spill
