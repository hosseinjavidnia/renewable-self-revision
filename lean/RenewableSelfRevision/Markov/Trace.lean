import RenewableSelfRevision.Markov.OrderedUse
import RenewableSelfRevision.Wiener.Reflection

/-! No change in inventory at a cut. The Poisson corrector contributes a
bounded displacement, regardless of the number of completed operations. -/
noncomputable section
namespace RenewableSelfRevision.Markov.Law
open RenewableSelfRevision.Reserve RenewableSelfRevision.Coefficient
variable {S A E : Type*} [Fintype A] (Q : Law S A)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem read_total (Y : S → A → E) (ℓ : E →L[ℝ] ℝ)
    {Z : S → A → ℝ} (h : ∀ i a, Z i a = ℓ (Y i a)) (i : S) (w : List A) :
    Q.accumulated Z i w = ℓ (Q.accumulated Y i w) := by
  induction w generalizing i with
  | nil => exact (map_zero ℓ).symm
  | cons a w ih => rw [accumulated,accumulated,map_add,h,ih]

def ticks (B : ℝ) {T : ℝ} (t : Time T) : ℕ := ⌊B^2*(t:ℝ)⌋₊

theorem ticks_mono (B : ℝ) {T : ℝ} : Monotone (@ticks B T) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h (sq_nonneg B))

def tracks (Z : S → A → ℝ) (i : S) (w : List A) (B C : ℝ) {T : ℝ} (v : Time T → ℝ) :=
  ∀ t, |B * v t - Q.partialSum Z i w (ticks B t)| ≤ C

theorem tracks_scaled [Fintype S] (o : S) (Y : S → A → E) (ℓ : E →L[ℝ] ℝ)
    {Z : S → A → ℝ} (h : ∀ i a, Z i a = ℓ (Y i a))
    {K U B : ℝ} (hK : 0 ≤ K) (hk : ∀ i a, ‖Q.correct o Y i a‖ ≤ K)
    (hu : ∀ i, |ℓ (Q.corrector o (Q.row Y) i)| ≤ U)
    (i : S) (w : List A) (T : ℝ) (hB : 0 < B) :
    Q.tracks Z i w B (‖ℓ‖*K + 2*U)
      (fun t => ℓ (Q.scaledPath (Q.correct o Y) i T B w t)) := by
  intro t
  change |B * ℓ (B⁻¹ • Q.line (Q.correct o Y) i w (B^2*(t:ℝ))) - _| ≤ _
  rw [map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hB.ne',one_mul,partialSum,
    Q.read_total Y ℓ h]
  have hb := Q.line_floor hk hK i w
    (mul_nonneg (sq_nonneg B) t.property.1)
  have hc := (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg ℓ))
  rw [Real.norm_eq_abs,map_sub,partialSum,telescope,map_sub,map_add] at hc
  change |ℓ _ - (ℓ _ + ℓ (Q.corrector o (Q.row Y) (Q.last i (w.take (ticks B t)))) - ℓ _)| ≤ _ at hc
  rw [abs_le]
  have ha := abs_le.mp (hu (Q.last i (w.take (ticks B t))))
  have hd := abs_le.mp (hu i)
  unfold ticks at ha hc ⊢
  constructor <;> linarith only [ha,hd,abs_le.mp hc]

variable (L : S → A → List ℝ) {i : S} {w : List A} {B C T x : ℝ} {v : Time T → ℝ}

theorem reflected_upper (hB : 0 < B) (hx : 0 ≤ x)
    (hv : Q.tracks (net L) i w B C v) (t : Time T)
    (hb : BddBelow (Set.range (fun s : Set.Iic t => v s.val))) :
    reflected 0 (v t) (Set.range (fun s : Set.Iic t => v s.val)) ≤
      run x (Q.book L i (w.take (ticks B t))) / B + 2*C/B := by
  rw [← add_div,reflected_le_iff hb]
  have ht := abs_le.mp (hv t)
  constructor
  · rw [le_div_iff₀ hB]
    have hu := ((run_le hx _ _).mp (le_refl (run x (Q.book L i (w.take (ticks B t)))))).1
    rw [book_sum] at hu
    unfold partialSum at ht
    linarith only [hu,ht,hx]
  · rintro _ ⟨s,rfl⟩
    rw [le_div_iff₀ hB]
    have he := Q.boundary_lower L hx i (w.take (ticks B t)) (ticks B s.val)
    have hl := ticks_mono B (show s.val ≤ t from s.property)
    rw [partialSum,List.take_take,min_eq_left hl] at he
    have hs := abs_le.mp (hv s.val)
    unfold partialSum at ht hs
    linarith only [he,ht,hs]

end RenewableSelfRevision.Markov.Law
