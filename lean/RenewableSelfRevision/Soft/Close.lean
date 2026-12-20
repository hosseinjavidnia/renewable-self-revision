import RenewableSelfRevision.Soft.Deficits
import RenewableSelfRevision.Joint.Pressure

noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law Real Reserve Coefficient Joint Upper
variable {S A X ι E : Type*} [Fintype A] [Fintype S] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : ι → E →L[ℝ] ℝ)
  {G : Set (ι → ℝ)} {γ B K C d e : ℝ} {M n : ℕ}

def lines (ℓ : ι → E →L[ℝ] ℝ) (Y : S → A → E) := fun j i a => ℓ j (Y i a)
def error (K C : ℝ) (M L : ℕ) (e B : ℝ) :=
  e + ((M+2:ℝ)*K*L)/B + 2*(C*C+2*C)/B

theorem error_limit (K C : ℝ) (M L : ℕ) {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun B => error K C M L (e B) B) atTop (𝓝 0) := by
  simpa only [add_zero] using
    (he.add (tendsto_id.const_div_atTop ((M+2:ℝ)*K*L))).add (tendsto_id.const_div_atTop (2*(C*C+2*C)))

theorem close (hg : Geometry G γ) (hB : 0 < B) (he : 0 ≤ e)
    (hk : Q.Bounds o Y (single (lines ℓ Y)) ℓ C) (hK : 0 ≤ K) (L : ℕ)
    (i : S) (w : List A) (T : ℝ)
    (hw : Q.endpoints (single (lines ℓ Y)) (near G ((1+e)*B) ((M+2:ℝ)*K*L)) 0 i w) :
    (error K C M L e B,Q.scaledPath (Q.correct o Y) i T B w) ∈
      relaxed T G (ContinuousLinearMap.pi ℓ) := by
  have hc := hk.pos
  have hh (j i a) : net (single (lines ℓ Y) j) i a = ℓ j (Y i a) := by
    simp [net,single,lines]
  refine relaxed_of_margin _ hg.down hg.nn (by unfold error; positivity) _ (fun t => ?_)
  obtain ⟨g,hg',hm⟩ := hw (w.take (ticks B t)) (w.drop (ticks B t))
    (List.take_append_drop ..).symm
  have h : WithinMargin G (e+((M+2:ℝ)*K*L)/B)
      (fun j => Q.balances (single (lines ℓ Y)) 0 i (w.take (ticks B t)) j / B) := by
    refine ⟨g,hg',fun j => ?_⟩
    rw [div_le_iff₀ hB,add_mul,add_mul,div_mul_cancel₀ _ hB.ne']
    linarith only [hm j,mul_le_mul_of_nonneg_right (hg.cap g hg' j) (mul_nonneg he hB.le)]
  refine h.of_le_add (fun j => ?_)
  exact Q.reflected_upper (single (lines ℓ Y) j) hB (le_refl 0)
    (Q.tracks_all o Y _ ℓ hk hB hh _ _ _ j) t
    (RenewableSelfRevision.Wiener.prefix_bounded (RenewableSelfRevision.Wiener.project (ContinuousLinearMap.pi ℓ) T
      (Q.scaledPath (Q.correct o Y) i T B w)) t j)

theorem member {R : Rule S A X} {x : X → ι → ℝ} {H : S → A → ℝ}
    (hg : Geometry G γ) (hB : 0 < B) (he : 0 ≤ e)
    (hk : Q.Bounds o Y (single (lines ℓ Y)) ℓ C)
    (s : Rules Q R G ((1+e)*B) K (lines ℓ Y) H x)
    {i : S} {z : X} {w : List A} {r : ℝ} {k L : ℕ} (T : ℝ)
    (h : Extension Q R M n i z w r k) (hle : k ≤ L) :
    (error K C M L e B,Q.scaledPath (Q.correct o Y) i T B (w.take n)) ∈
      relaxed T G (ContinuousLinearMap.pi ℓ) := by
  have hγ := hg.pos
  have h0 : near G ((1+e)*B) 0 (0:ι → ℝ) :=
    ⟨_,hg.box,fun j => by simp only [Pi.zero_apply,add_zero]; positivity⟩
  have h1 := s.prefix h le_rfl (le_refl 0) (fun l => by simpa using s.nn z l) h0
  apply close Q o Y ℓ hg hB he hk s.pos
  intro a b eq
  have h2 := h1 a (b++w.drop n) (by rw [← List.append_assoc,← eq,List.take_append_drop])
  exact h2.up (by rw [zero_add]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (mul_nonneg (by positivity) s.pos))

end RenewableSelfRevision.Soft
