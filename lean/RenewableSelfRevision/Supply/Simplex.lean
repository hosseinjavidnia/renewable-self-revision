import RenewableSelfRevision.Supply.Entropy
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Real Entry Entry.Graph
open scoped Classical
variable {S E J : Type*} [Fintype E] {D : Set E} {x y : E → ℝ}

def face (D : Set E) := {x : E → ℝ | Simplex x ∧ ∀ e, e ∉ D → x e = 0}

theorem face_compact (D : Set E) : IsCompact (face D) := by
  change IsCompact (stdSimplex ℝ E ∩ {x : E → ℝ | ∀ e, e ∉ D → x e = 0})
  apply (isCompact_stdSimplex E).inter_right
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun e => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply e) continuous_const

theorem face_mix (hx : x ∈ face D) (hy : y ∈ face D)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    a • x + b • y ∈ face D := by
  refine ⟨⟨fun e => add_nonneg (mul_nonneg ha (hx.1.1 e)) (mul_nonneg hb (hy.1.1 e)),?_⟩,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum,
      hx.1.2,hy.1.2,mul_one,hab]
  · intro e he
    simp [hx.2 e he,hy.2 e he]

variable (g : E → J → ℝ)

def mean (x : E → ℝ) (j : J) := ∑ e, x e * g e j

theorem mean_continuous : Continuous (mean g) := by
  unfold mean
  fun_prop

theorem mean_mix (a b : ℝ) (x y : E → ℝ) :
    mean g (a • x + b • y) = a • mean g x + b • mean g y := by
  ext
  simp [mean,add_mul,mul_assoc,sum_add_distrib,mul_sum]

def feasible (D : Set E) := {x | x ∈ face D ∧ 0 ≤ mean g x}

theorem feasible_compact (D : Set E) : IsCompact (feasible g D) :=
  (face_compact D).inter_right (isClosed_le continuous_const (mean_continuous g))

theorem feasible_mix (hx : x ∈ feasible g D) (hy : y ∈ feasible g D)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    a • x + b • y ∈ feasible g D := by
  refine ⟨face_mix hx.1 hy.1 ha hb hab,?_⟩
  rw [mean_mix]
  exact fun j => add_nonneg (mul_nonneg ha (hx.2 j)) (mul_nonneg hb (hy.2 j))

variable [Fintype S] (G : Graph S E)

def down (D : Set E) :=
  {u : (J → ℝ) × ℝ | ∃ x ∈ face D, u ≤ (mean g x, G.entropy x)}

theorem down_closed (D : Set E) : IsClosed (down g G D) := by
  letI : CompactSpace (face D) := isCompact_iff_compactSpace.mp (face_compact D)
  let f : (face D) → (J → ℝ) × ℝ := fun x => (mean g x,G.entropy x)
  have hc : Continuous f := ((mean_continuous g).prodMk G.entropy_continuous).comp
    continuous_subtype_val
  have he : down g G D = Prod.fst ''
      {u : ((J → ℝ) × ℝ) × (face D) | u.1 ≤ f u.2} := by
    ext z
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨(z,⟨x,hx⟩),he,rfl⟩
    · rintro ⟨⟨_,x⟩,h,rfl⟩
      exact ⟨x,x.property,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_le continuous_fst (hc.comp continuous_snd))

theorem down_convex (D : Set E) : Convex ℝ (down g G D) := by
  rintro u ⟨x,hx,h⟩ v ⟨y,hy,k⟩ a b ha hb hab
  refine ⟨_,face_mix hx hy ha hb hab,?_⟩
  rw [mean_mix]
  exact ⟨fun j => add_le_add (mul_le_mul_of_nonneg_left (h.1 j) ha)
    (mul_le_mul_of_nonneg_left (k.1 j) hb),
    (add_le_add (mul_le_mul_of_nonneg_left h.2 ha)
    (mul_le_mul_of_nonneg_left k.2 hb)).trans (mix_entropy G hx.1.1 hy.1.1 ha hb hab)⟩

end RenewableSelfRevision.Supply
