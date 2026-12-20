import RenewableSelfRevision.HistoricalInformation.Extension

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Set Metric
variable {X : Type*} [PseudoMetricSpace X] {A : Set X} {v : A → ℝ} {L u : ℝ}

def low (v : A → ℝ) (L : ℝ) (x : X) := ⨆ b : A, v b-L*dist x b
def high (v : A → ℝ) (L : ℝ) (x : X) := ⨅ b : A, v b+L*dist x b

def fits (v : A → ℝ) (L : ℝ) (F : X → ℝ) :=
  bounded L F ∧ ∀ x : A,F x = v x

variable (hL : 0 ≤ L) (hv : bounded L v)

include hL hv in
theorem sandwich (x : X) (a b : A) :
    v a-L*dist x a ≤ v b+L*dist x b := by
  have hh := hv a b
  rw [Real.dist_eq,abs_le,Subtype.dist_eq] at hh
  have ht := dist_triangle (a:X) x (b:X)
  rw [dist_comm (a:X) x] at ht
  linarith [hh.2,mul_le_mul_of_nonneg_left ht hL]

include hL hv in
theorem limits (x : X) (a : A) :
    v a-L*dist x a ≤ low v L x ∧ high v L x ≤ v a+L*dist x a := by
  exact ⟨le_ciSup (show BddAbove (range (fun b : A => v b-L*dist x b)) from
    ⟨_,forall_mem_range.mpr (fun b => sandwich hL hv x b a)⟩) a,
    ciInf_le (show BddBelow (range (fun b : A => v b+L*dist x b)) from
      ⟨_,forall_mem_range.mpr (fun b => sandwich hL hv x a b)⟩) a⟩

include hL hv in
theorem envelopes (hA : A.Nonempty) :
    fits v L (low v L) ∧ fits v L (high v L) ∧ ∀ x, low v L x ≤ high v L x := by
  haveI : Nonempty A := hA.to_subtype
  have hp (x : X) : low v L x ≤ high v L x :=
    ciSup_le fun a => le_ciInf fun b => sandwich hL hv x a b
  have ht (x y : X) (a : A) : L*dist y a ≤ L*(dist x a+dist x y) :=
    mul_le_mul_of_nonneg_left (by linarith [dist_triangle y x (a:X),dist_comm x y]) hL
  have hl (x y : X) : low v L x - low v L y ≤ L*dist x y := by
    apply sub_le_iff_le_add.mpr
    apply ciSup_le
    intro a
    linarith [(limits hL hv y a).1,ht x y a]
  have hu (x y : X) : high v L x - high v L y ≤ L*dist x y := by
    rw [sub_le_comm]
    apply le_ciInf
    intro a
    linarith [(limits hL hv x a).2,ht y x a,dist_comm x y,
      congrArg (fun z => L*z) (dist_comm x y)]
  have he (a : A) : low v L a = v a ∧ high v L a = v a := by
    have hh := limits hL hv a a
    simp only [dist_self,mul_zero,sub_zero,add_zero] at hh
    exact ⟨le_antisymm ((hp _).trans hh.2) hh.1, le_antisymm hh.2 (hh.1.trans (hp _))⟩
  refine ⟨⟨?_,fun a => (he a).1⟩,⟨?_,fun a => (he a).2⟩,hp⟩
  · intro x y
    rw [Real.dist_eq,abs_sub_le_iff]
    exact ⟨hl x y,by rw [dist_comm];exact hl y x⟩
  · intro x y
    rw [Real.dist_eq,abs_sub_le_iff]
    exact ⟨hu x y,by rw [dist_comm];exact hu y x⟩

theorem restrict {F : X → ℝ} (h : fits v L F) : bounded L v := by
  intro x y
  rw [←h.2,←h.2]
  exact h.1 _ _

include hL in
theorem exists_iff (hA : A.Nonempty) : (∃ F,fits v L F) ↔ bounded L v :=
  ⟨fun ⟨_,h⟩ => restrict h,fun hh => ⟨_,(envelopes hL hh hA).1⟩⟩

include hL hv in
theorem width (hA : A.Nonempty) (x : X) :
    0 ≤ high v L x-low v L x ∧ high v L x-low v L x ≤ 2*L*infDist x A := by
  obtain ⟨hl,hu,hh⟩ := envelopes hL hv hA
  have he := near hL hA hu.1 hl.1
    (fun a ha => (hu.2 ⟨a,ha⟩).trans (hl.2 ⟨a,ha⟩).symm) x
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hh x))] at he
  exact ⟨sub_nonneg.mpr (hh x),he⟩

theorem mix {F G : X → ℝ} (hf : fits v L F) (hg : fits v L G)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    fits v L (fun x => (1-t)*F x+t*G x) := by
  have hh (x y : X) : (1-t)*(F x-F y)+t*(G x-G y) ≤ L*dist x y := by
    have hf' := hf.1 x y
    have hg' := hg.1 x y
    rw [Real.dist_eq,abs_le] at hf' hg'
    linarith [mul_le_mul_of_nonneg_left hf'.2 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hg'.2 ht.1]
  constructor
  · intro x y
    rw [Real.dist_eq,abs_le]
    have hx := hh y x
    rw [dist_comm] at hx
    constructor <;>linarith [hh x y]
  · intro a;dsimp only;rw [hf.2,hg.2];ring

include hL hv in
theorem interval (hA : A.Nonempty) (x : X) :
    (∃ F,fits v L F ∧ F x = u) ↔ u ∈ Icc (low v L x) (high v L x) := by
  haveI : Nonempty A := hA.to_subtype
  constructor
  · rintro ⟨F,h,rfl⟩
    have hh (a : A) := h.1 x a
    simp_rw [h.2,Real.dist_eq,abs_le] at hh
    exact ⟨ciSup_le fun a => by linarith [(hh a).1],le_ciInf fun a => by linarith [(hh a).2]⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨hl,hu,h⟩ := envelopes hL hv hA
    rcases (h x).eq_or_lt with he|he
    · exact ⟨_,hl,by linarith⟩
    let t := (u-low v L x)/(high v L x-low v L x)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith : 0 < high v L x-low v L x)).mpr (by linarith)⟩
    refine ⟨_,mix hl hu ht,?_⟩
    have hh : t*(high v L x-low v L x) = u-low v L x :=
      div_mul_cancel₀ _ (sub_pos.mpr he).ne'
    linarith

end RenewableSelfRevision.HistoricalInformation
