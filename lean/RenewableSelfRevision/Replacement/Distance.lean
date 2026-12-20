import RenewableSelfRevision.Replacement.Gap
import Mathlib.InformationTheory.Hamming
noncomputable section
namespace RenewableSelfRevision.Replacement
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {x y : ι → Bool} {a b : ℕ}

theorem between (ha : a ≤ hammingDist x y) :
    ∃ z, hammingDist x z = a ∧ hammingDist z y = hammingDist x y - a := by
  let d := Finset.univ.filter fun i => x i ≠ y i
  change a ≤ d.card at ha
  obtain ⟨s,hs,hh⟩ := Finset.exists_subset_card_eq ha
  let z : ι → Bool := fun i => if i ∈ s then y i else x i
  have he (i : ι) (hi : i ∈ s) : x i ≠ y i := (Finset.mem_filter.mp (hs hi)).2
  have h₁ : Finset.univ.filter (fun i => x i ≠ z i) = s := by
    ext i
    by_cases h : i ∈ s
    · simp [z,h,he i h]
    simp [z,h]
  have h₂ : Finset.univ.filter (fun i => z i ≠ y i) = d \ s := by
    ext i
    by_cases h : i ∈ s <;>simp [z,h,d]
  refine ⟨z,?_,?_⟩
  · rw [hammingDist,h₁,hh]
  rw [hammingDist,h₂,card_sdiff_of_subset hs,hh]
  rfl

theorem balls (h : a+b < hammingDist x y) :
    (∀ v w, hammingDist x v ≤ a → hammingDist y w ≤ b →
      hammingDist x y - a - b ≤ hammingDist v w) ∧
    ∃ v w, hammingDist x v = a ∧ hammingDist y w = b ∧
      hammingDist v w = hammingDist x y - a - b := by
  constructor
  · intro v w ha hb
    have hh := hammingDist_triangle x v y
    have hu := hammingDist_triangle v w y
    rw [hammingDist_comm y w] at hb
    omega
  obtain ⟨v,hv,hd⟩ := between (x:=x) (y:=y) (a:=a) (by omega)
  rw [hammingDist_comm v y] at hd
  obtain ⟨w,hw,hi⟩ := between (x:=y) (y:=v) (a:=b) (by omega)
  exact ⟨v,w,hv,hw,by rw [hammingDist_comm v w,hi,hd]⟩
end RenewableSelfRevision.Replacement
