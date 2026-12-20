import RenewableSelfRevision.Ensemble.External

open Finset Matrix
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble

variable {S H A O M L : Type*} [Fintype L]
    (next : H → A → O → H)
    (raw : H → A → O → S → S → L → ℝ)
    (step : M → L → M)
    (r : H → A → S → M → ℝ) (g : H → S → M → ℝ)

def tagged : Problem (S × M) H A O where
  next := next
  K h a o i j := ∑ l, if step i.2 l = j.2 then raw h a o i.1 j.1 l else 0
  price h a i := r h a i.1 i.2
  finish h i := g h i.1 i.2

variable [Fintype O] [Fintype S] [Fintype M]
def replay {n : ℕ} (h : H) (t : Tree A O n) (i : S) (m : M) : ℝ :=
  match t with
  | .leaf => g h i m
  | .node a d => r h a i m + ∑ o, ∑ j, ∑ l, raw h a o i j l *
    replay (next h a o) (d o) j (step m l)

/-- Marks never augment the information used by a next decision. -/
theorem hidden_labels {n : ℕ} (h : H) (t : Tree A O n) (i : S) (m : M) :
    (tagged next raw step r g).column h t (i,m) = replay next raw step r g h t i m := by
  induction t generalizing h i m with
  | leaf => simp [tagged,Problem.column,replay]
  | node a d ih =>
    rw [Problem.column,replay,Pi.add_apply,Finset.sum_apply]
    apply congrArg (_+·)
    apply sum_congr rfl
    intro o _
    rw [mulVec,dotProduct,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    simp only [show ∀ h a o, (tagged next raw step r g).next h a o = next h a o from
      fun _ _ _ => rfl,ih]
    simp only [tagged,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp

variable {D J Q : Type*} [Fintype D] [Fintype J] [Fintype A]

def profiles (key : H → D) (legal : (D → A) → Prop) (n : ℕ) (h : H)
    (P : Problem S H A O) (R : J → Problem S H A O) (σ : S → ℝ) :=
  (univ.filter legal).image fun t => fun j => (R j).score (P.read key t n h) h σ

theorem same_table (key : H → D) (legal : (D → A) → Prop) (n : ℕ) (h : H)
    (P : Problem S H A O) (R : J → Problem S H A O) (σ : S → ℝ) (z : J → ℝ) :
    z ∈ profiles key legal n h P R σ ↔ ∃ t : Tree A O n,
      (∀ j, (R j).score t h σ = z j) ∧
      ∃ T, legal T ∧ ∀ k b, P.branches key h t k b → b = T k := by
  rw [profiles,mem_image]
  constructor
  · rintro ⟨T,hT,rfl⟩
    exact ⟨_,fun j => rfl,T,(mem_filter.mp hT).2,(P.implements key T h _).mp rfl⟩
  rintro ⟨t,ht,T,hT,hb⟩
  rw [(P.implements key T h t).mpr hb] at ht
  exact ⟨T,mem_filter.mpr ⟨mem_univ _,hT⟩,funext ht⟩

def front (v : Finset (J → ℝ)) := v.filter fun x => ∀ y ∈ v, x ≤ y → y ≤ x

theorem nondominated (v : Finset (J → ℝ)) {x : J → ℝ} (hx : x ∈ v) :
    ∃ z ∈ front v, x ≤ z := by
  let w := v.filter (x ≤ ·)
  obtain ⟨z,hz,h⟩ := exists_max_image w (fun z => ∑ j, z j) ⟨x,mem_filter.mpr ⟨hx,le_rfl⟩⟩
  obtain ⟨hv,he⟩ := mem_filter.mp hz
  refine ⟨z,mem_filter.mpr ⟨hv,?_⟩,he⟩
  intro y hy hh j
  have ht := h y (mem_filter.mpr ⟨hy,he.trans hh⟩)
  exact le_of_not_gt fun hj => ht.not_gt (sum_lt_sum (fun i _ => hh i) ⟨j,mem_univ _,hj⟩)
end RenewableSelfRevision.Ensemble
