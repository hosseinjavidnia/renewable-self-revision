import RenewableSelfRevision.Supply.Dual

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Real Entry Entry.Graph
open scoped Classical

structure Menu (S E A J : Type) extends Graph S E where
  plan : E → A
  input : E → J → ℤ

/- All plan rows share the original edge alphabet. A singleton plan
models an installed controller with hidden modes. -/
namespace Menu
variable {S E A J : Type} (M : Menu S E A J) {D : Set E} {x : E → ℝ}

def rows : Graph (S × A) E where
  src e := (M.src e,M.plan e)
  dst e := (M.dst e,M.plan e)
  p := M.p
  pos := M.pos

def diff (e : E) (i : S) : ℤ :=
  (if M.dst e = i then 1 else 0) - (if M.src e = i then 1 else 0)

def feature (e : E) : J ⊕ S ⊕ S → ℤ :=
  Sum.elim (M.input e) (Sum.elim (M.diff e) (fun i => -M.diff e i))

def data (e : E) (j : J ⊕ S ⊕ S) := (M.feature e j : ℝ)
def material (e : E) (j : J) := (M.input e j : ℝ)

variable [Fintype E]

abbrev flows (D : Set E) := feasible M.data D
def paid := ∀ i, M.rows.out M.p i ≤ 1

theorem differences (x : E → ℝ) (i : S) :
    mean M.data x (.inr (.inl i)) = M.toGraph.incoming x i - M.toGraph.out x i ∧
    mean M.data x (.inr (.inr i)) = M.toGraph.out x i - M.toGraph.incoming x i := by
  simp only [mean,data,feature,Sum.elim_inr,Sum.elim_inl,diff,Int.cast_sub,Int.cast_neg,
    incoming,out,←sum_sub_distrib]
  constructor <;> refine sum_congr rfl fun e _ => ?_ <;>
    by_cases h : M.src e = i <;> by_cases k : M.dst e = i <;> simp [h,k]

theorem flows_iff :
    x ∈ M.flows D ↔ M.toGraph.Flow x ∧ 0 ≤ mean M.material x ∧ ∀ e, e ∉ D → x e = 0 := by
  constructor
  · rintro ⟨⟨hs,hx⟩,h⟩
    refine ⟨⟨hs,fun i => ?_⟩,fun j => h (.inl j),hx⟩
    have hu := h (.inr (.inl i))
    have hl := h (.inr (.inr i))
    rw [(M.differences x i).1] at hu
    rw [(M.differences x i).2] at hl
    exact le_antisymm (sub_nonneg.mp hl) (sub_nonneg.mp hu)
  · rintro ⟨hf,hu,hx⟩
    refine ⟨⟨hf.simplex,hx⟩,?_⟩
    rintro (j|i|i)
    · exact hu j
    · simp [(M.differences x i).1,hf.balanced i]
    · simp [(M.differences x i).2,hf.balanced i]

variable [Fintype S] [Fintype A]

abbrev value (x : E → ℝ) := M.rows.entropy x
theorem nonpositive (hp : M.paid) (hx : x ∈ M.flows D) : M.value x ≤ 0 :=
  no_bonus hx.1.1.1 hp

theorem conditional (hx : x ∈ M.flows D) :
    M.value x = ∑ e, if 0 < x e then x e *
      log (M.p e * M.rows.out x (M.src e,M.plan e) / x e) else 0 := by
  have he : M.value x = M.rows.objective x := (M.rows.objective_eq x hx.1.1.1).symm
  rw [he,objective]
  refine sum_congr rfl fun e _ => ?_
  rcases (hx.1.1.1 e).eq_or_lt with hz|hh
  · simp [←hz]
  rw [if_pos hh,M.rows.score_eq x hx.1.1.1 e hh]
  rfl

variable [Fintype J]

def tariff (θ : J → ℝ) (y : S → ℝ) (e : E) :=
  charge M.material θ e + y (M.dst e) - y (M.src e)

omit [Fintype E] [Fintype A] in
theorem charge_eq (w : J ⊕ S ⊕ S → ℝ) :
    charge M.data w = M.tariff (fun j => w (.inl j))
      (fun i => w (.inr (.inl i)) - w (.inr (.inr i))) := by
  ext e
  simp only [tariff,charge,material,data,feature,Fintype.sum_sum_type,Sum.elim_inr,
    Sum.elim_inl,diff,Int.cast_sub,Int.cast_neg,Int.cast_ite,Int.cast_one,Int.cast_zero,
    mul_neg,mul_sub,mul_ite,mul_one,mul_zero,sum_neg_distrib,sum_sub_distrib]
  simp
  ring

omit [Fintype E] [Fintype A] [Fintype S] in
theorem priced_eq (D : Set E) (θ : J → ℝ) {h : S → ℝ} (hh : ∀ i, 0 < h i) (e : E) :
    priced M.rows D (M.tariff θ (log ∘ h)) e =
    if e ∈ D then M.p e * exp (charge M.material θ e) * h (M.dst e) / h (M.src e) else 0 := by
  unfold priced
  split
  · simp only [tariff,Function.comp_apply,exp_sub,exp_add,exp_log (hh _)]
    change M.p e * (_ * _ / _) = _
    ring
  · rfl

end Menu
end RenewableSelfRevision.Supply
