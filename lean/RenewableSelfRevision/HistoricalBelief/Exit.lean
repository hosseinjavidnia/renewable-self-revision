import RenewableSelfRevision.HistoricalBelief.Words
import RenewableSelfRevision.HistoricalDynamics.Entrance

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief.Camera
open Finset
open scoped Matrix Classical
variable {S A O : Type*} [Fintype S] [Fintype O] [Fintype A]
    (D : Camera S A O) (π : Policy A O) (b : Belief S) (J : A → S → ℝ)

def debit (h : List (A × O)) :=
  ∑ a,π.k h a * ∑ i,D.raw π b h i * J a i

def flux (n : ℕ) := ∑ h : Fin n → A × O,D.debit π b J (List.ofFn h)

def loss (a : A) (i : S) := 1-J a i-∑ o,∑ j,D.K a o i j

theorem raw_nn (h : List (A × O)) (i : S) : 0 ≤ D.raw π b h i := by
  rw [state_law,Pi.smul_apply,smul_eq_mul]
  exact mul_nonneg (D.branch_nn _ _ _) ((D.stream b h).property.nn i)

theorem flux_nn (h : ∀ a i,0 ≤ J a i) (n : ℕ) : 0 ≤ D.flux π b J n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg ((π.law _).nn _)
    (sum_nonneg fun _ _ => mul_nonneg (D.raw_nn _ _ _ _) (h _ _))

theorem split (h : List (A × O)) :
    (∑ p : A × O,∑ j,D.raw π b (p::h) j) + D.debit π b J h +
       D.debit π b (D.loss J) h = ∑ i,D.raw π b h i := by
  rw [Fintype.sum_prod_type,debit,debit,←sum_add_distrib,←sum_add_distrib]
  conv_rhs => rw [←one_mul (∑ i,D.raw π b h i),←(π.law h).sum,sum_mul]
  apply sum_congr rfl
  intro a _
  simp only [step,Pi.smul_apply,smul_eq_mul,←mul_sum]
  have hw : (∑ o,∑ j,(D.raw π b h ᵥ* D.K a o) j) =
      ∑ i,D.raw π b h i * ∑ o,∑ j,D.K a o i j := by
    simp only [Matrix.vecMul,dotProduct,mul_sum]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun i o =>
      ∑ j,D.raw π b h i * D.K a o i j)]
    exact sum_congr rfl (fun _ _ => sum_comm)
  rw [hw,←mul_add,←mul_add,←sum_add_distrib,←sum_add_distrib]
  apply congrArg (π.k h a * ·)
  apply sum_congr rfl
  intro i _
  unfold loss
  ring

theorem survival (n : ℕ) :
    D.problem.alive π b (n+1) + D.flux π b J n + D.flux π b (D.loss J) n =
      D.problem.alive π b n := by
  rw [←finite_law,←finite_law,words n (fun w => ∑ i,D.raw π b w i),flux,flux,
    ←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => D.split π b J _

theorem totalMass (n : ℕ) :
    D.problem.alive π b n + (∑ i ∈ range n,D.flux π b J i) +
      (∑ i ∈ range n,D.flux π b (D.loss J) i) = 1 := by
  induction n with
  | zero => simp [Process.alive,Process.play]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    linarith [D.survival π b J n]

theorem finiteBound (hJ : ∀ a i,0 ≤ J a i) (hD : ∀ a i,0 ≤ D.loss J a i) (n : ℕ) :
    (∑ i ∈ range n,D.flux π b J i) ∈ Set.Icc (0:ℝ) 1 := by
  have ha : 0 ≤ D.problem.alive π b n := D.problem.playNonneg _ _ _ _
  have hh : 0 ≤ ∑ i ∈ range n,D.flux π b (D.loss J) i :=
    sum_nonneg fun i _ => D.flux_nn _ _ _ hD i
  exact ⟨sum_nonneg fun _ _ => D.flux_nn _ _ _ hJ _,
    by linarith [D.totalMass π b J n]⟩

theorem proper (hJ : ∀ a i,0 ≤ J a i) (hD : ∀ a i,0 ≤ D.loss J a i) :
    Summable (D.flux π b J) ∧ ∑' i,D.flux π b J i ≤ 1 := by
  have hn := D.flux_nn π b J hJ
  have hs := summable_of_sum_range_le hn (fun n => (D.finiteBound π b J hJ hD n).2)
  exact ⟨hs,le_of_tendsto' hs.hasSum.tendsto_sum_nat
    (fun n => (D.finiteBound π b J hJ hD n).2)⟩

/- Deterministic word policies choose the next action from observations alone. -/
variable (δ : List O → A)
def plain : Policy A O where
  k h a := if a = δ (h.map Prod.snd) then 1 else 0
  law _ := ⟨fun _ => by split <;> norm_num,by simp⟩

def row : List O → S → ℝ
  | [] => b.val
  | o::h => row h ᵥ* D.K (δ h) o

theorem projection (n : ℕ) (f : List O → S → ℝ) :
    (∑ w : Fin n → A × O,∑ i,D.raw (plain δ) b (List.ofFn w) i *
      f ((List.ofFn w).map Prod.snd) i) =
    ∑ y : Fin n → O,∑ i,D.row b δ (List.ofFn y) i * f (List.ofFn y) i := by
  induction n generalizing f with
  | zero => simp [raw,factor,joint,row]
  | succ n ih =>
    rw [words n (fun h => ∑ i,D.raw (plain δ) b h i * f (h.map Prod.snd) i),
      words n (fun h => ∑ i,D.row b δ h i * f h i)]
    let g := fun h i => ∑ o,∑ j,D.K (δ h) o i j * f (o::h) j
    apply Eq.trans _ ((ih g).trans _)
    · apply sum_congr rfl
      intro w _
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (δ ((List.ofFn w).map Prod.snd))]
      · simp only [step,plain,List.map_cons,if_true,one_smul]
        simp only [g,Matrix.vecMul,dotProduct,mul_sum,sum_mul,mul_assoc]
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      · intro a _ ha
        simp only [step,plain,if_neg ha,zero_smul,Pi.zero_apply,zero_mul,sum_const_zero]
      simp
    apply sum_congr rfl
    intro w _
    simp only [row,g,Matrix.vecMul,dotProduct,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm (f:=fun i o => ∑ j,D.row b δ (List.ofFn w) i *
      (D.K (δ (List.ofFn w)) o i j * f (o::List.ofFn w) j))]
    exact sum_congr rfl fun _ _ => sum_comm

theorem first (n : ℕ) :
    D.flux (plain δ) b J n =
    ∑ w : Fin n → O,∑ i,D.row b δ (List.ofFn w) i * J (δ (List.ofFn w)) i := by
  rw [←D.projection b δ n (fun h => J (δ h))]
  simp [flux,debit,plain]

end RenewableSelfRevision.HistoricalBelief.Camera
