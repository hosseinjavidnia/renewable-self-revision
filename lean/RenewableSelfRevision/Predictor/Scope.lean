import RenewableSelfRevision.Predictor.Coins
import RenewableSelfRevision.Predictor.Filter

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S] {Q P R : Matrix S S ℝ} {a b t : ℝ}

theorem bounded_payoff_counterexample :
    ∃ (ν η f : Bool → ℝ), Law ν ∧ Law η ∧ (∀ i, |f i| ≤ 2) ∧
      payoff ν (flow 0 1) f ∈ Icc (0:ℝ) 1 ∧ payoff η (flow 0 1) f ∈ Icc (0:ℝ) 1 ∧
      min 1 (tv ν η+1*‖(0:Matrix Bool Bool ℝ)-0‖) <
        |payoff ν (flow 0 1) f-payoff η (flow 0 1) f| := by
  let ν := fun i : Bool => if i then (1:ℝ)/4 else 3/4
  let η := fun i : Bool => if i then (0:ℝ) else 1
  let f := fun i : Bool => if i then (2:ℝ) else 0
  have hn : Law ν := ⟨by intro i;cases i <;> norm_num [ν],by norm_num [ν]⟩
  have he : Law η := ⟨by intro i;cases i <;> norm_num [η],by norm_num [η]⟩
  refine ⟨ν,η,f,hn,he,by intro i;cases i <;> norm_num [f],?_⟩
  norm_num [flow,payoff,ν,η,f,tv]

theorem selected_bias :
    let ν := weight (1/2)
    expectation ν bitValue = 1/2 ∧
      expectation ν (fun i => bitValue i*(bitValue i-1/2)) = 1/4 ∧
      expectation ν (fun i => bitValue i*(bitValue i-1)) = 0 := by
  norm_num [expectation,bitValue,weight]

theorem baseline_rare :
    let ν := weight (1/2)
    expectation ν (fun x => if x then (1:ℝ) else 0) = 1/2 ∧
      expectation ν (fun x => if x then (0:ℝ) else 1) = 1/2 ∧
      expectation ν (fun x => (if x then (1:ℝ) else 0) * (if x then 0 else 1)) = 0 := by
  norm_num [expectation,weight]

theorem no_action_at_tie {B I : Type*} (paid : B → Prop) (s : B → ℝ)
    (u : ℝ) (f : B → I → ℝ) (l : List B) (h : ∀ i ∈ l, s i ≤ u) :
    Learning.chooseBundle (Learning.gate paid s u f) s l = none := by
  have hh := Learning.chosen_spec (Learning.gate paid s u f) s l
  cases he : Learning.chooseBundle (Learning.gate paid s u f) s l with
  | none => rfl
  | some i =>
    rw [he,Learning.chosen] at hh
    exact (hh.2.1.2.1.not_ge (h _ hh.1)).elim

end RenewableSelfRevision.Predictor
