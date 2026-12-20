import RenewableSelfRevision.Entry.Compare
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Interpretation with additive marks, exact support, closed target sets,
substochastic payments and the least common multiple of the graph sizes. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Markov Graph Upper Metric
open scoped Topology Classical
variable {S E X : Type*} [Fintype E] [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Ticket

def additive (G : Graph S E) (i : S) (g : S → ℝ) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 1)
    (J : E → X) (bill : X) : Ticket S E X where
  graph := G
  start := i
  terminal := g
  prob := hg
  mark := fun x => ∑ e, x e • J e
  continuous := continuous_finset_sum _ (fun e _ => (continuous_apply e).smul continuous_const)
  bill := bill

theorem measure_additive (G : Graph S E) (i : S) (g : S → ℝ)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 1) (J : E → X) (bill : X) (w : List E) :
    (additive G i g hg J bill).measured w =
      (w.length : ℝ)⁻¹ • ((∑ e, count w e • J e) + bill) := by
  simp only [measured,additive,freq,div_eq_inv_mul,mul_smul,smul_add,smul_sum]

variable (T : Ticket S E X) (C : Set X) (ε : ℝ) (n : ℕ)

theorem formula [ProperSpace X] (hc : IsClosed C) (hC : C.Nonempty) :
    T.mass C ε n = ∑ w ∈ histories E n,
      if T.graph.valid T.start w ∧ infDist (T.measured w) C ≤ ε then
        product T.graph.p w * T.terminal (T.graph.last T.start w) else 0 := by
  rw [mass,words,contains,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  have hh : (∃ y ∈ C, dist (T.measured w) y ≤ ε) ↔ infDist (T.measured w) C ≤ ε := by
    constructor
    · rintro ⟨y,hy,hd⟩
      exact (infDist_le_dist_of_mem hy).trans hd
    · obtain ⟨y,hy,he⟩ := hc.exists_infDist_eq_dist hC (T.measured w)
      exact fun h => ⟨y,hy,he ▸ h⟩
  rcases (T.prob (T.graph.last T.start w)).1.eq_or_lt with hz|hp
  · simp [value,← hz]
  · simp only [accepts,hp,true_and,hh,value]

theorem mass_le_one (hp : ∀ i, T.graph.out T.graph.p i ≤ 1) :
    T.mass C ε n ≤ 1 := by
  have hh := T.graph.total_le_one T.graph.p (fun e => (T.graph.pos e).le) hp n T.start
  rw [mass,words,contains,sum_filter]
  refine le_trans (sum_le_sum (fun w _ => ?_)) hh
  by_cases hv : T.graph.valid T.start w
  · rw [if_pos hv]
    split
    · exact mul_le_of_le_one_right (T.graph.product_pos w).le (T.prob _).2
    · exact (T.graph.product_pos w).le
  · simp [hv]

end Ticket

namespace Campaign
variable {Ω : Type*} {S E : Ω → Type*} [∀ ω, Fintype (E ω)] [Fintype Ω]
    (P : Campaign S E X) (C : Set X)

theorem probability (hp : ∀ ω i, (P.ticket ω).graph.out (P.ticket ω).graph.p i ≤ 1)
    (h : ∀ n, ∑ ω, P.entry ω n ≤ 1) (ε : ℝ) (n : ℕ) :
    0 ≤ P.Z C ε n ∧ P.Z C ε n ≤ 1 :=
  ⟨P.nonnegative C ε n,(sum_le_sum fun ω _ => mul_le_of_le_one_right (P.positive ω n).le
    ((P.ticket ω).mass_le_one C ε n (hp ω))).trans (h n)⟩

variable [∀ ω, Fintype (S ω)]

def size (S : Ω → Type*) [∀ ω, Fintype (S ω)] := univ.sup fun ω => Fintype.card (S ω)

theorem main (hc : IsClosed C) (a : ℕ) :
    let M := modulus (size S)
    let u := fun k : ℕ => M*k+a
    Tendsto (P.low C u) (𝓝[>] 0) (𝓝 (P.best C M a)) ∧
    Tendsto (P.high C u) (𝓝[>] 0) (𝓝 (P.best C M a)) := by
  intro M u
  have hm : 0 < M := Nat.pos_of_ne_zero
    (lcm_ne_zero_iff.mpr (fun x hx => (mem_erase.mp hx).1))
  refine P.central C M a u hc (fun ω => modulus_dvd (le_sup
    (f := fun ω => Fintype.card (S ω)) (mem_univ ω))) ?_ ?_
  · exact tendsto_atTop_mono (fun k => le_trans (Nat.le_mul_of_pos_left k hm)
      (Nat.le_add_right ..)) tendsto_id
  · exact Eventually.of_forall fun k => by
      simpa using (dvd_mul_right M k).modEq_zero_nat.add_right a

end Campaign
end RenewableSelfRevision.Entry
