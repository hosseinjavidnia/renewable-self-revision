import RenewableSelfRevision.Ensemble.Wear

open Real Set Matrix Finset
open RenewableSelfRevision.Supply RenewableSelfRevision.Hardware.Bearing
noncomputable section
namespace RenewableSelfRevision.Ensemble

/-- A causal one-step comparison on arbitrary reached histories. The
continuation F is a bound for all child histories sharing that stock.
Potential flags are granted to the controller in every installation. -/
def Allowed {H : Type*} (P : ℕ → H → ℝ) (stock : H → Bool) (b u v q : ℝ) :=
  (∀ i, P 0 i ≤ 1) ∧ ∀ n i (F : Bool → ℝ), (∀ j, 0 ≤ F j) →
    (∀ k, P n k ≤ F (stock k)) → P (n+1) i ≤
      if stock i then (1-u)*b*F true + u*max (b*F true) (v*mean q F)
        else b*mean q F

theorem upper_policy {H : Type*} {P : ℕ → H → ℝ} {stock : H → Bool} {b u v q : ℝ}
    (hb : 0 ≤ b) (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : b ≤ v) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (h : Allowed P stock b u v q) (n : ℕ) (i : H) :
    P n i ≤ runs b u v q n (stock i) ∧ P n i ≤ runs b u v q n true := by
  have he (n : ℕ) (j : Bool) : 0 ≤ runs b u v q n j ∧
      runs b u v q n j ≤ runs b u v q n true := by
    have hh := reserve_span hb hu hv hq n
    cases j
    · exact ⟨hh.1,hh.2.1⟩
    exact ⟨hh.1.trans hh.2.1,le_rfl⟩
  suffices hh : P n i ≤ runs b u v q n (stock i) from ⟨hh,hh.trans (he n _).2⟩
  induction n generalizing i with
  | zero => exact h.1 i
  | succ n ih =>
    rw [←optimal hb hu hv hq,bellman,optimal hb hu hv hq]
    exact h.2 n i _ (fun j => (he n j).1) ih

/-- Without production the first command can still be selected after
a sign-independent opportunity flag. The live test is granted unit survival. -/
def FiniteUse {H : Type*} (P : ℕ → H → ℝ) (left : H → ℕ) (b : ℝ) :=
  (∀ i, P 0 i ≤ 1) ∧ ∀ n i (F : ℕ → ℝ), (∀ j, 0 ≤ F j) →
    (∀ k, P n k ≤ F (left k)) → P (n+1) i ≤
      if left i = 0 then b*F 0 else max (b*F (left i)) (F (left i-1))

theorem endowment {H : Type*} {P : ℕ → H → ℝ} {left : H → ℕ} {b : ℝ}
    (hb : b ∈ Set.Icc (0:ℝ) 1) (h : FiniteUse P left b) (n : ℕ) (i : H) :
    P n i ≤ b^(n-left i) := by
  induction n generalizing i with
  | zero => simpa using h.1 i
  | succ n ih =>
    refine (h.2 n i (fun j => b^(n-j)) (fun _ => pow_nonneg hb.1 _) ih).trans ?_
    split
    · rename_i h
      simp [h,pow_succ']
    apply max_le
    · rw [←pow_succ']
      exact pow_le_pow_of_le_one hb.1 hb.2 (by omega)
    rw [show n-(left i-1)=n+1-left i by omega]

theorem scalar {b u v q : ℝ} (hb : 0 < b) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hv : b < v) (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n i,
      c*one_factor b u v q^n ≤ runs b u v q n i ∧ runs b u v q n i ≤ C*one_factor b u v q^n := by
  have hn : Sparse.NN (Supply.one b u v q) := fun i j => (one_positive hb hu hv hq i j).le
  obtain ⟨c,C,hc,hC,h⟩ := irreducible_power hn (fun i j => .single (one_positive hb hu hv hq i j))
  exact ⟨c,C,hc,hC,fun n i => by rw [runs_eq]; exact h i n⟩

theorem law_top {b u v q : ℝ} (hb : 0 < b) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hv : b < v) (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ {H : Type} {P : ℕ → H → ℝ} {stock : H → Bool},
      Allowed P stock b u v q → ∀ n i, P n i ≤ C*one_factor b u v q^n := by
  obtain ⟨_,C,_,hC,h⟩ := scalar hb hu hv hq
  refine ⟨C,hC,fun {_} {_} {_} hp n i => ?_⟩
  exact (upper_policy hb.le (Ioo_subset_Icc_self hu) hv.le
    (Ioo_subset_Icc_self hq) hp n i).2.trans (h n true).2
end RenewableSelfRevision.Ensemble
