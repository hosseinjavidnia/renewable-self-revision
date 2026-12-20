import RenewableSelfRevision.Supply.LogTour

noncomputable section
namespace RenewableSelfRevision.Supply.Euler
open Finset Real Entry Entry.Graph Filter Topology
open scoped Classical
variable {S E A : Type*} [Fintype E] {G : Graph S E} {c : E → ℕ} {r i : S}
  {N : ℕ} {p q : ℕ → E → ℝ} {a : A → ℝ}

theorem mass_local (h : ∀ k < N, ∀ e, 0 < c e → p k e = q k e) :
    mass G r p N i c = mass G r q N i c := by
  induction N generalizing i c with
  | zero => rfl
  | succ n ih =>
    rw [mass,mass]
    refine sum_congr rfl fun e _ => ?_
    split
    next he =>
      rw [h n (by omega) e he.2,ih (fun k hk d hd => h k (by omega) d (hd.trans_le (consume_le ..)))]
    rfl

variable [Fintype A]
theorem mass_average {k : ℕ} (f : A → E → ℝ) (ha : ∑ x, a x = 1)
    (hf : ∀ e, p k e = ∑ x, a x * f x e) :
    mass G r p N i c = ∑ x, a x * mass G r (Function.update p k (f x)) N i c := by
  induction N generalizing i c with
  | zero => simp [mass,ha]
  | succ n ih =>
    simp only [mass,mul_sum]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun (x : A) (e : E) => a x * _)]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : permitted G i c e
    · simp only [if_pos h]
      by_cases hz : n=k
      · subst n
        rw [hf,sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [Function.update_self,mul_assoc]
        congr 2
        apply mass_local
        intro j hj d _
        simp [Function.update_of_ne hj.ne]
      rw [ih,mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [Function.update_of_ne hz,mul_left_comm]
    simp [h]

omit [Fintype E] in
theorem some_ge (ha : ∑ x, a x = 1) (hn : 0 ≤ a) (f : A → ℝ) :
    ∃ x, 0 < a x ∧ (∑ y, a y * f y) ≤ f x := by
  set L := ∑ y, a y * f y
  by_contra! h
  obtain ⟨x,hx,hp⟩ := (sum_pos_iff_of_nonneg (s:=univ) (fun y _ => hn y)).mp (by rw [ha]; simp)
  have he : L < ∑ y, a y * L := by
    refine sum_lt_sum (fun y _ => ?_) ⟨x,hx,mul_lt_mul_of_pos_left (h _ hp) hp⟩
    rcases (show 0 ≤ a y from hn y).eq_or_lt with hz|hh
    · simp [←hz]
    exact mul_le_mul_of_nonneg_left (h _ hh).le hh.le
  rw [←sum_mul,ha,one_mul] at he
  exact he.false

theorem extract (ha : ∑ x, a x = 1) (hn : 0 ≤ a) (f : A → E → ℝ) (k : ℕ)
    (hp : ∀ j < k, ∀ e, p j e = ∑ x, a x * f x e) :
    ∃ σ : ℕ → A, (∀ j, 0 < a (σ j)) ∧
      mass G r p N i c ≤ mass G r (fun j => if j < k then f (σ j) else p j) N i c := by
  induction k generalizing p with
  | zero =>
    obtain ⟨x,hx,_⟩ := some_ge ha hn (fun _ => 0)
    exact ⟨fun _ => x,fun _ => hx,by simp⟩
  | succ k ih =>
    rw [mass_average f ha (hp k (by omega))]
    obtain ⟨x,hx,he⟩ := some_ge ha hn (fun x => mass G r (Function.update p k (f x)) N i c)
    obtain ⟨σ,hs,hh⟩ := ih (p:=Function.update p k (f x)) (by
      intro j hj e
      rw [Function.update_of_ne hj.ne,hp j (by omega)])
    refine ⟨Function.update σ k x,?_,(he.trans hh).trans_eq ?_⟩
    · intro j
      by_cases hj : j=k
      · subst j; rw [Function.update_self]; exact hx
      simpa [Function.update_of_ne hj] using hs j
    apply mass_local
    intro j _ e _
    by_cases hj : j=k
    · subst j; simp
    simp [Function.update_of_ne hj,show j < k+1 ↔ j < k by omega]

end RenewableSelfRevision.Supply.Euler
