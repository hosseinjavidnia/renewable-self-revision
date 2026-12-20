import RenewableSelfRevision.Supply.Rare

noncomputable section
namespace RenewableSelfRevision.Supply.Menu
open Finset Real Entry Entry.Graph Filter Topology Euler UnitLaw Sparse
open scoped Classical
variable {S E A J I X : Type} [Fintype X] [Fintype E] {M : Menu S E A J}
  {o : S} {c : E → ℕ} {N : ℕ} {L : M.UnitLaw X} {i j : X}
  {q : E → ℕ} {t b d ε : ℝ} {P : M.Plant o I} {n : ℕ} {σ : ℕ → X → A}

theorem finite_end (he : M.admitted (L.mode i) = ∅) (hj : reach L.graph i j)
    (hn : height L.graph j ≤ n) (f : ℕ → ℝ) : L.run q σ n j f = 0 := by
  induction n generalizing f j with
  | zero => exact False.elim ((height_pos L.graph j).not_ge hn)
  | succ n ih =>
    rw [run]
    refine sum_eq_zero fun e _ => ?_
    split
    · refine sum_eq_zero fun k _ => ?_
      rcases (show 0 ≤ L.weight j e k from L.nn j e k).eq_or_lt with hz|hh
      · simp [←hz]
      have h : reach L.graph j k := .single (graph_iff.mpr ⟨_,hh⟩)
      have hk : k ∉ component L.graph j := by
        intro hk
        have hD := sector hj (show (L.internal j).Nonempty from ⟨e,j,self_mem ..,k,hk,hh⟩)
        obtain ⟨y,hy,_⟩ := hD.full
        exact Set.notMem_empty y (he ▸ (show y ∈ M.admitted (L.mode i)
          from ⟨_,hD,hy⟩))
      have ht := height_lt h hk
      rw [ih (hj.trans h) (by omega),mul_zero]
    rfl

theorem positive_run {m : ℕ} {τ : ℕ → X → A} (h : n ≤ m)
    (hmodes : ∀ k < n, σ k = τ (m-n+k)) (hh : 0 < L.run q τ m i 1) :
    0 < L.run q σ n i 1 := by
  induction n generalizing m i with
  | zero => simp [run]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have he' : σ n = τ m := (hmodes n (by omega)).trans (by rw [show m+1-(n+1)+n = m by omega])
      rw [run] at hh
      obtain ⟨e,_,he⟩ := (sum_pos_iff_of_nonneg (fun e _ => by
        split
        · exact sum_nonneg fun j _ => mul_nonneg (L.nn i e j) (L.run_nn (fun _ => one_pos.le))
        exact le_rfl)).mp hh
      split at he
      next hs =>
        obtain ⟨j,_,hj⟩ := (sum_pos_iff_of_nonneg (fun j _ =>
          mul_nonneg (L.nn i e j) (L.run_nn (fun _ => one_pos.le)))).mp he
        have hw := pos_of_mul_pos_right hj (L.nn i e j)
        have hw' := pos_of_mul_pos_left hj (L.run_nn (fun _ => one_pos.le))
        rw [run]
        apply (sum_pos_iff_of_nonneg (fun e _ => by
          split
          · exact sum_nonneg fun j _ => mul_nonneg (L.nn i e j) (L.run_nn (fun _ => one_pos.le))
          exact le_rfl)).mpr
        refine ⟨e,mem_univ _,?_⟩
        rw [he',if_pos hs]
        apply (sum_pos_iff_of_nonneg (fun j _ =>
          mul_nonneg (L.nn i e j) (L.run_nn (fun _ => one_pos.le)))).mpr
        exact ⟨j,mem_univ _,mul_pos hw' (ih (m:=m) (by omega)
          (fun k hk => by simpa using hmodes k (by omega)) hw)⟩
      exact False.elim (lt_irrefl _ he)

theorem all_lengths {τ : ℕ → S → A} {d : ℕ} (hN : 0 < N)
    (h : 0 < Perron.Block.factor (L.chance 0 1 i (L.calendar N d τ))) (n : ℕ) :
    0 < L.chance 0 1 i (L.calendar N d τ) n := by
  by_contra! hz
  have hh (m : ℕ) (hm : n ≤ m) : L.chance 0 1 i (L.calendar N d τ) m = 0 := by
    refine le_antisymm (le_of_not_gt fun hu => hz.not_gt ?_) chance_nn
    rw [unmarked L one_pos.le _ 0] at hu ⊢
    exact positive_run hm (fun k _ => calendar_fixed hN _ _ _ _ _
      (by rw [show n+(m-n+k)=m+k by omega])) hu
  have he : Tendsto (fun m => L.chance 0 1 i (L.calendar N d τ) m ^ (1/(m:ℝ)))
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n,eventually_gt_atTop 0] with m hm hm'
    rw [hh m hm,zero_rpow (by positivity)]
  exact h.ne' he.limsup_eq

variable [Fintype S] [Fintype A] [Fintype J]

theorem live_iff (hs : P.supports) :
    0 < M.zeroCost o 0 ↔ ∃ l, ∀ n : ℕ, 0 < (P.law l).chance 0 1 (P.start l) (P.strategy l) n := by
  rw [zeroCost_positive,quiet_all]
  constructor
  · rintro ⟨x,D,hD,hx⟩
    obtain ⟨r,w,z,N,c,τ,hw,hn,_,hf,hc,ht,hb⟩ := ring hD hx (sub_lt_self _ one_pos)
      isOpen_univ (Set.mem_univ _)
    obtain ⟨l,K,B,he,h,hB,hi⟩ := hs N hc.1 w.length τ hn
    refine ⟨l,?_⟩
    rw [he]
    rw [←P.mode l] at hw
    exact all_lengths hc.1 ((exp_pos _).trans_le (implement h hB hi hw hn hf hc ht hb
      (q:=0) (by simp [quota_zero])))
  rintro ⟨l,hl⟩
  by_contra he
  have hu := Set.not_nonempty_iff_eq_empty.mp he
  rw [←P.mode l] at hu
  exact (hl _).ne' (finite_end hu .refl (height_le _ _) _)

end RenewableSelfRevision.Supply.Menu
