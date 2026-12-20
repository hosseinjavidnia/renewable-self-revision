import RenewableSelfRevision.Supply.LocalPrice

noncomputable section
namespace RenewableSelfRevision.Supply.Menu.UnitLaw
open Finset Real Entry Entry.Graph Filter Topology Euler Sparse
open scoped Classical
variable {S E A J X : Type} [Fintype X] [Fintype E] {M : Menu S E A J}
  {D : Set E} {x : E → ℝ} {a : S → A} {r : S} {c : E → ℕ} {N : ℕ} {L : M.UnitLaw X} {i j : X}
  {q : E → ℕ} {t b d : ℝ} {w : J ⊕ S ⊕ S → ℝ}

theorem internal_eq (h : j ∈ component L.graph i) : L.internal j = L.internal i := by
  unfold internal
  simp only [component_eq h]

theorem local_all [Fintype S] [Fintype A] [Fintype J] (hb : 0 < b)
    (hc : ∀ D, M.Sector (L.mode i) D → ∀ x ∈ M.flows D, exp (M.value x+t*quota q x) < b) :
    ∃ v : X → ℝ, (∀ j, 0 < v j) ∧ ∀ j, reach L.graph i j → ∀ u,
      L.row q t j u (part (component L.graph j) v) ≤ b * v j := by
  have hh (D : Set E) : ∃ w, 0 ≤ w ∧
      (M.Sector (L.mode i) D ∨ D = ∅ → ∀ s,
        (M.load q t).out (priced (M.load q t) D (charge M.data w)) s < b) := by
    by_cases h : M.Sector (L.mode i) D
    · obtain ⟨y,hy,_⟩ := h.full
      obtain ⟨w,hw,hu⟩ := strong (G:=M.load q t) hy
        (fun z hz => by rw [load_entropy]; exact hc D h z hz)
      exact ⟨w,hw,fun _ => hu⟩
    refine ⟨0,le_rfl,fun hd s => ?_⟩
    rw [hd.resolve_left h]
    simpa [out,priced] using hb
  choose p hp hu using hh
  let v (j) := L.potential (p (L.internal j)) j
  refine ⟨v,fun _ => exp_pos _,fun j hj u => ?_⟩
  have hk : M.Sector (L.mode i) (L.internal j) ∨ L.internal j = ∅ :=
    or_iff_not_imp_right.mpr fun h => sector hj (Set.nonempty_iff_ne_empty.mpr h)
  exact (local_price (v:=v) (C:=component L.graph j) (i:=j) (D:=L.internal j)
    (hp _) (fun e k he hh => ⟨j,self_mem ..,k,hh,he⟩)
    (fun k hh => by unfold v; rw [internal_eq hh]) u q t).trans
    (mul_le_mul_of_nonneg_right (hu _ hk _).le (exp_pos _).le)

def enlarge (L : M.UnitLaw X) (v : X → ℝ) (c : ℝ) (j : X) := v j * c^height L.graph j

theorem crossing {v : X → ℝ} {a : ℝ} (ha : 1 ≤ a) (hv : ∀ j, 0 < v j) (q : E → ℕ)
    (t : ℝ) (u : A) (j : X) :
    L.row q t j u (L.enlarge v a) ≤
      L.row q t j u (part (component L.graph j) v) * a^height L.graph j +
      L.row q t j u v * a^(height L.graph j - 1) := by
  rw [row,row,row,sum_mul,sum_mul,←sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  split
  · rw [sum_mul,sum_mul,←sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have hp := mul_nonneg (show 0 ≤ L.weight j e k from L.nn j e k) (exp_pos (t*q e)).le
    rw [enlarge,part,←mul_assoc]
    have h0 := mul_nonneg hp (hv k).le
    by_cases hk : k ∈ component L.graph j
    · rw [if_pos hk,height_eq hk]
      exact le_add_of_nonneg_right (mul_nonneg h0 (pow_nonneg (one_pos.le.trans ha) _))
    rw [if_neg hk,mul_zero,zero_mul,zero_add]
    rcases (show 0 ≤ L.weight j e k from L.nn j e k).eq_or_lt with hz|hh
    · simp [←hz]
    have hu := height_lt (show reach L.graph j k from .single (graph_iff.mpr ⟨_,hh⟩)) hk
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega)) h0
  simp

theorem common_price [Fintype S] [Fintype A] [Fintype J] (hb : 0 < b)
    (hc : ∀ D, M.Sector (L.mode i) D → ∀ x ∈ M.flows D, exp (M.value x+t*quota q x) < b)
    (hd : b < d) :
    ∃ v : X → ℝ, (∀ j, 0 < v j) ∧ ∀ j, reach L.graph i j → ∀ u,
      L.row q t j u v ≤ d * v j := by
  obtain ⟨v,hv,hv'⟩ := local_all hb hc
  obtain ⟨a,ha,ha'⟩ := finite_ratio (fun z : X × A => L.row q t z.1 z.2 v)
    (fun z => mul_pos (sub_pos.mpr hd) (hv z.1))
  let p := max 1 a
  have hp : 1 ≤ p := le_max_left ..
  have hh : 0 < p := one_pos.trans_le hp
  refine ⟨L.enlarge v p,fun j => mul_pos (hv j) (pow_pos hh _),fun j hj u => ?_⟩
  refine le_trans (crossing hp hv q t u j) ?_
  have hk : L.row q t j u v ≤ p * ((d-b)*v j) :=
    (ha' (j,u)).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (mul_pos (sub_pos.mpr hd) (hv _)).le)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (hv' _ hj u) (pow_pos hh _).le)
    (mul_le_mul_of_nonneg_right hk (pow_pos hh _).le)) ?_
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (height_pos L.graph j).ne'
  rw [enlarge,hk,Nat.succ_sub_one,pow_succ]
  exact le_of_eq (by ring)

end RenewableSelfRevision.Supply.Menu.UnitLaw
