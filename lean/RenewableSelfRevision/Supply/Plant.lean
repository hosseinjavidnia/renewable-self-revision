import RenewableSelfRevision.Supply.Calendar

noncomputable section
namespace RenewableSelfRevision.Supply.Menu
open Finset Real Entry Entry.Graph Filter Topology Euler UnitLaw
open scoped Classical
variable {S E A J X : Type} [Fintype X] [Fintype E] {M : Menu S E A J}
  {D : Set E} {x : E → ℝ} {a : S → A} {r : S} {c : E → ℕ} {N : ℕ} {L : M.UnitLaw X} {i j : X}
  {q : E → ℕ} {σ : ℕ → X → A} {τ : ℕ → S → A} {f : ℕ → ℝ} {K B ε b : ℝ} {n : ℕ}

theorem use_eventually (hq : (n:ℝ) < ε*N) (d t : ℕ) :
    ∀ᶠ k : ℕ in atTop, few ε (k*N+d) (t+k*n) = 1 := by
  have hh := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (sub_pos.mpr hq)
  filter_upwards [hh.eventually (eventually_ge_atTop (t:ℝ))] with k hk
  have he : 0 < ε := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) hq) (by positivity)
  rw [few,if_pos]
  push_cast
  linarith only [hk,mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) d)]

theorem implement (h : L.Replay K B) (hB : 2*K*N ≤ B) (hi : L.enough i (2*K*N))
    {w : List E} (hw : M.toGraph.walk (L.mode i) r w) (hn : w.length ≤ N)
    (hx : x ∈ M.flows D) (hc : integralCounts x N c) (hs : M.prefixFits τ N w)
    (hb : exp (N*b) ≤ M.cycleMass r τ N c) (hq : quota q x < ε) :
    exp b ≤ Perron.Block.factor (L.chance q ε i (L.calendar N w.length τ)) := by
  apply lower_rate (product_pos M.toGraph w) (exp_pos _) hc.1 w.length
  have hu : K*N + K*w.length ≤ 2*K*N := by
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hn) h.nn]
  have he : (total q c:ℝ) < ε*N := by
    rw [quota_counts hc,mul_comm ε]
    exact mul_lt_mul_of_pos_left hq (Nat.cast_pos.mpr hc.1)
  filter_upwards [use_eventually he w.length (uses q w)] with k hk
  rw [chance,calendar_repeat hc.1,Nat.mul_comm k N,pow_mul,←exp_nat_mul,Nat.mul_comm N k]
  have ht : 0 ≤ few ε (k*N+w.length) := by
    intro m
    change 0 ≤ few _ _ _
    unfold few
    split <;> simp
  apply fund_prefix h ht hw hs (fun t => hu.trans (hi t)) (hu.trans hB)
  intro j hj hh
  have hr := repeat_mass (q:=q) (τ:=τ) h hB (fun m => ht (uses q w+m)) hx hc hh hj k
  rw [hk,mul_one] at hr
  exact (pow_le_pow_left₀ (by positivity) hb _).trans hr

/- A funded family supplies a fixed start, hardware, controller and finite
local law per index. Only the lower theorem uses the realization premise. -/
structure Plant (M : Menu S E A J) (o : S) (I : Type) where
  state : I → Type
  [finite : ∀ l, Fintype (state l)]
  law : ∀ l, M.UnitLaw (state l)
  start : ∀ l, state l
  mode : ∀ l, (law l).mode (start l) = o
  strategy : ∀ l, ℕ → ℕ → state l → A

namespace Plant
variable {I : Type} {o : S} (P : M.Plant o I)
attribute [instance] Plant.finite

def rate (q : E → ℕ) (ε : ℝ) (l : I) :=
  Perron.Block.factor ((P.law l).chance q ε (P.start l) (P.strategy l))

def supports :=
  ∀ (N : ℕ), 0 < N → ∀ (d : ℕ) (τ : ℕ → S → A), d ≤ N →
    ∃ (l : I) (K B : ℝ), P.strategy l = (P.law l).calendar N d τ ∧
      (P.law l).Replay K B ∧ 2*K*N ≤ B ∧ (P.law l).enough (P.start l) (2*K*N)

variable [Fintype S] [Fintype A] [Fintype J]

theorem realize (hs : P.supports) (hd : M.Sector o D) (hx : x ∈ M.flows D)
    (hb : b < M.value x) (hq : quota q x < ε) :
    ∃ l, exp b ≤ P.rate q ε l := by
  have hh : Continuous (quota q) := by unfold quota; fun_prop
  obtain ⟨r,w,z,N,c,τ,hw,hn,hq',hf,hc,ht,hb'⟩ :=
    ring hd hx hb (isOpen_lt hh continuous_const) hq
  obtain ⟨l,K,B,he,h,hB,hi⟩ := hs N hc.1 w.length τ hn
  refine ⟨l,?_⟩
  rw [rate,he]
  rw [←P.mode l] at hw
  exact implement h hB hi hw hn hf hc ht hb' hq'

end Plant
end RenewableSelfRevision.Supply.Menu
