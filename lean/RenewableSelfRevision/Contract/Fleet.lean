import RenewableSelfRevision.Contract.Mix
import RenewableSelfRevision.Joint.Law

noncomputable section
namespace RenewableSelfRevision.Contract.Pool
open Set Filter Topology Markov Markov.Law Reserve
open scoped Classical

variable {S A ι : Type*} [Fintype A] [Fintype S] [Fintype ι] {I : ι → Type*}
  [∀ j, Fintype (I j)] (Q : Law S A) (P : ∀ j, Cells S A (I j))
  {i : S} {w : List A} {B : ℝ}

def charges (j : ι) := (P j).charges
def guarded (j : ι) := (P j).guarded
def localPaid (B : ℝ) (i : S) (w : List A) := ∀ j, (P j).physical Q B i w

omit [Fintype ι] in
theorem outer (h : localPaid Q P B i w) : Perron.paid Q (charges P) B i 0 w := by
  intro j
  rw [Pi.zero_apply,funded_iff (le_refl (0:ℝ))]
  exact ((P j).outer Q (h j)).2

omit [Fintype ι] in
theorem totals (j : ι) : net (guarded P j) = net (charges P j) := (P j).guarded_net

theorem inner :
    ∀ᶠ B in atTop, ∀ i w, (∀ j, funded B B (Q.book (guarded P j) i w)) →
      localPaid Q P B i w := by
  filter_upwards [eventually_all.mpr fun j => eventually_ge_atTop (P j).buffer]
    with B hB i w hw j
  apply (P j).inner Q (hB j)
  exact (funded_iff le_rfl _).mp (by simpa only [sub_zero] using hw j)

theorem bounded (h : ∀ j, ¬ Perron.positiveCircuit Q (net (charges P j))) :
    ∀ᶠ B in atTop, ∀ i w, Q.admissible i w → localPaid Q P B i w := by
  filter_upwards [inner Q P,Perron.bounded_channels Q (guarded P) (by
    simp only [totals];exact h)] with B hb hh i w hw
  exact hb i w fun j => by simpa only [Pi.zero_apply,sub_zero] using hh i w hw j

def actualEnd (B : ℝ) (i : S) (w : List A) (j : ι) :=
  (P j).total ((P j).carry Q B i w)

def middle (B : ℝ) (i : S) (w : List A) (a : A) (k : ι → ℕ) (j : ι) :=
  (P j).total ((P j).stage Q B i w a (k j))

abbrev Checks (S A ι : Type*) := S → List A → A → Set (ι → ℕ)

def observed (check : Checks S A ι) (D : Set (ι → ℝ)) (B : ℝ) (i : S) (w : List A) :=
  (∀ u v, w = u ++ v → inRegion D B (actualEnd Q P B i u)) ∧
  ∀ u a v, w = u ++ a::v → ∀ k ∈ check i u a,
    inRegion D B (middle Q P B i u a k)

omit [Fintype ι] [Fintype S] in
theorem to_region {D : Set (ι → ℝ)} {γ C U : ℝ} (hd : Joint.Geometry D γ)
    (hc : 0 < C) (hcb : C ≤ B) (hu : U ≤ (B-C)*γ)
    {x y : ι → ℝ} (hx : 0 ≤ x) (hy : inRegion D C y) (hm : ∀ j, x j ≤ y j + U) :
    inRegion D B x := by
  obtain ⟨g,hg,he⟩ := hy
  refine inner_projection (y:=g) (K:=U/5) (d:=0) hd.convex hd.down hd.box hc hcb
    (by linarith) hx ⟨g,hg,fun _ => by simp⟩ (fun j => ?_)
  rw [show C*g j = y j from (he j).symm]
  linarith [hm j]

omit [Fintype ι] in
theorem balance (i : S) (w : List A) (j : ι) :
    Q.balances (guarded P) 0 i w j = (P j).ideal Q i w := (P j).guarded_run Q i w

variable {D : Set (ι → ℝ)} {γ : ℝ} (check : Checks S A ι)

omit [Fintype ι] in
theorem observed_outer (hd : Joint.Geometry D γ)
    (hp : localPaid Q P B i w) (ho : observed Q P check D B i w)
    (hB : 0 < B) {U : ℝ} (hu : B ≤ U) :
    Q.endpoints (guarded P) (inRegion D U) 0 i w := by
  intro u v he
  refine to_region hd hB hu (mul_nonneg (sub_nonneg.mpr hu) hd.pos.le)
    (Q.balances_nn _ le_rfl _ _) (ho.1 u v he) ?_
  intro j
  rw [add_zero,balance]
  exact ((P j).terminal Q ((P j).physical_prefix Q (v:=v) (by rw [← he]; exact hp j))).1


omit [Fintype ι] in
theorem observed_inner (hd : Joint.Geometry D γ)
    (hp : localPaid Q P B i w) {C K : ℝ} (hc : 0 < C) (hcb : C ≤ B)
    (hK : ∀ j, (P j).buffer ≤ K) (hk : K ≤ (B-C)*γ)
    (he : Q.endpoints (guarded P) (inRegion D C) 0 i w) :
    observed Q P check D B i w := by
  have hh (u v : List A) (e : w = u ++ v) (j : ι) : (P j).physical Q B i u :=
    (P j).physical_prefix Q (v:=v) (by rw [← e]; exact hp j)
  constructor
  · intro u v e
    apply to_region hd hc hcb hk _ (he u v e)
    · intro j
      rw [balance]
      exact ((P j).terminal Q (hh u v e j)).2.trans (add_le_add_left (hK j) _)
    · intro j
      exact (P j).total_nn ((P j).outer Q (hh u v e j)).1.x_nn
  · intro u a v e k _
    apply to_region hd hc hcb hk _ (he u (a::v) e)
    · intro j
      rw [balance]
      exact ((P j).intermediate Q (hh u _ e j) a (k j)).2.trans
        (add_le_add_left (hK j) _)
    · exact fun j => ((P j).intermediate Q (hh u _ e j) a (k j)).1


variable {κ ν : Type*} [Fintype κ] [Fintype ν]
  {J : κ → Type*} {K : ν → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (K j)]
  (F : ∀ j, Cells S A (J j)) (N : ∀ j, Cells S A (K j))

def service (check : Checks S A ι) (D : Set (ι → ℝ)) (B : ℝ) (i : S) (w : List A) :=
  localPaid Q P B i w ∧ localPaid Q F B i w ∧ localPaid Q N B i w ∧
    observed Q P check D B i w

theorem readiness (hd : Joint.Geometry D γ)
    (hn : ∀ j, ¬ Perron.positiveCircuit Q (net (charges N j))) :
    ∃ e, Joint.Readiness Q (service Q P F N check D) (guarded F) (guarded P) D e := by
  obtain ⟨U,hU,hu⟩ := finite_bound (fun j => (P j).buffer)
  let e := fun B : ℝ => (U/γ)/B
  have he : Tendsto e atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hg := hd.pos
  have hn' : ∀ᶠ B in atTop, 0 ≤ e B := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hb
    unfold e
    positivity
  refine ⟨e,he,hn',?_,?_⟩
  · filter_upwards [hn',eventually_gt_atTop (0:ℝ)] with B hnn hB i w _ h
    refine ⟨0,le_rfl,observed_outer Q P check hd h.1 h.2.2.2 hB ?_⟩
    rw [add_mul,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg hnn hB.le)
  filter_upwards [inner Q F,inner Q P,bounded Q N hn,he.eventually_lt_const zero_lt_one,
    hn',eventually_gt_atTop (0:ℝ)] with B hf hp hz hlt hnn hB i w hw ha hb hc
  refine ⟨hp i w hb,hf i w ha,hz i w hw,observed_inner Q P check hd (hp i w hb)
    (mul_pos (sub_pos.mpr hlt) hB) ?_
    (fun j => (le_abs_self _).trans (hu j)) ?_ hc.1⟩
  · exact mul_le_of_le_one_left hB.le (sub_le_self _ hnn)
  · unfold e
    rw [sub_mul 1,one_mul,sub_sub_cancel,div_mul_cancel₀ _ hB.ne',div_mul_cancel₀ _ hg.ne']

end RenewableSelfRevision.Contract.Pool



