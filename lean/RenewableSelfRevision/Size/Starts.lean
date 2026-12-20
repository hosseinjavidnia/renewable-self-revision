import RenewableSelfRevision.Size.Roster
import RenewableSelfRevision.Entry.Routed

noncomputable section
namespace RenewableSelfRevision.Size
open Filter Topology Set Real Finset Entry
open scoped Classical
variable {X Y : Experiment} {a : ℝ → ℕ → ℝ} {D : ℝ → ℝ} {d B ε : ℝ}

variable {ι : Type*} [Fintype ι] {g c : ℝ} {w : ℝ → ℕ → ι → ℝ} {U : ι → Experiment}

def starts (w : ℝ → ℕ → ι → ℝ) (U : ι → Experiment) : Experiment :=
  fun B e n => ∑ i, w B n i * U i B e n

theorem starting_laws (h : ∀ i, Estimates (U i) g (-c))
    (hn : ∀ i B e n, 0 ≤ U i B e n) (hw : ∀ B n i, 0 ≤ w B n i)
    (ht : ∀ B n, ∑ i, w B n i = 1) :
    Scored (starts w U) g c := by
  have he : Estimates (starts w U) g (-c) := by
    constructor
    · filter_upwards [eventually_all.mpr fun i => (h i).mono] with B hb e t he ht n
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i e t he ht n) (hw _ _ _)
    · intro r hr
      filter_upwards [eventually_all.mpr fun i => (h i).upper r hr] with B hb
      filter_upwards [eventually_all.mpr hb] with e he
      filter_upwards [eventually_all.mpr he] with n hh
      refine (sum_le_sum (s:=univ) (fun i _ =>
        mul_le_mul_of_nonneg_left (hh i) (hw B n i))).trans_eq ?_
      rw [←sum_mul,ht,one_mul]
    · intro r hr
      filter_upwards [eventually_all.mpr fun i => (h i).lower r hr] with B hb
      filter_upwards [eventually_all.mpr hb] with e he
      filter_upwards [eventually_all.mpr he] with n hh
      refine le_trans ?_ (sum_le_sum (s:=univ) (fun i _ =>
        mul_le_mul_of_nonneg_left (hh i) (hw B n i)))
      rw [←sum_mul,ht,one_mul]
  have hp : ∀ B e n, 0 ≤ starts w U B e n :=
    fun B e n => sum_nonneg fun i _ => mul_nonneg (hw _ _ _) (hn _ _ _ _)
  simpa only [neg_neg] using score_estimates he hp

variable {S A : Type*} [Fintype A]
    {p : S → List A → ℝ} {F : ℝ → ℝ → S → List A → Prop}

theorem specified (h : Upper.Bounds p F g (-c)) (j : ℝ → S) :
    Estimates (fun B e n => Upper.mass p (j B) (F B e (j B)) n) g (-c) := by
  constructor
  · exact Eventually.of_forall fun B e t he ht n =>
      (by
        unfold Upper.mass
        apply sum_le_sum
        intro z _
        by_cases hz : F B e (j B) z
        · rw [if_pos hz,if_pos (h.mono B e t he ht _ _ hz)]
        · rw [if_neg hz];split
          · exact h.nn _ _
          · exact le_rfl)
  · intro r hr
    filter_upwards [h.upper _ hr] with B hb
    exact hb.mono fun _ he => he.mono fun _ hn => hn (j B)
  · intro r hr
    filter_upwards [h.lower _ hr] with B hb
    exact hb.mono fun _ he => he.mono fun _ hn => hn (j B)

theorem score_trial (T : Trial S A) (hn : ∀ i z, 0 ≤ p i z)
    (ht : Estimates (T.result p) g (-c)) :
    Scored (T.result p) g c := by
  have hp : ∀ B e n, 0 ≤ T.result p B e n := by
    intro B e n
    refine mul_nonneg (T.nonneg _ _) (sum_nonneg fun z _ => ?_)
    split
    · exact mul_nonneg (hn _ _) (T.prob _ _ _).1
    · exact le_rfl
  simpa only [neg_neg] using score_estimates ht hp

open Routed Transport Joint

variable {V m : Type*} [Fintype S] [Nonempty S] [Fintype V] [Fintype m]
    (M : Perron.Block S A) (J : S → A → Vec m) (t : Vec m →L[ℝ] ℝ)
    (R : Routes (Routed.law M J t) V) (o : S)
    (check : Observations R o) (test : ℝ → Set (State R o))
    (check' : Observations R o) (test' : ℝ → Set (State R o))
    (G : Set (State R o)) {γ : ℝ} {e e' : ℝ → ℝ}
    (I : Installation (R.Lift o) A) (bill : ℝ → Vec m)

theorem score_routed (hcut : R.Cut) (hmean : ∀ l, load R o l ≤ 0)
    (hg : Geometry G γ) (ht : Approximation R o test G e) (ht' : Approximation R o test' G e')
    (hend : I.success (Routed.service R o check test) (Entry.score M J t R o)
      (physical M (R.mode o)) (Routed.service R o check' test')) :
    Scored ((I.trial (Routed.service R o check test) (combined M J t R o I bill)).result
      (physical M (R.mode o))) (basePrice M J t (current M J t o)) (coefficient M J t R o G) :=
  score_trial _ (fun _ _ => M.weight_nn _ _) (routed_entry M J t R o check test
    check' test' G I bill hcut hmean hg ht ht' hend)


theorem joint_exact_fixed {a : ι → ℝ → ℕ → ℝ} {D : ι → ℝ} (B : ℝ)
    (h : ∀ i B e n, 0 ≤ U i B e n) (ha : ∀ i B n, 0 ≤ a i B n)
    (hm : ∀ i e t, 0 < e → e ≤ t → ∀ n, U i B e n ≤ U i B t n)
    (hp : ∀ i, ∀ᶠ n in atTop, 0 < a i B n)
    (ht : ∀ i, Tendsto (fun n => -log (a i B n)/(n:ℝ)) atTop (𝓝 (D i))) :
    gammaHi (joint a U) B = ⨆ i, gammaHi (U i) B - (D i : EReal) := by
  have hh (i : ι) : MonotoneOn (higher (charged (a i) (U i)) B) (Ioi 0) := by
    intro e he t _ h'
    exact limsup_le_limsup (Eventually.of_forall fun n => Upper.rateOf_mono n
      (mul_le_mul_of_nonneg_left (hm i e t he h' n) (ha _ _ _)))
  refine (union_rate (U:=fun i => charged (a i) (U i)) (fun _ _ _ _ =>
    mul_nonneg (ha _ _ _) (h _ _ _ _)) (fun i =>
      (hh i).tendsto_nhdsGT (OrderBot.bddBelow _))).trans ?_
  exact iSup_congr fun i => gamma_charged (hp i) (ht i)


end RenewableSelfRevision.Size
