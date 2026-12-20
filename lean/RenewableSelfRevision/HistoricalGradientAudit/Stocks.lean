import RenewableSelfRevision.HistoricalFamilyAudit.Vector
import RenewableSelfRevision.HistoricalFormation.Decision

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open HistoricalDynamics HistoricalFamilyAudit HistoricalFamilyAudit.Balance
open HistoricalFormation

def fixture : Balance Bool Bool :=
  ⟨12,fun _ => 6,fun _ => 5,fun _ => 4,fun _ => 1,1,4,4,by decide,by norm_num,by norm_num,
    by norm_num,by norm_num,⟨true,by norm_num⟩⟩

def resources (b : ℝ) : Supply Bool Bool := ⟨2,fun _ => 1,fun _ => b⟩

theorem renewable (z : ℕ → Bool) :
    fixture.viable (resources 1) z ∧
    (2:ℝ)+2+2+1=7 ∧ fixture.startup ∧ ¬fixture.renewable (resources 0) := by
  refine ⟨fixture.sufficient (resources 1) (by norm_num [startup,fixture])
    (by norm_num [Balance.renewable,fixture,resources]) z,?_⟩
  norm_num [fixture,startup,Balance.renewable,resources]

def common (b : ℝ) (z : ℕ → Bool) (n : ℕ) : ℝ × (Bool → ℝ) × (Bool → ℝ) :=
  (stock fixture.E ((resources b).g-fixture.μ) fixture.H (gate z fixture.ρ) n,
    fun i => stock (fixture.Q i) ((resources b).a i) fixture.H (fun _ => fixture.d i) n,
    fun j => stock (fixture.U j) ((resources b).b j) fixture.H (gate z (fixture.r j)) n)

theorem sameBoundary (z : Bool) (n : ℕ) :
    common 1 (fun _ => z) n = common 0 (fun _ => z) n := by
  have he (t : ℝ) : gate (fun _ => z) t = fun _ => 0 := by ext; simp [gate]
  have hb (b : ℝ) (hp : 0 ≤ b) : stock 5 b 4 (fun _ => 0) n = 5 :=
    epochFull hp (toll:=0) (by positivity) (by simp) n
  simp [common,resources,fixture,he,hb _ zero_le_one,hb _ le_rfl]

theorem depleted (n : ℕ) : stock 5 0 4 (fun _ => 1) n = 5-n := by
  induction n with
  | zero => simp [stock]
  | succ n ih =>
    have hp : (0:ℝ) ≤ n := by positivity
    rw [stock,ih,fillExact (by linarith) le_rfl,Nat.cast_succ,min_eq_right (by linarith)]
    push_cast
    ring

def completes (b : ℝ) (z : ℕ → Bool) (n : ℕ) :=
  ∀ i < n, ∀ k < fixture.H,
    fixture.μ < during fixture.E ((resources b).g-fixture.μ) fixture.H (gate z fixture.ρ) i k ∧
    (∀ j, 0 < during (fixture.Q j) ((resources b).a j) fixture.H (fun _ => fixture.d j) i k) ∧
    ∀ j, 0 ≤ during (fixture.U j) ((resources b).b j) fixture.H (gate z (fixture.r j)) i k

theorem five {z : ℕ → Bool} (hz : ∀ i, z (i+1) ≠ z i) (n : ℕ) :
    completes 0 z n ↔ n ≤ 5 := by
  have he : gate z 1 = fun _ => 1 := by ext i; simp [gate,hz i]
  constructor
  · intro h
    by_contra hb
    have hu := (h 5 (by omega) 0 (by decide)).2.2 true
    norm_num [during,fixture,resources,he,depleted,fill] at hu
  intro h i hi k hk
  have hv := (renewable z).1 i k hk
  refine ⟨hv.1,hv.2.1,fun j => ?_⟩
  change 0 ≤ fill 5 0 (stock 5 0 4 (gate z 1) i - gate z 1 i) k
  rw [he,depleted]
  have hh : (i:ℝ) ≤ 4 := by exact_mod_cast (show i ≤ 4 by omega)
  apply le_trans _ (fillGuard (by linarith [show (0:ℝ) ≤ i by positivity]) le_rfl k)
  linarith

open scoped Classical in
def succeeds (b : ℝ) (z : ℕ → Bool) (n : ℕ) : ℝ := if completes b z n then 1 else 0

theorem omission {Y : Type*} (q : Y → ℝ) (view : ℝ × (Bool → ℝ) × (Bool → ℝ) → Y)
    (mode : Bool) (n : ℕ) :
    ∃ z, z 0 = mode ∧ (∀ i, z (i+1) ≠ z i) ∧
      1/2 ≤ max |q (view (common 1 (fun _ => mode) n))-succeeds 1 z 6|
        |q (view (common 0 (fun _ => mode) n))-succeeds 0 z 6| := by
  obtain ⟨z,hz,ha⟩ := alternate (show mode ≠ !mode by cases mode <;> decide)
  have hc : completes 1 z 6 := fun i _ k hk => (renewable z).1 i k hk
  have hn := mt (five ha 6).mp (by decide)
  refine ⟨z,hz,ha,?_⟩
  rw [sameBoundary,succeeds,succeeds,if_pos hc,if_neg hn]
  simpa only [sub_zero,abs_one] using omitted 1 0 (q (view (common 0 (fun _ => mode) n)))

theorem gross {r b m : ℝ} {u debit restore : ℕ → ℝ} {N : ℕ}
    (hu : ∀ i<N, u (i+1) ≤ u i-debit i+restore i)
    (hd : ∀ i<N, r ≤ debit i) (hb : ∀ i<N, restore i ≤ b)
    (hm : m ≤ u N) (hr : b < r) :
    u N ≤ u 0 - N*(r-b) ∧ N ≤ ⌊(u 0-m)/(r-b)⌋₊ := by
  have he (i : ℕ) (hi : i<N) : u (i+1) ≤ u i-r+b := by
    linarith [hu i hi,hd i hi,hb i hi]
  exact ⟨HistoricalFormation.debit he,horizon he hm hr⟩

theorem startupBound {r b m : ℝ} {u : ℕ → ℝ} {N : ℕ}
    (hu : ∀ i<N+1, u (i+1) ≤ u i-r+b)
    (hp : ∀ i<N+1, m ≤ u i-r) (hr : b < r) :
    N+1 ≤ ⌊(u 0-(m+r))/(r-b)⌋₊+1 :=
  Nat.succ_le_succ (horizon (N:=N) (fun i hi => hu i (by omega))
    (le_sub_iff_add_le.mp (hp N (by omega))) hr)

theorem tiedInsufficient :
    ∃ u : ℕ → ℝ, 1 ≤ u 0 ∧ u 1 ≤ u 0-1+1 ∧ u 1 < 1 :=
  ⟨fun n => if n=0 then 1 else 0,by norm_num⟩

end RenewableSelfRevision.HistoricalGradientAudit
