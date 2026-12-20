import RenewableSelfRevision.Entry.Schedule

/-! Any normalized collection of attachable chunks supplies all large
lengths in the residue of the original walk. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Markov Graph
open scoped Topology Classical
variable {S E ι : Type*} [Fintype ι] {G : Graph S E} {i j : S}
    (A : G.Family i j) {M : ℕ} (r : ι → ℝ) (N : ι → ℕ)
    (u : ι → E → ℝ) (c : ι → ℝ)

def accumulated (M k : ℕ) (r : ι → ℝ) (u : ι → E → ℝ) (n : ℕ) :=
  ∑ b, (runs M k r n b : ℝ) • u b

def earning (n : ℕ) (p : ℝ) :=
  log A.mass + (∑ b, (runs M A.n r n b : ℝ) * c b) +
    ((n-A.n-used M A.n r N n:ℕ):ℝ)*p

theorem earning_limit (hm : 0 < M) (hr : ∀ b, 0 ≤ r b)
    (h : ∑ b, r b * N b = 1) (p : ℝ) :
    Tendsto (fun n : ℕ => earning (M := M) A r N c n p / n) atTop (𝓝 (∑ b, r b*c b)) := by
  have hh := ((tendsto_natCast_atTop_atTop.const_div_atTop (log A.mass)).add
    (allocation M A.n r hm hr c)).add ((leftover_limit M A.n r N hm hr h).mul_const p)
  simp only [zero_add,zero_mul,add_zero] at hh
  exact hh.congr fun n => by simp only [earning,add_div,div_mul_eq_mul_div]

theorem accumulated_limit (hm : 0 < M) (hr : ∀ b, 0 ≤ r b)
    (k : ℕ) (e : E) :
    Tendsto (fun n : ℕ => accumulated M k r u n e / n) atTop (𝓝 (∑ b, r b*u b e)) := by
  simp only [accumulated,sum_apply,Pi.smul_apply,smul_eq_mul]
  exact allocation M k r hm hr (fun b => u b e)

theorem realize_plan (hm : 0 < M) (hr : ∀ b, 0 ≤ r b)
    (h : ∑ b, r b * N b = 1) (hc : ∀ b, A.Adds (N b) (u b) (c b))
    {d : ℕ} (hd : 0 < d) (hd' : d ∣ M) {a : ℝ} (hf : A.Adds d 0 a)
    {n : ℕ} (hn : A.n ≤ n) (ha : Nat.ModEq M A.n n) :
    ∃ B : G.Family i j, B.n = n ∧ B.includes (accumulated M A.n r u n) ∧
      earning (M := M) A r N c n (a/d) ≤ log B.mass := by
  let L := used M A.n r N n
  let f := runs M A.n r n
  have hl : A.Adds L (accumulated M A.n r u n) (∑ b, (f b:ℝ) * c b) :=
    Family.Adds.sum univ (fun b => f b*N b) _ _ (fun b _ => (hc b).repeat (f b))
  have hk : d ∣ n-A.n-L := hd'.trans (leftover_dvd M A.n r N hn ha)
  obtain ⟨k,hk⟩ := hk
  have hh := (hl.add (hf.repeat k)).realize
  rw [smul_zero,add_zero] at hh
  obtain ⟨B,hb,hb',hs⟩ := hh
  refine ⟨B,?_,hb',?_⟩
  · have hl' : L ≤ n-A.n := fits M A.n r N hm hr h n
    rw [hb,mul_comm k d,←hk]
    omega
  · change log A.mass + (∑ b, (f b:ℝ) * c b) + ((n-A.n-L:ℕ):ℝ)*(a/d) ≤ _
    rw [hk,Nat.cast_mul,mul_comm (d:ℝ),mul_assoc (k:ℝ),mul_div_cancel₀ _ (by positivity :
      (d:ℝ) ≠ 0),add_assoc]
    exact hs

end RenewableSelfRevision.Entry
