import RenewableSelfRevision.Commissioning.Campaign
noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Real MeasureTheory Finset RenewableSelfRevision.Learning RenewableSelfRevision.Commit
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Formation RenewableSelfRevision.Recovery.Tape.Design
open scoped ENNReal Classical

variable {H M : ℕ} {η ε τ : ℝ} {c : Catalyst.Schedule H M η ε τ}
    (l : Layout c) {i : Plant} (d : Desk i c.tests c.e c.level τ)
    (f : Initial.Fixture c.study)

def shifts (P j K : ℕ) :=
  c.reserve (fun v => units c.tests v * block P j K) (fun _ => block P j K)

def Crew (k K P j : ℕ) (hazard speed : ℝ)
    (dev : ∀ i, Desk i c.tests c.e c.level τ) :=
  let D := padding c.tests P j K
  0 < k ∧ 17 ≤ K ∧
  cost (mark l.count c.repeats c.tests P k) 1 (2*j) K < K.sqrt ∧
  cost (mark l.count c.repeats c.tests P k) 1 (2*j) K + K.sqrt < K ∧
  25*K < (Sizing.tank K).W ∧ Exchange.capacity K ≤ (Sizing.tank K).W ∧
  radius c.level k < f.threshold ∧ 0 < hazard ∧ 0 < speed ∧
  0 < D ∧ (1+74*l.count.n+5*k+c.repeats)*D + D < K.sqrt ∧ D ≤ K ∧
  D*(shifts (c:=c) P j K).width < c.study.T/2 ∧
  (∀ i, c.Runs (shifts (c:=c) P j K) hazard speed i (dev i) ∧
    1-5*c.level ≤ (f.bank i k).prob.real (f.credit i k))

def Admits (K D k : ℕ) (β : ℝ) (Z : Shock d) (L : Tail d Z) (A : Bank)
    (old s : Bool) (a g : ℝ) (w B t : ℝ) (u J E N : ℕ) (γ : ℝ) :=
  Started l d f K D k β Z L A old s a g ∧
  d.Joined w B t u J E N γ s c.repeats
    (loss d f A l.count s c.repeats k (exposure l k) β)

theorem deployment (fee : Initial.Fixture c.study → ℕ → ℕ) (j begin : ℕ)
    {Y : Type*} [Finite Y] (ρ L t : ℕ → ℕ → Y → ℝ)
    (hρ : ∀ k K y, 0 < ρ k K y) (ht : ∀ k K y, 0 < t k K y)
    (trench : ℕ) (J E N : ℕ → ℕ → ℕ) {w γ : ℝ}
    (hw : 1 < w) (hγ : γ ∈ Ioc (0:ℝ) 1) :
    ∃ (f : Initial.Fixture c.study) (k K : ℕ) (hazard speed : ℝ)
      (dev : ∀ i, Desk i c.tests c.e c.level τ),
    let P := fee f k
    begin < K ∧ Crew l f k K P j hazard speed dev ∧
    Pace.chain speed (shifts (c:=c) P j K).width
        ((1+74*l.count.n+5*k+c.repeats)*padding c.tests P j K) ∈ Ioc (exp (-0.0005)) 1 ∧
    (∀ y, 2*((1-exp (-(hazard*L k K y)))/(exp (-(hazard*L k K y))*ρ k K y)) < t k K y) ∧
    0 < Desk.fixing trench (J k K) ∧
    ∃ B T β, 0 < B ∧ 0 < T ∧ 0 < β ∧ β*exposure l k = 0.0005 ∧
    ∀ i (Z : Shock (dev i)) (U : Tail (dev i) Z) old s, (i = .exchange → old = s) →
    ∀ a g, a ∈ Icc (0:ℝ) 0.001 → g ∈ Icc (0:ℝ) 1 →
    let D := padding c.tests P j K
    let V := fun A => Admits l (dev i) f K D k β Z U A old s a g w B T
      trench (J k K) (E k K) (N k K) γ
    (∃ A, V A ∧ ∀ z, (A z).pulse.value = normal (dev i) Z z) ∧
    ∀ A, close A l.r (book l U s K D a g) → V A := by
  obtain ⟨f⟩ := Initial.neutral c.study
  obtain ⟨k,_,hk,_,hb,_⟩ := c.private_cost (lt_min f.ht l.tol.1)
    (by norm_num) (fun _ => 1) 1 1 begin
  let P := fee f k
  obtain ⟨K,hK,hm,hu,hc,hs⟩ := space (mark l.count c.repeats c.tests P k) 1 (2*j) begin
  have hx := (Sizing.spanning K (d:=0) (p:=1)
    (by constructor <;>norm_num) (by constructor <;>norm_num)).2.1
  let S := shifts (c:=c) P j K
  let count := (1+74*l.count.n+5*k+c.repeats)*padding c.tests P j K
  have he : 0 < c.e/64/S.duration :=
    div_pos (div_pos c.study.he.1 (by norm_num)) S.hd
  obtain ⟨hazard,⟨hl,hh'⟩,hf⟩ := Prefix.switch_last (ρ k K) (L k K) (t k K)
    (hρ k K) (ht k K) (lt_min l.tol.1 he)
  have hg := finish c.study S c.fee c.charges hl
    ((lt_div_iff₀ S.hd).mp (lt_min_iff.mp hh').2)
  have hz : exp (-0.0005) < 1 := exp_lt_one_iff.mpr (by norm_num)
  obtain ⟨speed,⟨hr,dev,hd⟩,hfast⟩ :=
    (hg.and (Pace.eventual S.hw (sub_pos.mpr hz) count)).exists
  rw [sub_sub_cancel] at hfast
  obtain ⟨hp,B,T,hB,hT,hfix⟩ := Desk.adhesion trench (J k K) (E k K) (N k K) hw
  obtain ⟨h₁,h₂,h₃,_⟩ := payment l.count hm
  have hh := (lt_min_iff.mp (lt_min_iff.mp hb).2).1
  let β := 0.0005/exposure l k
  have hβ : 0 < β := div_pos (by norm_num) (duration l k)
  have he : β*exposure l k = 0.0005 := div_mul_cancel₀ _ (duration l k).ne'
  refine ⟨f,k,K,hazard,speed,dev,hK,
    ⟨hk,hs,hm,hu,hc,hx,hh,hl,hr,h₁,h₂,h₃,(fit c P j K).2.1,
      fun i => ⟨hd i,f.guaranteed i hk (dev i).legal hh⟩⟩,
    hfast,hf,hp,B,T,β,hB,hT,hβ,he,?_⟩
  intro i Z U old s ho a g ha hg D V
  have h₄ (A : Bank) (hz : close A l.r (book l U s K D a g)) : V A := by
    obtain ⟨_,_,_,_,_,ht',_,hs',_,_⟩ := hd i
    have hu := start l (dev i) f hk hh hβ he Z U A old s ho ha hg h₃ hs' ht' hz
    exact ⟨hu,(dev i).joined hfix hu.1 (fun _ h => ⟨h,hγ,c.retry,hu.2.1⟩)⟩
  obtain ⟨A,hA,hv⟩ := measured U l s ha hg h₃
  exact ⟨⟨A,h₄ A hA,hv⟩,h₄⟩

end RenewableSelfRevision.Commissioning
