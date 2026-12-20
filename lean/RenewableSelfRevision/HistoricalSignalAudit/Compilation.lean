import RenewableSelfRevision.HistoricalBelief.Physical

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Compilation
open HistoricalBelief MeasureTheory Finset
open scoped Classical
variable {S A O X Y : Type*}

abbrev Store (A O : Type*) (T : ℕ) := Σ n : Fin (T+1), Fin n.val → A × O

def pack (T : ℕ) (h : List (A × O)) : Store A O T :=
  if e : h.length ≤ T then ⟨⟨h.length,Nat.lt_succ.mpr e⟩,h.get⟩
  else ⟨⟨0,Nat.zero_lt_succ _⟩,Fin.elim0⟩

def read {T : ℕ} (h : Store A O T) : List (A × O) := List.ofFn h.2

def write {T : ℕ} (h : Store A O T) (x : A × O) : Store A O T := pack T (x::read h)

theorem identity {T : ℕ} (h : List (A × O)) (hh : h.length ≤ T) :
    read (pack T h) = h := by
  rw [pack,dif_pos hh]
  exact List.ofFn_get h

theorem update {T : ℕ} (h : List (A × O)) (hh : h.length < T) (x : A × O) :
    read (write (pack T h) x) = x::h := by
  rw [write,identity h hh.le,identity _ (by simpa using hh)]

variable [Fintype A] [Fintype O] [Fintype S] (π : Policy A O) {T : ℕ}

theorem finite (T : ℕ) : Finite (Store A O T) := by infer_instance

def table (h : Store A O T) := π.k (read h)

def reactive (T : ℕ) : Policy A O where
  k h := table π (pack T h)
  law _ := π.law _

omit [Fintype O] in
theorem matchPolicy (h : List (A × O)) (hh : h.length ≤ T) :
    (reactive π T).k h = π.k h := by simp [reactive,table,identity h hh]

omit [Fintype O] in
theorem factor (h : List (A × O)) (hh : h.length ≤ T) :
    Camera.factor (reactive π T) h = Camera.factor π h := by
  induction h with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨a,o⟩ := p
    have hu : t.length ≤ T := by simp at hh;omega
    rw [Camera.factor,Camera.factor,ih hu,matchPolicy π t hu]

variable {π} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : Camera S A O} {b : Belief S} {J : A → S → ℝ}
    (F : Physical μ D π b J) (G : Physical ν D (reactive π T) b J)

theorem history (h : List (A × O)) (hh : h.length ≤ T) (i : S) :
    μ.real (F.cell h i) = ν.real (G.cell h i) := by
  rw [F.state,G.state,Camera.raw,Camera.raw,factor π h hh]

theorem alive (n : ℕ) (hn : n ≤ T) : μ.real (F.active n) = ν.real (G.active n) := by
  rw [F.live,G.live]
  apply sum_congr rfl
  intro w _
  simp only [Camera.raw,factor π _ (by simpa using hn : (List.ofFn w).length ≤ T)]

theorem terminal (n : ℕ) (hn : n < T) : μ.real (F.hit n) = ν.real (G.hit n) := by
  rw [F.terminal,G.terminal,Camera.flux,Camera.flux]
  apply sum_congr rfl
  intro w _
  have hh : (List.ofFn w).length ≤ T := by simpa using hn.le
  simp only [Camera.debit,Camera.raw,factor π _ hh,matchPolicy π _ hh]

end RenewableSelfRevision.HistoricalSignalAudit.Compilation
