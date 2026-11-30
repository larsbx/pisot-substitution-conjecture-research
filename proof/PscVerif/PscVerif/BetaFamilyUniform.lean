import PscVerif.BetaFamilySymbolic
import PscVerif.BetaFamilyBalancedPairsData

/-!
# A balanced-pair certificate for `σ_k²` uniform in `k ≥ 5`

`famS` is a family of 51 symbolic balanced pairs, built from fixed letters and blocks
`1^(k+c)`. For every `k ≥ 5`, its instantiation `fam k` is the output of the KLOSW
balanced-pair algorithm on the seed `(0y, y0)`, `y = 1^k 2 1`:
`certificate_uniform k : Certificate k ([0] ++ yk k, yk k ++ [0]) (fam k)`.

The proof runs the symbolic engine of `PscVerif.BetaFamilySymbolic` once per pair, by kernel
evaluation (`decide +kernel`), and transfers its output to every `k ≥ 5` by `eng_sound`.
Together with the fixed-`k` certificates of `PscVerif.BetaFamilyBalancedPairsData`,
`certificate_all` covers every `k ≥ 2`. KLOSW Lemma 8 and Theorem 9 remain external.

Source decision: `docs/beta-klosw-balanced-pairs-stop-go-2026-11-29.md`.
-/

set_option autoImplicit false

namespace Psc.BetaFamilyUniform

open Psc.BetaFamilyBalancedPairs Psc.BetaFamilySymbolic

/-- The 51-pair family, with `1^(k+c)` written `.r [.l 1] c`. -/
def famS : List (List Tok × List Tok) := [
  ([.l 0, .r [.l 1] (0), .l 2, .l 1],
   [.r [.l 1] (0), .l 2, .l 1, .l 0]),
  ([.l 0, .l 1],
   [.l 1, .l 0]),
  ([.l 1],
   [.l 1]),
  ([.l 2, .l 1],
   [.l 1, .l 2]),
  ([.l 0],
   [.l 0]),
  ([.l 2],
   [.l 2]),
  ([.r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 1],
   [.l 0, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2]),
  ([.r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 1, .l 1],
   [.l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2]),
  ([.r [.l 1] (0), .l 2, .l 0, .l 0, .l 1],
   [.l 0, .l 1, .l 0, .r [.l 1] (0), .l 2]),
  ([.l 1, .l 0],
   [.l 0, .l 1]),
  ([.l 1, .l 2, .l 1, .l 0],
   [.l 2, .l 0, .l 1, .l 1]),
  ([.l 1, .l 1, .l 2, .l 0],
   [.l 2, .l 0, .l 1, .l 1]),
  ([.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1],
   [.l 2, .l 0, .l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2]),
  ([.l 1, .l 2],
   [.l 2, .l 1]),
  ([.l 0, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2],
   [.r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 1]),
  ([.l 0, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0],
   [.r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 0, .l 1]),
  ([.l 0, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2],
   [.r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 1]),
  ([.l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0],
   [.r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 1, .l 0, .l 1]),
  ([.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0],
   [.l 2, .l 0, .l 0, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2]),
  ([.l 1, .l 1, .l 0],
   [.l 0, .l 1, .l 1]),
  ([.l 0, .l 1, .l 0, .r [.l 1] (0), .l 2],
   [.r [.l 1] (0), .l 2, .l 0, .l 0, .l 1]),
  ([.l 2, .l 0, .l 1],
   [.l 1, .l 2, .l 0]),
  ([.l 2, .l 0, .l 1, .l 1],
   [.l 1, .l 2, .l 1, .l 0]),
  ([.l 2, .l 0, .l 1, .l 1],
   [.l 1, .l 1, .l 2, .l 0]),
  ([.l 2, .l 0, .l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 1, .l 0, .r [.l 1] (0), .l 2],
   [.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 1]),
  ([.l 2, .l 0, .l 0, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2],
   [.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0]),
  ([.l 0, .l 1, .l 1],
   [.l 1, .l 1, .l 0]),
  ([.l 2, .l 0, .l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2],
   [.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1]),
  ([.l 2, .l 0, .l 0, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2],
   [.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0]),
  ([.l 2, .l 0, .l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 1, .l 0, .r [.l 1] (0), .l 2],
   [.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 1]),
  ([.l 2, .l 0, .l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2],
   [.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1]),
  ([.r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 0, .l 1],
   [.l 0, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0]),
  ([.r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 1],
   [.l 0, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2]),
  ([.r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 1, .l 0, .l 1],
   [.l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0]),
  ([.l 2, .l 0, .l 0, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2],
   [.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0]),
  ([.r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 1, .l 0, .l 1, .l 1],
   [.l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 1, .l 0]),
  ([.l 2, .l 0, .l 0, .l 1, .l 1],
   [.l 1, .l 1, .l 2, .l 0, .l 0]),
  ([.l 2, .l 0, .l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0],
   [.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 0, .l 1]),
  ([.l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2],
   [.r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 1, .l 1]),
  ([.l 1, .l 2, .l 0],
   [.l 2, .l 0, .l 1]),
  ([.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1],
   [.l 2, .l 0, .l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2]),
  ([.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 1],
   [.l 2, .l 0, .l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 1, .l 0, .r [.l 1] (0), .l 2]),
  ([.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0],
   [.l 2, .l 0, .l 0, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2]),
  ([.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0],
   [.l 2, .l 0, .l 0, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2]),
  ([.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 1],
   [.l 2, .l 0, .l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 1, .l 0, .r [.l 1] (0), .l 2]),
  ([.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 0, .l 1],
   [.l 2, .l 0, .l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0]),
  ([.r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 1, .l 1],
   [.l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2]),
  ([.l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 1, .l 0],
   [.r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1, .l 1, .l 0, .l 1, .l 1]),
  ([.l 1, .l 1, .l 2, .l 0, .l 0],
   [.l 2, .l 0, .l 0, .l 1, .l 1]),
  ([.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1],
   [.l 2, .l 0, .l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2]),
  ([.l 2, .l 0, .l 0, .l 1, .l 1, .l 1, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2],
   [.l 1, .l 1, .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .r [.l 1] (0), .l 2, .l 0, .l 0, .l 1])
]

/-- Generation depth of each pair from the seed's factors. -/
def depthU : List Nat := [0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,5]
/-- A parent at the previous depth (index into `famS`). -/
def parU : List Nat := [0,0,0,0,0,0,0,0,0,3,3,3,3,6,6,6,6,6,6,6,9,10,10,10,10,11,11,11,12,12,13,14,14,14,14,16,16,18,18,21,21,22,23,24,24,25,25,32,32,36,48]

def instP (k : Nat) (p : List Tok × List Tok) : W × W := (instL k p.1, instL k p.2)

/-- The family at `k`. -/
def fam (k : Nat) : List (W × W) := famS.map (instP k)

/-- `y = 1^k 2 1`, the first return word of `0`. -/
def yk (k : Nat) : W := List.replicate k 1 ++ [2, 1]

/-- The symbolic seed `(0y, y0)`. -/
def seedS : List Tok × List Tok := ([.l 0, one, .l 2, .l 1], [one, .l 2, .l 1, .l 0])

def pairBeq (p q : List Tok × List Tok) : Bool := tokBeqL p.1 q.1 && tokBeqL p.2 q.2

theorem pairBeq_eq {p q : List Tok × List Tok} (h : pairBeq p q = true) : p = q := by
  simp only [pairBeq, Bool.and_eq_true] at h
  exact Prod.ext (tokBeqL_eq _ _ h.1) (tokBeqL_eq _ _ h.2)

def inFam (p : List Tok × List Tok) : Bool := famS.any (pairBeq p)

theorem mem_fam_of_inFam (k : Nat) {p : List Tok × List Tok} (h : inFam p = true) :
    instP k p ∈ fam k := by
  simp only [inFam, List.any_eq_true] at h
  obtain ⟨q, hq, e⟩ := h
  rw [pairBeq_eq e]
  exact List.mem_map_of_mem hq

mutual
def lettersT : Tok → List Nat
  | .l a => [a]
  | .r w _ => lettersL w
def lettersL : List Tok → List Nat
  | [] => []
  | t :: ts => lettersT t ++ lettersL ts
end

-- Letters present for every `k ≥ 5`.
mutual
def sureT : Tok → List Nat
  | .l a => [a]
  | .r w c => if -4 ≤ c then sureL w else []
def sureL : List Tok → List Nat
  | [] => []
  | t :: ts => sureT t ++ sureL ts
end

mutual
theorem mem_lettersT (k : Nat) : ∀ (t : Tok) (a : Nat), a ∈ inst k t → a ∈ lettersT t
  | .l b, a, h => by simpa [lettersT] using h
  | .r w c, a, h => by
    rw [inst_r] at h
    exact mem_lettersL k w a (mem_rpt h)
theorem mem_lettersL (k : Nat) : ∀ (ts : List Tok) (a : Nat), a ∈ instL k ts → a ∈ lettersL ts
  | [], a, h => by simp at h
  | t :: ts, a, h => by
    rw [instL_cons, List.mem_append] at h
    rcases h with h | h
    · exact List.mem_append_left _ (mem_lettersT k t a h)
    · exact List.mem_append_right _ (mem_lettersL k ts a h)
end

mutual
theorem mem_sureT (k : Nat) (hk : 5 ≤ k) : ∀ (t : Tok) (a : Nat), a ∈ sureT t → a ∈ inst k t
  | .l b, a, h => by simpa [sureT] using h
  | .r w c, a, h => by
    simp only [sureT] at h
    split_ifs at h with hc
    · rw [inst_r]
      exact mem_rpt_of_pos (by omega) (mem_sureL k hk w a h)
    · simp at h
theorem mem_sureL (k : Nat) (hk : 5 ≤ k) : ∀ (ts : List Tok) (a : Nat), a ∈ sureL ts → a ∈ instL k ts
  | [], a, h => by simp [sureL] at h
  | t :: ts, a, h => by
    simp only [sureL, List.mem_append] at h
    rw [instL_cons, List.mem_append]
    rcases h with h | h
    · exact Or.inl (mem_sureT k hk t a h)
    · exact Or.inr (mem_sureL k hk ts a h)
end

-- Every output piece lies in the family (up to the normal form of `1`-runs).
mutual
def allIn : Item → Bool
  | .piece S T => inFam (norm S, norm T)
  | .coins w => (lettersL w).all fun a => inFam ([.l a], [.l a])
  | .prep o _ => allInL o
def allInL : List Item → Bool
  | [] => true
  | i :: is => allIn i && allInL is
end

-- Some output piece is a coincidence, for every `k ≥ 5`.
mutual
def hasCoin : Item → Bool
  | .piece S T => tokBeqL S T
  | .coins w => !(sureL w).isEmpty
  | .prep o c => decide (-4 ≤ c) && hasCoinL o
def hasCoinL : List Item → Bool
  | [] => false
  | i :: is => hasCoin i || hasCoinL is
end

-- The pair `x` is an output piece, for every `k ≥ 5`.
mutual
def sureIn (x : List Tok × List Tok) : Item → Bool
  | .piece S T => pairBeq (norm S, norm T) x
  | .coins w => (sureL w).any fun a => pairBeq ([.l a], [.l a]) x
  | .prep o c => decide (-4 ≤ c) && sureInL x o
def sureInL (x : List Tok × List Tok) : List Item → Bool
  | [] => false
  | i :: is => sureIn x i || sureInL x is
end

mutual
theorem allIn_sound (k : Nat) (hk : 5 ≤ k) : ∀ i : Item, allIn i = true → ∀ c ∈ expand k i, c ∈ fam k
  | .piece S T, h, c, hc => by
    simp only [expand, List.mem_singleton] at hc
    subst hc
    have := mem_fam_of_inFam k h
    simpa [instP, norm_sound k hk] using this
  | .coins w, h, c, hc => by
    simp only [expand, List.mem_map] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    simp only [allIn, List.all_eq_true] at h
    have := mem_fam_of_inFam k (h a (mem_lettersL k w a ha))
    simpa [instP] using this
  | .prep o c', h, c, hc => by
    simp only [expand] at hc
    exact allInL_sound k hk o h c (mem_rpt hc)
theorem allInL_sound (k : Nat) (hk : 5 ≤ k) : ∀ o : List Item, allInL o = true → ∀ c ∈ expandL k o, c ∈ fam k
  | [], _, c, hc => by simp [expandL] at hc
  | i :: is, h, c, hc => by
    simp only [allInL, Bool.and_eq_true] at h
    simp only [expandL, List.mem_append] at hc
    rcases hc with hc | hc
    · exact allIn_sound k hk i h.1 c hc
    · exact allInL_sound k hk is h.2 c hc
end

mutual
theorem hasCoin_sound (k : Nat) (hk : 5 ≤ k) : ∀ i : Item, hasCoin i = true → ∃ c ∈ expand k i, c.1 = c.2
  | .piece S T, h => ⟨(instL k S, instL k T), by simp [expand], by simp [tokBeqL_eq _ _ h]⟩
  | .coins w, h => by
    simp only [hasCoin, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨([a], [a]), by simpa [expand] using mem_sureL k hk w a ha, rfl⟩
  | .prep o c, h => by
    simp only [hasCoin, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c0, hc0, he⟩ := hasCoinL_sound k hk o h.2
    exact ⟨c0, by simp only [expand]; exact mem_rpt_of_pos (by omega) hc0, he⟩
theorem hasCoinL_sound (k : Nat) (hk : 5 ≤ k) : ∀ o : List Item, hasCoinL o = true → ∃ c ∈ expandL k o, c.1 = c.2
  | [], h => by simp [hasCoinL] at h
  | i :: is, h => by
    simp only [hasCoinL, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨c, hc, he⟩ := hasCoin_sound k hk i h
      exact ⟨c, by simp [expandL, hc], he⟩
    · obtain ⟨c, hc, he⟩ := hasCoinL_sound k hk is h
      exact ⟨c, by simp [expandL, hc], he⟩
end

mutual
theorem sureIn_sound (k : Nat) (hk : 5 ≤ k) (x : List Tok × List Tok) : ∀ i : Item, sureIn x i = true → instP k x ∈ expand k i
  | .piece S T, h => by
    rw [← pairBeq_eq h]
    simp [expand, instP, norm_sound k hk]
  | .coins w, h => by
    simp only [sureIn, List.any_eq_true] at h
    obtain ⟨a, ha, e⟩ := h
    rw [← pairBeq_eq e]
    simpa [expand, instP] using mem_sureL k hk w a ha
  | .prep o c, h => by
    simp only [sureIn, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [expand]
    exact mem_rpt_of_pos (by omega) (sureInL_sound k hk x o h.2)
theorem sureInL_sound (k : Nat) (hk : 5 ≤ k) (x : List Tok × List Tok) : ∀ o : List Item, sureInL x o = true →
    instP k x ∈ expandL k o
  | [], h => by simp [sureInL] at h
  | i :: is, h => by
    simp only [sureInL, Bool.or_eq_true] at h
    simp only [expandL, List.mem_append]
    rcases h with h | h
    · exact Or.inl (sureIn_sound k hk x i h)
    · exact Or.inr (sureInL_sound k hk x is h)
end

/-! ## The checks, by kernel evaluation -/

def fuel : Nat := 4096

/-- The engine on the image of a symbolic pair. -/
def run (p : List Tok × List Tok) : Option (List Item × SSt) :=
  eng fuel (simgL p.1) (simgL p.2) sreset

def checkPair (p : List Tok × List Tok) : Bool :=
  match run p with
  | some (o, s') => sstBeq s' sreset && allInL o && (tokBeqL p.1 p.2 || hasCoinL o)
  | none => false

def checkSeed : Bool :=
  match eng fuel seedS.1 seedS.2 sreset with
  | some (o, _) => allInL o
  | none => false

def sureOut (x : List Tok × List Tok) : Option (List Item × SSt) → Bool
  | some (o, _) => sureInL x o
  | none => false

def checkGen : Bool :=
  famS.length == depthU.length && famS.length == parU.length &&
  (famS.zip (depthU.zip parU)).all fun q =>
    if q.2.1 = 0 then sureOut q.1 (eng fuel seedS.1 seedS.2 sreset)
    else
      match famS[q.2.2]?, depthU[q.2.2]? with
      | some y, some e => e + 1 == q.2.1 && sureOut q.1 (run y)
      | _, _ => false

theorem checkPair_all : famS.all checkPair = true := by decide +kernel

theorem checkSeed_ok : checkSeed = true := by decide +kernel

theorem checkGen_ok : checkGen = true := by decide +kernel

/-! ## Transfer to every `k ≥ 5` -/

theorem sreset_inst (k : Nat) : sreset.inst k = reset := by simp [SSt.inst, sreset, reset]

theorem instP_seed (k : Nat) : instP k seedS = ([0] ++ yk k, yk k ++ [0]) := by
  simp [instP, seedS, yk, one, inst_r, rpt_single]

/-- The children of a family pair are the expanded engine output. -/
theorem children_run (k : Nat) (hk : 5 ≤ k) {p : List Tok × List Tok} {o : List Item} {s' : SSt}
    (h : run p = some (o, s')) :
    children k (instP k p) = expandL k o ∧
      (img k (instP k p).1).length = (img k (instP k p).2).length ∧
      go reset (img k (instP k p).1) (img k (instP k p).2) = (expandL k o, s'.inst k) := by
  obtain ⟨hl, hg⟩ := eng_sound k hk _ _ _ _ _ _ h
  rw [sreset_inst] at hg
  simp only [instP, img_instL]
  refine ⟨?_, hl, hg⟩
  simp only [children, img_instL, split_eq_go, hg]

theorem seed_split (k : Nat) (hk : 5 ≤ k) {o : List Item} {s' : SSt}
    (h : eng fuel seedS.1 seedS.2 sreset = some (o, s')) :
    split ([0] ++ yk k, yk k ++ [0]) = expandL k o := by
  obtain ⟨_, hg⟩ := eng_sound k hk _ _ _ _ _ _ h
  rw [sreset_inst] at hg
  rw [← instP_seed, split_eq_go]
  simp only [instP, hg]

theorem checkPair_spec {p : List Tok × List Tok} (h : checkPair p = true) :
    ∃ o, run p = some (o, sreset) ∧ allInL o = true ∧ (tokBeqL p.1 p.2 = true ∨ hasCoinL o = true) := by
  unfold checkPair at h
  split at h
  · rename_i o s' hr
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [sstBeq_eq h1] at hr
    exact ⟨o, hr, h2, h3⟩
  · simp at h

theorem pair_check {p : List Tok × List Tok} (hp : p ∈ famS) : checkPair p = true := by
  have := checkPair_all
  simp only [List.all_eq_true] at this
  exact this p hp

theorem fixed_take (k : Nat) (hk : 1 ≤ k) :
    (img k (img k [0])).take (k + 4) = [0] ++ yk k ++ [0] := by
  have e0 : img k [0] = instL k (simgL [.l 0]) := by rw [← img_instL]; simp
  have e1 : img k (img k [0]) = instL k (simgL (simgL [.l 0])) := by rw [e0, img_instL]
  have e2 : simgL (simgL [.l 0]) =
      [.l 0, one, .l 2, .r (sqT 1) 0, .l 1, .l 1, .l 0, one, .l 2] := by
    simp [simgL, simg, sqT, per, one]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [e1, e2]
  simp only [instL_cons, inst_l, inst_r, one, sqT, per, instL_nil]
  have hn : ((↑(j + 1) : Int) + 0).toNat = j + 1 := by omega
  rw [hn]
  simp only [rpt_succ]
  simp [rpt_single, yk, List.take_append, List.replicate_succ]

theorem seed_prefix (k : Nat) (hk : 1 ≤ k) :
    (Psc.BetaFamilyFixedWord.pref k (([0] ++ yk k).length + 1)).map Fin.val = [0] ++ yk k ++ [0] := by
  have hlen : ([0] ++ yk k).length + 1 = k + 4 := by simp [yk]
  have ht := fixed_take k hk
  have hL : k + 4 ≤ (img k (img k [0])).length := by
    have := congrArg List.length ht
    simp only [List.length_take, yk, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil] at this
    omega
  rw [hlen, pref_eq k _ hL, ht]

/-- **Item 3.** For every `k ≥ 5` the 51-pair family is a KLOSW balanced-pair certificate for
`σ_k²` on the seed `(0y, y0)`, `y = 1^k 2 1`. -/
theorem certificate_uniform (k : Nat) (hk : 5 ≤ k) :
    Certificate k ([0] ++ yk k, yk k ++ [0]) (fam k) := by
  have hmem : ∀ c ∈ fam k, ∃ p ∈ famS, c = instP k p := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    exact ⟨p, hp, rfl⟩
  have hseed : ∃ o : List Item × SSt, eng fuel seedS.1 seedS.2 sreset = some (o.1, o.2) ∧
      allInL o.1 = true := by
    have := checkSeed_ok
    unfold checkSeed at this
    split at this
    · rename_i o s' h
      exact ⟨(o, s'), h, this⟩
    · simp at this
  obtain ⟨⟨oS, sS⟩, hS, hSin⟩ := hseed
  -- generation from the seed, by depth
  have hgen : ∀ d (x : List Tok × List Tok) (i : Nat), (x, (d, i)) ∈ famS.zip (depthU.zip parU) →
      Gen k ([0] ++ yk k, yk k ++ [0]) (instP k x) := by
    have hg := checkGen_ok
    simp only [checkGen, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hg
    obtain ⟨⟨hl1, hl2⟩, hg⟩ := hg
    intro d
    induction d with
    | zero =>
      intro x i hx
      have := hg _ hx
      simp only [↓reduceIte] at this
      unfold sureOut at this
      rw [hS] at this
      apply Gen.base
      rw [seed_split k hk hS]
      exact sureInL_sound k hk x oS this
    | succ d ih =>
      intro x i hx
      have := hg _ hx
      simp only [Nat.add_one_ne_zero, ↓reduceIte] at this
      split at this
      · rename_i y e hy he
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.add_right_cancel_iff] at this
        obtain ⟨rfl, hsure⟩ := this
        have hi : i < famS.length := by
          rcases (List.getElem?_eq_some_iff).1 hy with ⟨hi, _⟩
          exact hi
        obtain ⟨j, hj⟩ : ∃ j, parU[i]? = some j :=
          ⟨parU[i]'(by omega), List.getElem?_eq_getElem _⟩
        have hyz : (y, (e, j)) ∈ famS.zip (depthU.zip parU) := by
          apply List.mem_of_getElem?
          rw [List.getElem?_zip_eq_some]
          exact ⟨hy, by rw [List.getElem?_zip_eq_some]; exact ⟨he, hj⟩⟩
        have hgy := ih y j hyz
        have hyf : y ∈ famS := List.mem_of_getElem? hy
        obtain ⟨o, hr, _, _⟩ := checkPair_spec (pair_check hyf)
        unfold sureOut at hsure
        rw [hr] at hsure
        apply Gen.step hgy
        rw [(children_run k hk hr).1]
        exact sureInL_sound k hk x o hsure
      · simp at this
  have hgenF : ∀ c ∈ fam k, Gen k ([0] ++ yk k, yk k ++ [0]) c := by
    have hg := checkGen_ok
    simp only [checkGen, Bool.and_eq_true, beq_iff_eq] at hg
    obtain ⟨⟨hl1, hl2⟩, _⟩ := hg
    intro c hc
    obtain ⟨x, hx, rfl⟩ := hmem c hc
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    have hlt : i < famS.length := ((List.getElem?_eq_some_iff).1 hi).1
    obtain ⟨d, hd⟩ : ∃ d, depthU[i]? = some d := ⟨depthU[i]'(by omega), List.getElem?_eq_getElem _⟩
    obtain ⟨j, hj⟩ : ∃ j, parU[i]? = some j := ⟨parU[i]'(by omega), List.getElem?_eq_getElem _⟩
    apply hgen d x j
    apply List.mem_of_getElem?
    rw [List.getElem?_zip_eq_some]
    exact ⟨hi, by rw [List.getElem?_zip_eq_some]; exact ⟨hd, hj⟩⟩
  refine ⟨⟨yk k, rfl⟩, seed_prefix k (by omega), ?_, ?_, ?_, ?_, ?_, hgenF⟩
  · -- the seed's factors lie in the family
    intro c hc
    rw [seed_split k hk hS] at hc
    exact allInL_sound k hk oS hSin c hc
  · -- closed
    intro c hc d hd
    obtain ⟨p, hp, rfl⟩ := hmem c hc
    obtain ⟨o, hr, hin, _⟩ := checkPair_spec (pair_check hp)
    rw [(children_run k hk hr).1] at hd
    exact allInL_sound k hk o hin d hd
  · -- lifted
    intro c hc
    obtain ⟨p, hp, rfl⟩ := hmem c hc
    obtain ⟨o, hr, _, _⟩ := checkPair_spec (pair_check hp)
    obtain ⟨hch, hl, hg⟩ := children_run k hk hr
    have hf := go_flatten reset _ _ hl
    rw [hg, sreset_inst] at hf
    simp only [reset, List.append_nil, List.nil_append] at hf
    rw [hch]
    exact hf
  · -- balanced
    intro c hc
    exact bal_of_gen (hgenF c hc)
  · -- coincidence
    intro c hc
    obtain ⟨p, hp, rfl⟩ := hmem c hc
    obtain ⟨o, hr, _, hco⟩ := checkPair_spec (pair_check hp)
    rcases hco with he | he
    · apply Reach.coin
      simp [instP, tokBeqL_eq _ _ he]
    · obtain ⟨d, hd, hde⟩ := hasCoinL_sound k hk o he
      apply Reach.step (c := d)
      · rw [(children_run k hk hr).1]; exact hd
      · exact Reach.coin hde

/-- With the fixed-`k` certificates, the balanced-pair certificate holds for every `k ≥ 2`. -/
theorem certificate_all (k : Nat) (hk : 2 ≤ k) :
    ∃ G, Certificate k ([0] ++ yk k, yk k ++ [0]) G := by
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | rfl | h5
  · exact ⟨_, Data.certificate2⟩
  · exact ⟨_, Data.certificate3⟩
  · exact ⟨_, Data.certificate4⟩
  · exact ⟨_, certificate_uniform k h5⟩

/-- Controls: the instantiated family has 51 pairs at `k = 5` and agrees with the fixed-`k`
certificates there, as sets. -/
theorem fam_length (k : Nat) : (fam k).length = 51 := by simp [fam, famS]

theorem fam5_eq_cert5 : (fam 5).all Data.cert5.contains && Data.cert5.all (fam 5).contains := by
  decide +kernel

end Psc.BetaFamilyUniform
