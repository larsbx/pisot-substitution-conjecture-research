import PscVerif.BetaFamilyBalancedPairs

/-!
# Symbolic block-power words for `σ_k²`, the split transducer, and a symbolic split engine

The certificates of `PscVerif.BetaFamilyBalancedPairsData` fix `k`. To treat every `k` at
once, this module works with words containing blocks `w^(k+c)` whose exponent depends on `k`.

1. **Symbolic words.** `Tok` is a letter `l a` or a block `r w c`, read as `(inst w)^(k+c)`.
   `simg` computes `σ_k²` on symbolic words, and `img_instL` says that it commutes with
   instantiation, for every `k`.
2. **Split as a transducer.** `go` reads aligned letter pairs left to right, keeping the
   count difference and the open piece. `split_eq_go` identifies it with `split`, so
   concatenation is a composition of runs (`go_append`), which gives the split-append law
   `split_append` and the periodic law `go_rpt`.
3. **Symbolic engine.** `eng` runs `go` on symbolic words. It treats aligned identical blocks
   in one step, aligned periodic blocks whose period returns the state in one step (`prep`),
   and otherwise rewrites a side by instantiation-preserving identities (unfolding, rotation,
   phase splitting). `eng_sound` says that whenever it succeeds, for every `k ≥ 5`, it returns
   exactly the pieces of `go`. The engine's choices are heuristics and carry no weight.

Source decision: `docs/beta-klosw-balanced-pairs-stop-go-2026-11-29.md`.
-/

set_option autoImplicit false

namespace Psc.BetaFamilySymbolic

open Psc.BetaFamilyBalancedPairs

/-! ## Powers of a list -/

/-- `rpt w n = w^n`. -/
def rpt {α : Type} (w : List α) (n : Nat) : List α := (List.replicate n w).flatten

@[simp] theorem rpt_zero {α : Type} (w : List α) : rpt w 0 = [] := rfl

theorem rpt_succ {α : Type} (w : List α) (n : Nat) : rpt w (n + 1) = w ++ rpt w n := by
  simp [rpt, List.replicate_succ]

theorem rpt_add {α : Type} (w : List α) (a b : Nat) : rpt w (a + b) = rpt w a ++ rpt w b := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.add_right_comm, rpt_succ, ih, rpt_succ, List.append_assoc]

theorem rpt_succ' {α : Type} (w : List α) (n : Nat) : rpt w (n + 1) = rpt w n ++ w := by
  rw [rpt_add]; simp [rpt]

theorem length_rpt {α : Type} (w : List α) (n : Nat) : (rpt w n).length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [rpt_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem rpt_single {α : Type} (a : α) (n : Nat) : rpt [a] n = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rpt_succ, ih, List.replicate_succ]; rfl

/-- `u (v u)^n = (u v)^n u`. -/
theorem rpt_rot {α : Type} (u v : List α) (n : Nat) : u ++ rpt (v ++ u) n = rpt (u ++ v) n ++ u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rpt_succ, rpt_succ, List.append_assoc (u ++ v), ← ih]
    simp

/-- `(u v)^(n+1) = u (v u)^n v`. -/
theorem rpt_split {α : Type} (u v : List α) (n : Nat) :
    rpt (u ++ v) (n + 1) = u ++ rpt (v ++ u) n ++ v := by
  rw [rpt_succ', rpt_rot]
  simp

theorem mem_rpt {α : Type} {w : List α} {n : Nat} {x : α} (h : x ∈ rpt w n) : x ∈ w := by
  simp only [rpt, List.mem_flatten, List.mem_replicate] at h
  obtain ⟨_, ⟨_, rfl⟩, hx⟩ := h
  exact hx

theorem mem_rpt_of_pos {α : Type} {w : List α} {n : Nat} {x : α} (hn : 1 ≤ n) (h : x ∈ w) :
    x ∈ rpt w n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [rpt_succ]
  exact List.mem_append_left _ h

/-! ## 1. Symbolic words -/

/-- A letter, or a block `w^(k+c)`. -/
inductive Tok where
  | l (a : Nat)
  | r (w : List Tok) (c : Int)

mutual
/-- Instantiation of a token at `k`. -/
def inst (k : Nat) : Tok → W
  | .l a => [a]
  | .r w c => rpt (instL k w) ((k : Int) + c).toNat
/-- Instantiation of a symbolic word at `k`. -/
def instL (k : Nat) : List Tok → W
  | [] => []
  | t :: ts => inst k t ++ instL k ts
end

@[simp] theorem instL_nil (k : Nat) : instL k [] = [] := by simp [instL]

@[simp] theorem instL_cons (k : Nat) (t : Tok) (ts : List Tok) :
    instL k (t :: ts) = inst k t ++ instL k ts := by simp [instL]

@[simp] theorem inst_l (k a : Nat) : inst k (.l a) = [a] := by simp [inst]

theorem inst_r (k : Nat) (w : List Tok) (c : Int) :
    inst k (.r w c) = rpt (instL k w) ((k : Int) + c).toNat := by simp [inst]

@[simp] theorem instL_append (k : Nat) (u v : List Tok) :
    instL k (u ++ v) = instL k u ++ instL k v := by
  induction u with
  | nil => simp
  | cons t u ih => simp [ih]

theorem instL_rpt (k : Nat) (w : List Tok) (n : Nat) : instL k (rpt w n) = rpt (instL k w) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [rpt_succ, instL_append, ih, rpt_succ]

/-- `1^k`. -/
def one : Tok := .r [.l 1] 0

/-- `σ_k(1) = 0 1^k 2`. -/
def per : List Tok := [.l 0, one, .l 2]

/-- `σ_k²` on letters, symbolically. -/
def sqT : Nat → List Tok
  | 0 => per
  | 1 => [.l 1, .r per 0, .l 0, .l 0, .l 1]
  | _ => [.l 1, .l 1, .l 0, one, .l 2]

mutual
/-- `σ_k²` on a token. -/
def simg : Tok → List Tok
  | .l a => sqT a
  | .r w c => [.r (simgL w) c]
/-- `σ_k²` on a symbolic word. -/
def simgL : List Tok → List Tok
  | [] => []
  | t :: ts => simg t ++ simgL ts
end

@[simp] theorem simgL_nil : simgL [] = [] := by simp [simgL]

@[simp] theorem simgL_cons (t : Tok) (ts : List Tok) : simgL (t :: ts) = simg t ++ simgL ts := by
  simp [simgL]

theorem simgL_append (u v : List Tok) : simgL (u ++ v) = simgL u ++ simgL v := by
  induction u with
  | nil => simp
  | cons t u ih => simp [ih]

theorem img_append (k : Nat) (u v : W) : img k (u ++ v) = img k u ++ img k v := by
  simp [img]

theorem img_rpt (k : Nat) (w : W) (n : Nat) : img k (rpt w n) = rpt (img k w) n := by
  induction n with
  | zero => simp [img]
  | succ n ih => rw [rpt_succ, img_append, ih, rpt_succ]

theorem instL_per (k : Nat) : instL k per = [0] ++ List.replicate k 1 ++ [2] := by
  simp [per, one, inst_r, rpt_single]

theorem sqT_val (k a : Nat) : instL k (sqT a) = BetaFamilyBalancedPairs.sq k a := by
  rcases a with _ | _ | a
  · simp [sqT, BetaFamilyBalancedPairs.sq, s1, instL_per]
  · simp only [sqT, BetaFamilyBalancedPairs.sq, instL_cons, inst_l, inst_r, instL_per, instL_nil]
    simp [s1, List.map_replicate, rpt]
  · simp [sqT, BetaFamilyBalancedPairs.sq, s1, one, inst_r, rpt_single]

mutual
theorem img_inst (k : Nat) : ∀ t : Tok, img k (inst k t) = instL k (simg t)
  | .l a => by simp [simg, img, sqT_val]
  | .r w c => by
    rw [inst_r, img_rpt, img_instL k w]
    simp [simg, inst_r]
/-- **Item 1.** `σ_k²` commutes with instantiation, for every `k`. -/
theorem img_instL (k : Nat) : ∀ ts : List Tok, img k (instL k ts) = instL k (simgL ts)
  | [] => by simp [img]
  | t :: ts => by
    rw [instL_cons, img_append, img_inst k t, img_instL k ts]
    simp
end

/-! ## 2. Split as a transducer -/

/-- Count difference of an aligned letter pair. -/
def dvec (a b : Nat) : Int × Int × Int := (dlt a b 0, dlt a b 1, dlt a b 2)

def addv (x y : Int × Int × Int) : Int × Int × Int := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

/-- Transducer state: count difference and the open piece, in reading order. -/
structure St where
  d : Int × Int × Int
  au : W
  av : W

def reset : St := ⟨(0, 0, 0), [], []⟩

/-- Read one aligned pair; close the piece when the counts agree. -/
def step (s : St) (a b : Nat) : List (W × W) × St :=
  if addv s.d (dvec a b) = (0, 0, 0) then ([(s.au ++ [a], s.av ++ [b])], reset)
  else ([], ⟨addv s.d (dvec a b), s.au ++ [a], s.av ++ [b]⟩)

/-- Read two words in parallel. -/
def go : St → W → W → List (W × W) × St
  | s, a :: u, b :: v => ((step s a b).1 ++ (go (step s a b).2 u v).1, (go (step s a b).2 u v).2)
  | s, _, _ => ([], s)

@[simp] theorem go_nil_left (s : St) (v : W) : go s [] v = ([], s) := by cases v <;> rfl

@[simp] theorem go_nil_right (s : St) (u : W) : go s u [] = ([], s) := by cases u <;> rfl

theorem go_cons (s : St) (a b : Nat) (u v : W) :
    go s (a :: u) (b :: v) = ((step s a b).1 ++ (go (step s a b).2 u v).1, (go (step s a b).2 u v).2) :=
  rfl

theorem splitGo_go : ∀ (u v ru rv : W) (d0 d1 d2 : Int),
    splitGo u v d0 d1 d2 ru rv = (go ⟨(d0, d1, d2), ru.reverse, rv.reverse⟩ u v).1
  | [], v, ru, rv, d0, d1, d2 => by cases v <;> simp [splitGo]
  | a :: u, [], ru, rv, d0, d1, d2 => by simp [splitGo]
  | a :: u, b :: v, ru, rv, d0, d1, d2 => by
    rw [splitGo, go_cons]
    by_cases h : d0 + dlt a b 0 = 0 ∧ d1 + dlt a b 1 = 0 ∧ d2 + dlt a b 2 = 0
    · have h' : addv (d0, d1, d2) (dvec a b) = (0, 0, 0) := by simp [addv, dvec, h.1, h.2.1, h.2.2]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), splitGo_go u v [] [] 0 0 0]
      simp [step, h', reset]
    · have h' : addv (d0, d1, d2) (dvec a b) ≠ (0, 0, 0) := by
        simp only [addv, dvec, ne_eq, Prod.mk.injEq]; exact h
      have e : step ⟨(d0, d1, d2), ru.reverse, rv.reverse⟩ a b =
          ([], ⟨addv (d0, d1, d2) (dvec a b), ru.reverse ++ [a], rv.reverse ++ [b]⟩) := by
        simp only [step, ite_eq_right_iff]; exact fun h'' => absurd h'' h'
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), splitGo_go u v (a :: ru) (b :: rv), e]
      simp [addv, dvec]

/-- `split` is the transducer run from the reset state. -/
theorem split_eq_go (p : W × W) : split p = (go reset p.1 p.2).1 := by
  simp [split, splitGo_go, reset]

/-- Concatenation is composition of runs. -/
theorem go_append : ∀ (s : St) (x y u v : W), x.length = y.length →
    go s (x ++ u) (y ++ v) =
      ((go s x y).1 ++ (go (go s x y).2 u v).1, (go (go s x y).2 u v).2)
  | s, [], [], u, v, _ => by simp
  | s, a :: x, b :: y, u, v, h => by
    simp only [List.cons_append, go_cons]
    rw [go_append (step s a b).2 x y u v (by simpa using h)]
    simp
  | s, [], _ :: _, _, _, h => by simp at h
  | s, _ :: _, [], _, _, h => by simp at h

/-- A period that returns the state is read as a power of its pieces. -/
theorem go_rpt (s : St) (x y : W) (o : List (W × W)) (hl : x.length = y.length)
    (h : go s x y = (o, s)) (n : Nat) : go s (rpt x n) (rpt y n) = (rpt o n, s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rpt_succ, rpt_succ, go_append s x y _ _ hl, h]
    simp [ih, rpt_succ]

theorem addv_zero_right (x : Int × Int × Int) : addv x (dvec 0 0) = x ∧ addv x (dvec 1 1) = x ∧
    addv x (dvec 2 2) = x := by
  simp [addv, dvec, dlt]

theorem addv_same (x : Int × Int × Int) (a : Nat) : addv x (dvec a a) = x := by
  simp [addv, dvec, dlt]

/-- An aligned identical block inside an open piece is absorbed. -/
theorem go_same_open (d : Int × Int × Int) (hd : d ≠ (0, 0, 0)) :
    ∀ (w au av : W), go ⟨d, au, av⟩ w w = ([], ⟨d, au ++ w, av ++ w⟩)
  | [], au, av => by simp
  | a :: w, au, av => by
    rw [go_cons]
    have e : step ⟨d, au, av⟩ a a = ([], ⟨d, au ++ [a], av ++ [a]⟩) := by
      simp [step, addv_same, hd]
    rw [e, go_same_open d hd w]
    simp

/-- An aligned identical block read from the reset state gives coincidences. -/
theorem go_same_reset : ∀ w : W, go reset w w = (w.map fun a => ([a], [a]), reset)
  | [] => by simp
  | a :: w => by
    rw [go_cons]
    have e : step reset a a = ([([a], [a])], reset) := by simp [step, reset, addv, dvec, dlt]
    rw [e, go_same_reset w]
    simp

/-- The pieces of a run concatenate back to what was read. -/
theorem go_flatten : ∀ (s : St) (u v : W), u.length = v.length →
    ((go s u v).1.map Prod.fst).flatten ++ (go s u v).2.au = s.au ++ u ∧
    ((go s u v).1.map Prod.snd).flatten ++ (go s u v).2.av = s.av ++ v
  | s, [], [], _ => by simp
  | s, a :: u, b :: v, h => by
    have ih := go_flatten (step s a b).2 u v (by simpa using h)
    rw [go_cons]
    by_cases hz : addv s.d (dvec a b) = (0, 0, 0)
    · have e : step s a b = ([(s.au ++ [a], s.av ++ [b])], reset) := by simp [step, hz]
      rw [e] at ih ⊢
      simp only [reset, List.nil_append] at ih ⊢
      simp [ih]
    · have e : step s a b = ([], ⟨addv s.d (dvec a b), s.au ++ [a], s.av ++ [b]⟩) := by
        simp [step, hz]
      rw [e] at ih ⊢
      simpa using ih
  | s, [], _ :: _, h => by simp at h
  | s, _ :: _, [], h => by simp at h

/-- Signed letter-count difference of two words. -/
def diffv (u v : W) : Int × Int × Int :=
  ((u.count 0 : Int) - v.count 0, (u.count 1 : Int) - v.count 1, (u.count 2 : Int) - v.count 2)

/-- The final state: its count difference is the total, and it is open exactly when nonzero. -/
theorem go_state : ∀ (s : St) (u v : W), u.length = v.length →
    (s.d = (0, 0, 0) → s.au = [] ∧ s.av = []) →
    (go s u v).2.d = addv s.d (diffv u v) ∧
      ((go s u v).2.d = (0, 0, 0) → (go s u v).2.au = [] ∧ (go s u v).2.av = [])
  | s, [], [], _, h0 => by
    refine ⟨?_, ?_⟩
    · simp [addv, diffv]
    · simpa using h0
  | s, a :: u, b :: v, h, h0 => by
    rw [go_cons]
    have hstep : (step s a b).2.d = addv s.d (dvec a b) ∧
        ((step s a b).2.d = (0, 0, 0) → (step s a b).2.au = [] ∧ (step s a b).2.av = []) := by
      by_cases hz : addv s.d (dvec a b) = (0, 0, 0)
      · simp [step, hz, reset]
      · simp [step, hz]
    obtain ⟨ih1, ih2⟩ := go_state (step s a b).2 u v (by simpa using h) hstep.2
    refine ⟨?_, ih2⟩
    rw [ih1, hstep.1]
    simp only [addv, dvec, diffv, dlt, List.count_cons, beq_iff_eq, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp_all <;> omega
  | s, [], _ :: _, h, _ => by simp at h
  | s, _ :: _, [], h, _ => by simp at h

theorem go_reset_bal (u v : W) (hl : u.length = v.length) (hb : bal u v = true) :
    (go reset u v).2 = reset := by
  obtain ⟨h1, h2⟩ := go_state reset u v hl (by simp [reset])
  have hd : diffv u v = (0, 0, 0) := by
    simp only [bal, Bool.and_eq_true, beq_iff_eq] at hb
    simp [diffv, hb.1.1, hb.1.2, hb.2]
  have h0 : (go reset u v).2.d = (0, 0, 0) := by rw [h1, hd]; simp [reset, addv]
  obtain ⟨ha, hb'⟩ := h2 h0
  cases e : (go reset u v).2
  simp_all [reset]

/-- **Item 2 (split-append).** A balanced aligned prefix splits off. -/
theorem split_append (u v u' v' : W) (hl : u.length = v.length) (hb : bal u v = true) :
    split (u ++ u', v ++ v') = split (u, v) ++ split (u', v') := by
  simp only [split_eq_go]
  rw [go_append reset u v u' v' hl, go_reset_bal u v hl hb]

/-- Powers of a balanced aligned pair split periodically. -/
theorem split_rpt (u v : W) (hl : u.length = v.length) (hb : bal u v = true) (n : Nat) :
    split (rpt u n, rpt v n) = rpt (split (u, v)) n := by
  simp only [split_eq_go]
  have h : go reset u v = ((go reset u v).1, reset) := Prod.ext rfl (go_reset_bal u v hl hb)
  rw [go_rpt reset u v _ hl h n]

/-! ## 3. The symbolic engine: definitions

Only `eng_sound` below carries weight. The polynomial lengths, the look-ahead and the choice
of side to rewrite are heuristics: every rewrite preserves instantiation for `k ≥ 5`. -/

mutual
def tokBeq : Tok → Tok → Bool
  | .l a, .l b => a == b
  | .r w c, .r w' c' => tokBeqL w w' && c == c'
  | _, _ => false
def tokBeqL : List Tok → List Tok → Bool
  | [], [] => true
  | t :: ts, t' :: ts' => tokBeq t t' && tokBeqL ts ts'
  | _, _ => false
end

mutual
theorem tokBeq_eq : ∀ t t' : Tok, tokBeq t t' = true → t = t'
  | .l a, .l b, h => by simp only [tokBeq, beq_iff_eq] at h; rw [h]
  | .r w c, .r w' c', h => by
    simp only [tokBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [tokBeqL_eq w w' h.1, h.2]
  | .l _, .r _ _, h => by simp [tokBeq] at h
  | .r _ _, .l _, h => by simp [tokBeq] at h
theorem tokBeqL_eq : ∀ ts ts' : List Tok, tokBeqL ts ts' = true → ts = ts'
  | [], [], _ => rfl
  | t :: ts, t' :: ts', h => by
    simp only [tokBeqL, Bool.and_eq_true] at h
    rw [tokBeq_eq t t' h.1, tokBeqL_eq ts ts' h.2]
  | [], _ :: _, h => by simp [tokBeqL] at h
  | _ :: _, [], h => by simp [tokBeqL] at h
end

/-- Polynomials in `k`, coefficients from degree 0 up (heuristics only). -/
def padd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

def pmulk (p : List Int) (c : Int) : List Int := padd (0 :: p) (p.map (c * ·))

def trim (p : List Int) : List Int :=
  match (p.reverse.dropWhile (· == 0)).reverse with
  | [] => [0]
  | q => q

mutual
def plenT : Tok → List Int
  | .l _ => [1]
  | .r w c => pmulk (trim (plenAcc [0] w)) c
def plenAcc : List Int → List Tok → List Int
  | acc, [] => acc
  | acc, t :: ts => plenAcc (padd acc (plenT t)) ts
end

/-- The length of a symbolic word, as a polynomial in `k`. -/
def plenL (w : List Tok) : List Int := trim (plenAcc [0] w)

/-- Evaluation at `k = 1000`, to order lengths. -/
def peval (p : List Int) : Int := p.foldr (fun c acc => c + 1000 * acc) 0

/-- Symbolic transducer state. -/
structure SSt where
  d : Int × Int × Int
  au : List Tok
  av : List Tok

def SSt.inst (k : Nat) (s : SSt) : St := ⟨s.d, instL k s.au, instL k s.av⟩

def sreset : SSt := ⟨(0, 0, 0), [], []⟩

def sstBeq (s t : SSt) : Bool := s.d == t.d && tokBeqL s.au t.au && tokBeqL s.av t.av

/-- Output items: a piece, a run of coincidences, or a power of a list of items. -/
inductive Item where
  | piece (S T : List Tok)
  | coins (w : List Tok)
  | prep (o : List Item) (c : Int)

mutual
def expand (k : Nat) : Item → List (W × W)
  | .piece S T => [(instL k S, instL k T)]
  | .coins w => (instL k w).map fun a => ([a], [a])
  | .prep o c => rpt (expandL k o) ((k : Int) + c).toNat
def expandL (k : Nat) : List Item → List (W × W)
  | [] => []
  | i :: is => expand k i ++ expandL k is
end

def sstep (s : SSt) (a b : Nat) : List Item × SSt :=
  if addv s.d (dvec a b) = (0, 0, 0) then ([.piece (s.au ++ [.l a]) (s.av ++ [.l b])], sreset)
  else ([], ⟨addv s.d (dvec a b), s.au ++ [.l a], s.av ++ [.l b]⟩)

/-- Unfold one copy of a leading block. -/
def unfold1 : List Tok → Option (List Tok)
  | .r w c :: X => if c < -4 then none else some (w ++ .r w (c - 1) :: X)
  | _ => none

/-- Expose the last letter of a word. -/
def peelEnd (S : List Tok) : Option (List Tok × Nat) :=
  match S.reverse with
  | .l a :: rest => some (rest.reverse, a)
  | .r [.l 1] c :: rest => if -4 ≤ c then some (rest.reverse ++ [.r [.l 1] (c - 1)], 1) else none
  | _ => none

/-- Rotate a period left through letters, last letter first. -/
def rotLoop : List Tok → List Tok → Option (List Tok)
  | [], S => some S
  | .l x :: xs, S =>
    match peelEnd S with
    | some (S1, a) => if a = x then rotLoop xs (.l x :: S1) else none
    | none => none
  | _, _ => none

def isLit : Tok → Bool
  | .l _ => true
  | .r _ _ => false

/-- Bring a block of the given period length to the front through leading letters. -/
def tryRotate (Y : List Tok) (target : List Int) : Option (List Tok) :=
  if (Y.takeWhile isLit).length = 0 ∨ 8 < (Y.takeWhile isLit).length ∨
      Y.length ≤ (Y.takeWhile isLit).length then none
  else
    match Y.drop (Y.takeWhile isLit).length with
    | .r S c :: rest =>
      if plenL S = target then
        (rotLoop (Y.take (Y.takeWhile isLit).length).reverse S).map fun S' =>
          .r S' c :: (Y.take (Y.takeWhile isLit).length ++ rest)
      else none
    | _ => none

/-- Cut a word at a given length, unfolding blocks as needed. -/
def splitAt : Nat → List Tok → List Tok → List Int → Option (List Tok × List Tok)
  | 0, _, _, _ => none
  | _ + 1, _, [], _ => none
  | f + 1, u, t :: S, z =>
    if plenL (u ++ [t]) = z then some (u ++ [t], S)
    else if peval (plenL (u ++ [t])) < peval z then splitAt f (u ++ [t]) S z
    else
      match t with
      | .l _ => none
      | .r w c => if c < -4 then none else splitAt f u (w ++ .r w (c - 1) :: S) z

/-- The first later block of the same period length, within twelve tokens. -/
def findJ (Y : List Tok) (p : List Int) : Option Nat :=
  (List.range (min 12 Y.length)).find? fun j =>
    0 < j && match Y[j]? with
      | some (.r w _) => plenL w == p
      | _ => false

/-- Cut the leading period so that its phase matches the other side's next block. -/
def tryPhase (X Y : List Tok) : Option (List Tok) :=
  match X with
  | .r R c :: X' =>
    match findJ Y (plenL R) with
    | some j =>
      if peval (plenL R) ≤ peval (plenL (Y.take j)) ∨ c < -4 then none
      else (splitAt 64 [] R (plenL (Y.take j))).map fun uv =>
        uv.1 ++ .r (uv.2 ++ uv.1) (c - 1) :: uv.2 ++ X'
    | none => none
  | _ => none

def perLen : Tok → Option (List Int)
  | .r w _ => some (plenL w)
  | .l _ => none

/-- The first defined option. -/
def orl {α : Type} : Option α → (Unit → Option α) → Option α
  | some a, _ => some a
  | none, f => f ()

theorem orl_eq_some {α : Type} {x : Option α} {f : Unit → Option α} {a : α} (h : orl x f = some a) :
    x = some a ∨ f () = some a := by
  cases x with
  | some b => left; simpa [orl] using h
  | none => right; simpa [orl] using h

/-- Rotate the other side when it starts with letters. -/
def rotA (A B : List Tok) : Option (List Tok × List Tok) :=
  match A, B with
  | ta :: _, tb :: _ =>
    if !isLit ta && isLit tb then (tryRotate B ((perLen ta).getD [])).map (A, ·) else none
  | _, _ => none

def rotB (A B : List Tok) : Option (List Tok × List Tok) :=
  match A, B with
  | ta :: _, tb :: _ =>
    if isLit ta && !isLit tb then (tryRotate A ((perLen tb).getD [])).map (·, B) else none
  | _, _ => none

/-- Cut a leading period to the phase of the other side. -/
def phaseA (A B : List Tok) : Option (List Tok × List Tok) :=
  match A, B with
  | ta :: _, tb :: _ =>
    if !isLit ta && !(!isLit tb && perLen tb == perLen ta) then
      match tryPhase A B with
      | some R => if tokBeqL R A then none else some (R, B)
      | none => none
    else none
  | _, _ => none

def phaseB (A B : List Tok) : Option (List Tok × List Tok) :=
  match A, B with
  | ta :: _, tb :: _ =>
    if !isLit tb && !(!isLit ta && perLen tb == perLen ta) then
      match tryPhase B A with
      | some R => if tokBeqL R B then none else some (A, R)
      | none => none
    else none
  | _, _ => none

/-- Unfold the longer-period block. -/
def unfoldAB (A B : List Tok) : Option (List Tok × List Tok) :=
  match A, B with
  | ta :: _, tb :: _ =>
    if !isLit ta && (isLit tb || ((perLen tb).getD []).length ≤ ((perLen ta).getD []).length) then
      (unfold1 A).map (·, B)
    else (unfold1 B).map (A, ·)
  | _, _ => none

/-- The rewrite step: rotation, phase cut, or unfolding, in this order. -/
def rewrite (A B : List Tok) : Option (List Tok × List Tok) :=
  orl (rotA A B) fun _ => orl (rotB A B) fun _ => orl (phaseA A B) fun _ =>
    orl (phaseB A B) fun _ => unfoldAB A B

/-- Run the transducer on symbolic words. -/
def eng : Nat → List Tok → List Tok → SSt → Option (List Item × SSt)
  | 0, _, _, _ => none
  | _ + 1, [], [], s => some ([], s)
  | n + 1, .l a :: A, .l b :: B, s =>
    (eng n A B (sstep s a b).2).map fun r => ((sstep s a b).1 ++ r.1, r.2)
  | n + 1, .r w c :: A, .r w' c' :: B, s =>
    if -5 ≤ min c c' ∧ (tokBeqL w w' = true ∨ plenL w = plenL w') then
      if tokBeqL w w' then
        if s.d ≠ (0, 0, 0) then
          eng n (rpt w (c - min c c').toNat ++ A) (rpt w' (c' - min c c').toNat ++ B)
            ⟨s.d, s.au ++ [.r w (min c c')], s.av ++ [.r w (min c c')]⟩
        else if s.au = [] ∧ s.av = [] then
          (eng n (rpt w (c - min c c').toNat ++ A) (rpt w' (c' - min c c').toNat ++ B) s).map
            fun r => (.coins [.r w (min c c')] :: r.1, r.2)
        else none
      else
        match eng n w w' s with
        | some (o, s1) =>
          if sstBeq s1 s then
            (eng n (rpt w (c - min c c').toNat ++ A) (rpt w' (c' - min c c').toNat ++ B) s).map
              fun r => (.prep o (min c c') :: r.1, r.2)
          else if -4 ≤ min c c' then eng n (w ++ .r w (c - 1) :: A) (w' ++ .r w' (c' - 1) :: B) s
          else none
        | none =>
          if -4 ≤ min c c' then eng n (w ++ .r w (c - 1) :: A) (w' ++ .r w' (c' - 1) :: B) s
          else none
    else
      match rewrite (.r w c :: A) (.r w' c' :: B) with
      | some (A', B') => eng n A' B' s
      | none => none
  | n + 1, A, B, s =>
    match rewrite A B with
    | some (A', B') => eng n A' B' s
    | none => none

/-! ## 4. Soundness of the engine, for every `k ≥ 5` -/

section Sound

variable (k : Nat) (hk : 5 ≤ k)
include hk

theorem inst_unfold (w : List Tok) (c : Int) (hc : -4 ≤ c) :
    inst k (.r w c) = instL k w ++ inst k (.r w (c - 1)) := by
  have e : ((k : Int) + c).toNat = ((k : Int) + (c - 1)).toNat + 1 := by omega
  rw [inst_r, inst_r, e, rpt_succ]

theorem inst_block (w : List Tok) (c m : Int) (hm : -5 ≤ m) (hmc : m ≤ c) (A : List Tok) :
    instL k (.r w c :: A) = rpt (instL k w) ((k : Int) + m).toNat ++ instL k (rpt w (c - m).toNat ++ A) := by
  have e : ((k : Int) + c).toNat = ((k : Int) + m).toNat + (c - m).toNat := by omega
  rw [instL_cons, inst_r, e, rpt_add, instL_append, instL_rpt, List.append_assoc]

omit hk in
theorem expandL_append (x y : List Item) : expandL k (x ++ y) = expandL k x ++ expandL k y := by
  induction x with
  | nil => simp [expandL]
  | cons i x ih => simp [expandL, ih]

omit hk in
theorem sstep_inst (s : SSt) (a b : Nat) :
    step (s.inst k) a b = (expandL k (sstep s a b).1, (sstep s a b).2.inst k) := by
  by_cases h : addv s.d (dvec a b) = (0, 0, 0)
  · simp [step, sstep, SSt.inst, h, sreset, reset, expandL, expand]
  · simp [step, sstep, SSt.inst, h, expandL]

omit hk in
theorem sstBeq_eq {s t : SSt} (h : sstBeq s t = true) : s = t := by
  simp only [sstBeq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨d, au, av⟩ := s
  obtain ⟨d', au', av'⟩ := t
  simp only at h1 h2 h3
  rw [h1, tokBeqL_eq _ _ h2, tokBeqL_eq _ _ h3]

theorem unfold1_sound (X X' : List Tok) (h : unfold1 X = some X') : instL k X' = instL k X := by
  match X, h with
  | .r w c :: Y, h =>
    simp only [unfold1] at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    rw [instL_cons, inst_unfold k hk w c (by omega)]
    simp

theorem peelEnd_sound (S S1 : List Tok) (a : Nat) (h : peelEnd S = some (S1, a)) :
    instL k S = instL k S1 ++ [a] := by
  have hS : S = S.reverse.reverse := (List.reverse_reverse S).symm
  unfold peelEnd at h
  split at h
  · rename_i a' rest e
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hS, e]
    simp
  · rename_i c rest e
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hS, e]
    have e2 : ((k : Int) + c).toNat = ((k : Int) + (c - 1)).toNat + 1 := by omega
    simp [inst_r, e2, rpt_succ']
  · simp at h

theorem rotLoop_sound : ∀ (xs S S' : List Tok), rotLoop xs S = some S' → ∀ n : Nat,
    instL k xs.reverse ++ rpt (instL k S) n = rpt (instL k S') n ++ instL k xs.reverse
  | [], S, S', h, n => by
    simp only [rotLoop, Option.some.injEq] at h
    subst h
    simp
  | .l x :: xs, S, S', h, n => by
    simp only [rotLoop] at h
    split at h
    · rename_i S1 a hpe
      split_ifs at h with hax
      subst hax
      have e := peelEnd_sound k hk S S1 a hpe
      have ih := rotLoop_sound xs (.l a :: S1) S' h n
      simp only [List.reverse_cons, instL_append, instL_cons, inst_l, instL_nil,
        List.append_nil] at ih ⊢
      rw [e, List.append_assoc, rpt_rot [a] (instL k S1) n, ← List.append_assoc, ih]
      simp
    · simp at h
  | .r _ _ :: _, _, _, h, _ => by simp [rotLoop] at h

theorem tryRotate_sound (Y : List Tok) (t : List Int) (Y' : List Tok) (h : tryRotate Y t = some Y') :
    instL k Y' = instL k Y := by
  unfold tryRotate at h
  split_ifs at h with h0
  split at h
  · rename_i S c rest e
    split_ifs at h with hp
    rw [Option.map_eq_some_iff] at h
    obtain ⟨S', hr, rfl⟩ := h
    have key := rotLoop_sound k hk _ S S' hr (((k : Int) + c).toNat)
    rw [List.reverse_reverse] at key
    conv_rhs => rw [← List.take_append_drop (Y.takeWhile isLit).length Y, e]
    simp only [instL_cons, instL_append, inst_r]
    rw [← List.append_assoc, ← key, List.append_assoc]
  · simp at h

theorem splitAt_sound : ∀ (f : Nat) (u S : List Tok) (z : List Int) (u' v' : List Tok),
    splitAt f u S z = some (u', v') → instL k u' ++ instL k v' = instL k u ++ instL k S
  | 0, _, _, _, _, _, h => by simp [splitAt] at h
  | _ + 1, _, [], _, _, _, h => by simp [splitAt] at h
  | f + 1, u, t :: S, z, u', v', h => by
    simp only [splitAt] at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [splitAt_sound f (u ++ [t]) S z u' v' h]
      simp
    · split at h
      · simp at h
      · rename_i w c
        split_ifs at h with hc
        rw [splitAt_sound f u (w ++ .r w (c - 1) :: S) z u' v' h, instL_cons,
          inst_unfold k hk w c (by omega)]
        simp

theorem tryPhase_sound (X Y X' : List Tok) (h : tryPhase X Y = some X') : instL k X' = instL k X := by
  unfold tryPhase at h
  split at h
  · rename_i R c X0
    split at h
    · rename_i j _
      split_ifs at h with hc
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨u, v⟩, hs, rfl⟩ := h
      have e := splitAt_sound k hk 64 [] R _ u v hs
      simp only [instL_nil, List.nil_append] at e
      have e2 : ((k : Int) + c).toNat = ((k : Int) + (c - 1)).toNat + 1 := by omega
      simp only [instL_cons, instL_append, inst_r, e2, ← e, rpt_split]
      simp
    · simp at h
  · simp at h

/-- A rewrite candidate preserves both instantiations. -/
def Sound (f : List Tok → List Tok → Option (List Tok × List Tok)) : Prop :=
  ∀ A B A' B', f A B = some (A', B') → instL k A' = instL k A ∧ instL k B' = instL k B

theorem rotA_sound : Sound k rotA := by
  intro A B A' B' h
  unfold rotA at h
  split at h
  · split_ifs at h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨Y, hY, hh⟩ := h
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    exact ⟨rfl, tryRotate_sound k hk _ _ _ hY⟩
  · simp at h

theorem rotB_sound : Sound k rotB := by
  intro A B A' B' h
  unfold rotB at h
  split at h
  · split_ifs at h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨Y, hY, hh⟩ := h
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    exact ⟨tryRotate_sound k hk _ _ _ hY, rfl⟩
  · simp at h

theorem phaseA_sound : Sound k phaseA := by
  intro A B A' B' h
  unfold phaseA at h
  split at h
  · split_ifs at h
    split at h
    · rename_i R hR
      split_ifs at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨tryPhase_sound k hk _ _ _ hR, rfl⟩
    · simp at h
  · simp at h

theorem phaseB_sound : Sound k phaseB := by
  intro A B A' B' h
  unfold phaseB at h
  split at h
  · split_ifs at h
    split at h
    · rename_i R hR
      split_ifs at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, tryPhase_sound k hk _ _ _ hR⟩
    · simp at h
  · simp at h

theorem unfoldAB_sound : Sound k unfoldAB := by
  intro A B A' B' h
  unfold unfoldAB at h
  split at h
  · split_ifs at h
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨Y, hY, hh⟩ := h
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨unfold1_sound k hk _ _ hY, rfl⟩
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨Y, hY, hh⟩ := h
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨rfl, unfold1_sound k hk _ _ hY⟩
  · simp at h

theorem rewrite_sound : Sound k rewrite := by
  intro A B A' B' h
  unfold rewrite at h
  rcases orl_eq_some h with h | h
  · exact rotA_sound k hk _ _ _ _ h
  rcases orl_eq_some h with h | h
  · exact rotB_sound k hk _ _ _ _ h
  rcases orl_eq_some h with h | h
  · exact phaseA_sound k hk _ _ _ _ h
  rcases orl_eq_some h with h | h
  · exact phaseB_sound k hk _ _ _ _ h
  · exact unfoldAB_sound k hk _ _ _ _ h

/-- **Engine soundness.** Whenever the engine succeeds, for every `k ≥ 5` the two words have
equal length and the transducer returns exactly the expanded items and the final state. -/
theorem eng_sound : ∀ (n : Nat) (A B : List Tok) (s : SSt) (o : List Item) (s' : SSt),
    eng n A B s = some (o, s') →
    (instL k A).length = (instL k B).length ∧
      go (s.inst k) (instL k A) (instL k B) = (expandL k o, s'.inst k) := by
  intro n
  induction n with
  | zero => intro A B s o s' h; simp [eng] at h
  | succ n ih =>
    intro A B s o s' h
    have hrw : ∀ A B : List Tok,
        (match rewrite A B with
          | some (A', B') => eng n A' B' s
          | none => none) = some (o, s') →
        (instL k A).length = (instL k B).length ∧
          go (s.inst k) (instL k A) (instL k B) = (expandL k o, s'.inst k) := by
      intro A B h
      split at h
      · rename_i A' B' hr
        obtain ⟨e1, e2⟩ := rewrite_sound k hk _ _ _ _ hr
        rw [← e1, ← e2]
        exact ih _ _ _ _ _ h
      · simp at h
    have hunf : ∀ (w w' A B : List Tok) (c c' : Int), -4 ≤ min c c' →
        eng n (w ++ .r w (c - 1) :: A) (w' ++ .r w' (c' - 1) :: B) s = some (o, s') →
        (instL k (.r w c :: A)).length = (instL k (.r w' c' :: B)).length ∧
          go (s.inst k) (instL k (.r w c :: A)) (instL k (.r w' c' :: B)) =
            (expandL k o, s'.inst k) := by
      intro w w' A B c c' hc h
      have e1 : instL k (.r w c :: A) = instL k (w ++ .r w (c - 1) :: A) := by
        rw [instL_cons, inst_unfold k hk w c (by omega)]; simp
      have e2 : instL k (.r w' c' :: B) = instL k (w' ++ .r w' (c' - 1) :: B) := by
        rw [instL_cons, inst_unfold k hk w' c' (by omega)]; simp
      rw [e1, e2]
      exact ih _ _ _ _ _ h
    rcases A with _ | ⟨ta, A⟩ <;> rcases B with _ | ⟨tb, B⟩
    · simp only [eng, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [expandL]
    · exact hrw _ _ (by simpa only [eng] using h)
    · exact hrw _ _ (by simpa only [eng] using h)
    rcases ta with a | ⟨w, c⟩ <;> rcases tb with b | ⟨w', c'⟩
    · simp only [eng] at h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨o1, s1⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨hl, hg⟩ := ih _ _ _ _ _ h1
      refine ⟨by simpa using hl, ?_⟩
      simp only [instL_cons, inst_l, List.singleton_append, go_cons, sstep_inst, hg, expandL_append]
    · exact hrw _ _ (by simpa only [eng] using h)
    · exact hrw _ _ (by simpa only [eng] using h)
    simp only [eng] at h
    have ipos : ∀ {α : Type} {p : Prop} [Decidable p] (x y : α), p → (if p then x else y) = x :=
      fun x y hp => by simp [hp]
    have ineg : ∀ {α : Type} {p : Prop} [Decidable p] (x y : α), ¬p → (if p then x else y) = y :=
      fun x y hp => by simp [hp]
    by_cases hC : -5 ≤ min c c' ∧ (tokBeqL w w' = true ∨ plenL w = plenL w')
    swap
    · rw [ineg _ _ hC] at h
      exact hrw _ _ h
    rw [ipos _ _ hC] at h
    have em := inst_block k hk w c (min c c') hC.1 (min_le_left _ _) A
    have em' := inst_block k hk w' c' (min c c') hC.1 (min_le_right _ _) B
    by_cases hb : tokBeqL w w' = true
    · rw [ipos _ _ hb] at h
      have hw := tokBeqL_eq _ _ hb
      subst hw
      by_cases hd : s.d ≠ (0, 0, 0)
      · -- identical blocks inside an open piece
        rw [ipos _ _ hd] at h
        obtain ⟨hl, hg⟩ := ih _ _ _ _ _ h
        rw [em, em']
        refine ⟨by rw [List.length_append, List.length_append, hl], ?_⟩
        rw [go_append _ _ _ _ _ rfl]
        have hs : s.inst k = ⟨s.d, instL k s.au, instL k s.av⟩ := rfl
        rw [hs, go_same_open s.d hd]
        have hs2 : (⟨s.d, instL k s.au ++ rpt (instL k w) ((k : Int) + min c c').toNat,
            instL k s.av ++ rpt (instL k w) ((k : Int) + min c c').toNat⟩ : St) =
            SSt.inst k ⟨s.d, s.au ++ [.r w (min c c')], s.av ++ [.r w (min c c')]⟩ := by
          simp [SSt.inst, inst_r]
        rw [hs2, hg]
        simp
      rw [ineg _ _ hd] at h
      by_cases hres : s.au = [] ∧ s.av = []
      · -- identical blocks from the reset state
        rw [ipos _ _ hres] at h
        rw [Option.map_eq_some_iff] at h
        obtain ⟨⟨o1, s1⟩, h1, h2⟩ := h
        simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        obtain ⟨hl, hg⟩ := ih _ _ _ _ _ h1
        rw [em, em']
        refine ⟨by rw [List.length_append, List.length_append, hl], ?_⟩
        rw [go_append _ _ _ _ _ rfl]
        have hs : s.inst k = reset := by
          obtain ⟨d, au, av⟩ := s
          simp only [ne_eq, not_not] at hd
          simp only at hd hres
          obtain ⟨rfl, rfl⟩ := hres
          subst hd
          rfl
        rw [hs, go_same_reset, ← hs, hg]
        simp [expandL, expand, inst_r]
      · rw [ineg _ _ hres] at h
        simp at h
    · -- periodic blocks returning the state, or unfold both
      rw [ineg _ _ hb] at h
      split at h
      · rename_i o1 s1 hsub
        by_cases hs1 : sstBeq s1 s = true
        · rw [ipos _ _ hs1] at h
          have hs1' := sstBeq_eq hs1
          subst hs1'
          rw [Option.map_eq_some_iff] at h
          obtain ⟨⟨o2, s2⟩, h1, h2⟩ := h
          simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          obtain ⟨hl1, hg1⟩ := ih _ _ _ _ _ hsub
          obtain ⟨hl, hg⟩ := ih _ _ _ _ _ h1
          rw [em, em']
          have hlr : (rpt (instL k w) ((k : Int) + min c c').toNat).length =
              (rpt (instL k w') ((k : Int) + min c c').toNat).length := by
            simp [length_rpt, hl1]
          refine ⟨by rw [List.length_append, List.length_append, hlr, hl], ?_⟩
          rw [go_append _ _ _ _ _ hlr, go_rpt _ _ _ _ hl1 hg1, hg]
          simp [expandL, expand]
        · rw [ineg _ _ hs1] at h
          by_cases hc4 : -4 ≤ min c c'
          · rw [ipos _ _ hc4] at h
            exact hunf w w' A B c c' hc4 h
          · rw [ineg _ _ hc4] at h
            simp at h
      · by_cases hc4 : -4 ≤ min c c'
        · rw [ipos _ _ hc4] at h
          exact hunf w w' A B c c' hc4 h
        · rw [ineg _ _ hc4] at h
          simp at h

end Sound

/-! ## 5. Normal form of runs of `1` -/

def popOnes : List Tok → Nat → List Tok × Nat
  | .l 1 :: rest, n => popOnes rest (n + 1)
  | rest, n => (rest, n)

/-- One step of merging, on the reversed output. -/
def normStep (acc : List Tok) (t : Tok) : List Tok :=
  match t, acc with
  | .l 1, .r [.l 1] c :: rest => if -5 ≤ c then .r [.l 1] (c + 1) :: rest else t :: acc
  | .r [.l 1] c, .l 1 :: rest =>
    if -5 ≤ c then .r [.l 1] (c + (popOnes (.l 1 :: rest) 0).2) :: (popOnes (.l 1 :: rest) 0).1
    else t :: acc
  | _, _ => t :: acc

/-- Merge letters `1` into adjacent blocks `1^(k+c)`. -/
def norm (S : List Tok) : List Tok := (S.foldl normStep []).reverse

theorem popOnes_spec : ∀ (xs : List Tok) (n : Nat), ∃ j,
    popOnes xs n = ((popOnes xs n).1, n + j) ∧ xs = List.replicate j (.l 1) ++ (popOnes xs n).1
  | .l 1 :: rest, n => by
    obtain ⟨j, h1, h2⟩ := popOnes_spec rest (n + 1)
    refine ⟨j + 1, ?_, ?_⟩
    · simp only [popOnes] at h1 ⊢; rw [h1]; simp; omega
    · simp only [popOnes]; rw [List.replicate_succ, List.cons_append, ← h2]
  | [], n => ⟨0, by simp [popOnes], by simp [popOnes]⟩
  | .l 0 :: rest, n => ⟨0, by simp [popOnes], by simp [popOnes]⟩
  | .l (a + 2) :: rest, n => ⟨0, by simp [popOnes], by simp [popOnes]⟩
  | .r w c :: rest, n => ⟨0, by simp [popOnes], by simp [popOnes]⟩

section NormSound

variable (k : Nat) (hk : 5 ≤ k)
include hk

theorem normStep_sound (acc : List Tok) (t : Tok) :
    instL k (normStep acc t).reverse = instL k acc.reverse ++ inst k t := by
  unfold normStep
  split
  · rename_i c rest
    split_ifs with hc
    · have e : ((k : Int) + (c + 1)).toNat = ((k : Int) + c).toNat + 1 := by omega
      simp [inst_r, e, rpt_succ']
    · simp
  · rename_i c rest
    split_ifs with hc
    · obtain ⟨j, h1, h2⟩ := popOnes_spec (.l 1 :: rest) 0
      rw [h1]
      conv_rhs => rw [h2]
      have e : ((k : Int) + (c + ((0 : Nat) + j : Nat))).toNat = j + ((k : Int) + c).toNat := by omega
      simp only [List.reverse_cons, instL_append, instL_cons, instL_nil, inst_r, List.append_nil,
        List.reverse_append, List.reverse_replicate, e]
      have hrep : ∀ m : Nat, instL k (List.replicate m (Tok.l 1)) = List.replicate m 1 := by
        intro m; induction m with
        | zero => simp
        | succ m ih => simp [List.replicate_succ, ih]
      rw [hrep, inst_l, rpt_single, rpt_single, List.replicate_add]
      simp
    · simp
  · simp

theorem foldl_normStep_sound : ∀ (S acc : List Tok),
    instL k (S.foldl normStep acc).reverse = instL k acc.reverse ++ instL k S
  | [], acc => by simp
  | t :: S, acc => by
    rw [List.foldl_cons, foldl_normStep_sound S (normStep acc t), normStep_sound k hk]
    simp

theorem norm_sound (S : List Tok) : instL k (norm S) = instL k S := by
  simp [norm, foldl_normStep_sound k hk S []]

end NormSound

end Psc.BetaFamilySymbolic
