import C4StackSeparation

namespace Psc.C4IntervalWords
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst Psc.PeriodicPartnerRealization
variable {S : LengthSubst (Fin 3)}

/-- A literal interval word, read from a tile-start vertex to a tile-start
vertex, with every placed tile present in the actual tiling. -/
def Reads (T : S.Hull) (a b : ℝ) (w : List (Fin 3)) : Prop :=
  a + (w.map S.ℓ).sum = b ∧ ∀ p ∈ S.place w a, p ∈ T.1

/-- Every bounded interval between two actual vertices has a word. The
recursion decreases a bound on its length in units of the shortest tile. -/
theorem reads_exists_bounded (T : S.Hull) (n : ℕ) (a b : ℝ)
    (hab : a ≤ b) (hbound : b-a ≤ (n:ℝ)*minLen S)
    (ha : ∃ c, (c,a) ∈ T.1) (hb : ∃ c, (c,b) ∈ T.1) :
    ∃ w : List (Fin 3), Reads T a b w ∧ w.length ≤ n := by
  induction n generalizing a with
  | zero =>
    have he : a = b := by simp at hbound; linarith
    subst b
    exact ⟨[],by simp [Reads,place],by simp⟩
  | succ n ih =>
    by_cases he : a = b
    · subst b
      exact ⟨[],by simp [Reads,place],by simp⟩
    have hlt : a < b := lt_of_le_of_ne hab he
    obtain ⟨c,hc⟩ := ha
    obtain ⟨d,hd⟩ := hb
    let a' := a + S.ℓ c
    have hle : a' ≤ b := by
      by_contra! hh
      have hp : b ∈ S.supp (c,a) := ⟨hlt.le,hh⟩
      have hq : b ∈ S.supp (d,b) := ⟨le_rfl,by linarith [S.ℓ_pos d]⟩
      have heq := (T.2.1 b).unique ⟨hc,hp⟩ ⟨hd,hq⟩
      exact he (congrArg Prod.snd heq)
    have hstart : ∃ k, (k,a') ∈ T.1 := by
      let q := tileAt T a'
      have hq : q.2 = a' := tileAt_next hc
      refine ⟨q.1,?_⟩
      rw [← hq]
      exact (tileAt_spec T a').1
    have hnb : b-a' ≤ (n:ℝ)*minLen S := by
      dsimp [a']
      rw [Nat.cast_succ,add_mul,one_mul] at hbound
      linarith [minLen_le (S := S) c]
    obtain ⟨w,hw,hn⟩ := ih a' hle hnb hstart
    refine ⟨c::w,⟨?_,?_⟩,by simpa using Nat.succ_le_succ hn⟩
    · simp only [List.map_cons,List.sum_cons]
      dsimp [Reads,a'] at hw
      linarith [hw.1]
    · intro p hp
      simp only [place,List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hc
      · exact hw.2 p hp

theorem reads_exists (T : S.Hull) (a b : ℝ) (hab : a ≤ b)
    (ha : ∃ c, (c,a) ∈ T.1) (hb : ∃ c, (c,b) ∈ T.1) :
    ∃ w, Reads T a b w := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/minLen S)
  obtain ⟨w,hw,_⟩ := reads_exists_bounded T n a b hab
    ((div_lt_iff₀ minLen_pos).mp hn).le ha hb
  exact ⟨w,hw⟩

/-- If two tilings read the same literal word, every tile meeting the
open interval is shared. No endpoint label is silently extended past b. -/
theorem agree_of_same_word {T U : S.Hull} {a b : ℝ} {w : List (Fin 3)}
    (hT : Reads T a b w) (hU : Reads U a b w) :
    S.AgreeOn (Ioo a b) T.1 U.1 := by
  intro p ⟨z,hzp,hz⟩
  have hz' : z ∈ Ico a (a+(w.map S.ℓ).sum) :=
    ⟨hz.1.le,hT.1.symm ▸ hz.2⟩
  obtain ⟨q,hq,hzq⟩ := S.place_cover hz'
  have ht := hT.2 q hq
  have hu := hU.2 q hq
  constructor
  · intro hp
    exact (T.2.1 z).unique ⟨ht,hzq⟩ ⟨hp,hzp⟩ ▸ hu
  · intro hp
    exact (U.2.1 z).unique ⟨hu,hzq⟩ ⟨hp,hzp⟩ ▸ ht

/-- The same-stack graph construction may now supply equality of actual
words rather than an assumed equality of geometric intervals. -/
theorem interval_rigid_of_word_rigid {T U : S.Hull}
    (hword : ∀ a b : ℝ, a < b → ∀ u v, Reads T a b u → Reads U a b v → u = v) :
    Psc.C4StackSeparation.IntervalRigid S T U := by
  intro a b hab haT haU hbT hbU
  obtain ⟨u,hu⟩ := reads_exists T a b hab.le haT hbT
  obtain ⟨v,hv⟩ := reads_exists U a b hab.le haU hbU
  rw [← hword a b hab u v hu hv] at hv
  exact agree_of_same_word hu hv

end Psc.C4IntervalWords
