/- Exact occurrence-level seam charging.
   A balanced ordered block in a large aligned partition is contained
   in a parent piece on BOTH tracks once there are more blocks than
   parent boundaries. Duplicate labels never identify occurrences. -/
import C4FinalPeriodicFork
import Mathlib.Data.List.Infix

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Psc.C4PartitionSeams
open Function Set

variable {A : Type*}

/-- Prefix length of a literal ordered partition. -/
def cut (xs : List (List A)) (i : ℕ) : ℕ := (xs.take i).flatten.length

theorem cut_end (xs : List (List A)) : cut xs xs.length = xs.flatten.length := by simp [cut]

theorem cut_mono (xs : List (List A)) : Monotone (cut xs) := by
  intro i j hij
  exact (List.take_prefix_take_left (l:=xs) hij).flatten.length_le

theorem cut_succ (xs : List (List A)) {i : ℕ} (hi : i<xs.length) :
    cut xs (i+1)=cut xs i+xs[i].length := by
  unfold cut
  rw [List.take_succ_eq_append_getElem hi,List.flatten_append,List.flatten_singleton,List.length_append]

/-- Reading between consecutive cuts gives exactly that occurrence. -/
theorem slice_block (xs : List (List A)) {i : ℕ} (hi : i<xs.length) :
    ((xs.flatten.drop (cut xs i)).take (cut xs (i+1)-cut xs i))=xs[i] := by
  rw [cut_succ xs hi,Nat.add_sub_cancel_left]
  have he : xs.flatten=(xs.take i).flatten++(xs.drop i).flatten := by
    rw [← List.flatten_append,List.take_append_drop]
  have hd : xs.flatten.drop (cut xs i)=(xs.drop i).flatten := by
    change xs.flatten.drop ((xs.take i).flatten.length) = _
    conv_lhs => rw [he]
    exact List.drop_append_length
  have hs : (xs.drop i).flatten=xs[i]++(xs.drop (i+1)).flatten := by
    rw [List.drop_eq_getElem_cons hi,List.flatten_cons]
  rw [hd,hs,List.take_append_length]

/-- If no partition seam lies strictly inside a nonempty slice, the
slice belongs to one literal parent piece. Empty parents are harmless. -/
theorem slice_in_piece (ys : List (List A)) (a b : ℕ)
    (ha : a<b) (hb : b≤ys.flatten.length)
    (hseams : ∀ j : ℕ,j≤ys.length → ¬(a<cut ys j ∧ cut ys j<b)) :
    ∃ y∈ys, ((ys.flatten.drop a).take (b-a)) <:+: y := by
  induction ys generalizing a b with
  | nil => simp at hb; omega
  | cons y ys ih =>
    have hs : ¬(a<y.length ∧ y.length<b) := by
      simpa [cut] using hseams 1 (by simp)
    by_cases hleft : a<y.length
    · have hb' : b≤y.length := by omega
      refine ⟨y,by simp,?_⟩
      rw [List.flatten_cons,List.drop_append_of_le_length hleft.le,
        List.take_append_of_le_length (by simp [List.length_drop];omega)]
      exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
    · have hy : y.length≤a := by omega
      have hb' : b-y.length≤ys.flatten.length := by
        rw [List.flatten_cons,List.length_append] at hb
        omega
      have htail : ∀ j : ℕ,j≤ys.length →
          ¬(a-y.length<cut ys j ∧ cut ys j<b-y.length) := by
        intro j hj he
        have h := hseams (j+1) (by simpa using Nat.succ_le_succ hj)
        apply h
        have hcut : cut (y::ys) (j+1)=y.length+cut ys j := by simp [cut]
        rw [hcut]
        omega
      obtain ⟨z,hz,hzin⟩ := ih (a-y.length) (b-y.length) (by omega) hb' htail
      refine ⟨z,List.mem_cons_of_mem _ hz,?_⟩
      have he : (b-y.length)-(a-y.length)=b-a := by omega
      rw [he] at hzin
      rw [List.flatten_cons,List.drop_append,List.drop_of_length_le hy,List.nil_append]
      exact hzin

/-- A bad nonempty block must straddle an actual parent seam. -/
theorem bad_piece_seam (xs ys : List (List A)) (hflat : xs.flatten=ys.flatten)
    (i : ℕ) (hi : i<xs.length) (hne : 0<xs[i].length)
    (hbad : ¬∃ y∈ys, xs[i] <:+: y) :
    ∃ j : Fin (ys.length+1), cut xs i<cut ys j.val ∧ cut ys j.val<cut xs (i+1) := by
  have ha : cut xs i<cut xs (i+1) := by rw [cut_succ xs hi];omega
  have hb : cut xs (i+1)≤ys.flatten.length := by
    rw [← hflat,← cut_end xs]
    exact cut_mono xs (by omega)
  by_contra hn
  have hs : ∀ j : ℕ,j≤ys.length →
      ¬(cut xs i<cut ys j ∧ cut ys j<cut xs (i+1)) := by
    intro j hj h
    exact hn ⟨⟨j,by omega⟩,h⟩
  obtain ⟨y,hy,hword⟩ := slice_in_piece ys (cut xs i) (cut xs (i+1)) ha hb hs
  rw [← hflat,slice_block xs hi] at hword
  exact hbad ⟨y,hy,hword⟩

variable {B : Type*}

/-- Two aligned balanced partitions have a common good block. If
every block were bad on at least one track, choose a seam in its
strict interior on a bad track. This is injective on block
OCCURRENCES, not on their possibly repeated state labels. -/
theorem exists_two_good (cs : List B) (u v : B→List A) (ys zs : List (List A))
    (ht : (cs.map u).flatten=ys.flatten) (hb : (cs.map v).flatten=zs.flatten)
    (hbal : ∀ c,(u c).length=(v c).length)
    (hpos : ∀ c,0<(u c).length)
    (hbig : ys.length+zs.length+2<cs.length) :
    ∃ c∈cs,(∃ y∈ys,u c <:+: y) ∧ (∃ z∈zs,v c <:+: z) := by
  classical
  by_contra hn
  let L := cs.map u
  let R := cs.map v
  have hcut (j : ℕ) : cut L j=cut R j := by
    simp only [L,R,cut,← List.map_take,List.length_flatten,List.map_map]
    rw [show List.length ∘ u=List.length ∘ v from funext hbal]
  let seamPos : Sum (Fin (ys.length+1)) (Fin (zs.length+1))→ℕ :=
    Sum.elim (fun j=>cut ys j.val) (fun j=>cut zs j.val)
  have hchoose (i : Fin cs.length) :
      ∃ j,cut L i.val<seamPos j ∧ seamPos j<cut L (i.val+1) := by
    let c := cs[i.val]
    have hiL : i.val<L.length := by simpa only [L,List.length_map] using i.isLt
    have hiR : i.val<R.length := by simpa only [R,List.length_map] using i.isLt
    have heL : L[i.val]=u c := by simp [L,c]
    have heR : R[i.val]=v c := by simp [R,c]
    by_cases htop : ∃ y∈ys,u c <:+: y
    · have hbottom : ¬∃ z∈zs,v c <:+: z :=
        fun hgood=>hn ⟨c,List.getElem_mem i.isLt,htop,hgood⟩
      have hne : 0<R[i.val].length := by rw [heR,← hbal c];exact hpos c
      obtain ⟨j,hj⟩ := bad_piece_seam R zs hb i.val hiR hne
        (by rwa [heR])
      exact ⟨Sum.inr j,by simpa only [seamPos,Sum.elim_inr,hcut] using hj⟩
    · have hne : 0<L[i.val].length := by rw [heL];exact hpos c
      obtain ⟨j,hj⟩ := bad_piece_seam L ys ht i.val hiL hne
        (by rwa [heL])
      exact ⟨Sum.inl j,hj⟩
  choose f hf using hchoose
  have hinj : Injective f := by
    intro i j he
    by_contra hne
    have heq : seamPos (f i)=seamPos (f j) := congrArg seamPos he
    have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
    by_cases hij : i.val < j.val
    · have hle' : i.val + 1 ≤ j.val := by omega
      have hle := cut_mono L hle'
      have hi := hf i
      have hj := hf j
      omega
    · have hle' : j.val + 1 ≤ i.val := by omega
      have hle := cut_mono L hle'
      have hi := hf i
      have hj := hf j
      omega
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin,Fintype.card_sum] at hc
  omega

/-! Exact controls: agreement of the flattened word does not make
an occurrence legal within an individual parent; a boundary-touching
slice is not a strictly interior seam. -/
theorem crossing_control :
    ([[0,1]] : List (List ℕ)).flatten = ([[0],[1]] : List (List ℕ)).flatten ∧
      ¬∃ y∈([[0],[1]] : List (List ℕ)), ([0,1] : List ℕ) <:+: y := by
  refine ⟨rfl,?_⟩
  rintro ⟨y,hy,hin⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl <;> have he := hin.length_le <;> simp at he

theorem boundary_touch_control :
    (∃ y∈([[0],[1]] : List (List ℕ)), ([0] : List ℕ) <:+: y) ∧
      ¬(cut ([[0],[1]] : List (List ℕ)) 0 < cut ([[0],[1]] : List (List ℕ)) 1 ∧
        cut ([[0],[1]] : List (List ℕ)) 1 < cut ([[0],[1]] : List (List ℕ)) 1) := by
  refine ⟨⟨[0],by simp,List.infix_refl _⟩,?_⟩
  exact fun h=> (Nat.lt_irrefl _ h.2)

end Psc.C4PartitionSeams
