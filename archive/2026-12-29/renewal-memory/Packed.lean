import Memory
namespace Renewal64.Memory

/-- A concrete qword array. Slot zero is reserved. The three image headers
    and the state pairs precede a single dense letter region. -/
def headers : Nat → List Word → List Nat
  | _, [] => []
  | b, w::ws => (8*b)::w.length::w.length::headers (b+w.length) ws

theorem header_count (b : Nat) (ws : List Word) :
    (headers b ws).length = 3*ws.length := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih => simp [headers,ih]; omega

theorem split_headers (b : Nat) (xs ys : List Word) :
    headers b (xs++ys) = headers b xs ++ headers (b+xs.flatten.length) ys := by
  induction xs generalizing b with
  | nil => simp [headers]
  | cons w xs ih => simp [headers,ih,Nat.add_assoc]

def storage (ws : List Word) :=
  0 :: (headers (1+3*ws.length) ws ++ ws.flatten.map Fin.val)

def asHeap (a : Array Nat) : Heap := fun p =>
  if p = 0 ∨ p%8 ≠ 0 then none else a[p/8]?

theorem qword (a : List Nat) (j : Nat) :
    asHeap a.toArray (8*(1+j)) = a[1+j]? := by
  simp [asHeap,show 8*(1+j)/8 = 1+j by omega]; omega

def LayoutFits (ws : List Word) := 8*(1+3*ws.length+ws.flatten.length) < 2^64

theorem slot (xs ys : List Word) (w : Word) (fit : LayoutFits (xs++w::ys)) :
    let μ := asHeap (storage (xs++w::ys)).toArray
    ∃ h, HeaderAt μ (8+xs.length*24) h ∧ Vector μ h w := by
  let b := 1+3*(xs++w::ys).length
  let data := b+xs.flatten.length
  have space : 8*data+w.length*8 < 2^64 := by
    unfold LayoutFits at fit
    simp only [List.flatten_append,List.flatten_cons,List.length_append,List.length_cons] at fit
    simp only [data,b,List.length_append,List.length_cons]
    omega
  refine ⟨⟨8*data,w.length,w.length⟩,?_,⟨⟨by simp,by decide,Nat.le_refl _,
    by dsimp; omega,by dsimp; omega⟩,rfl,?_⟩⟩
  · have e := split_headers b xs (w::ys)
    have f : (headers b xs).length = 3*xs.length := header_count _ _
    change HeaderAt (asHeap (0 :: (headers b (xs++w::ys) ++ _)).toArray) _ _
    rw [e,headers,List.append_assoc]
    constructor
    · rw [show 8+xs.length*24 = 8*(1+3*xs.length) by omega,qword,Nat.add_comm 1,
        List.getElem?_cons_succ,List.getElem?_append_right (Nat.le_of_eq f),f,Nat.sub_self]
      rfl
    · rw [show 8+xs.length*24+8 = 8*(1+(3*xs.length+1)) by omega,qword,Nat.add_comm 1,
        List.getElem?_cons_succ,List.getElem?_append_right (by omega),f,Nat.add_sub_cancel_left]
      rfl
    · rw [show 8+xs.length*24+16 = 8*(1+(3*xs.length+2)) by omega,qword,Nat.add_comm 1,
        List.getElem?_cons_succ,List.getElem?_append_right (by omega),f,Nat.add_sub_cancel_left]
      rfl
  · intro j hj
    have f := header_count b (xs++w::ys)
    have e : 8*data+j*8 = 8*(1+(3*(xs++w::ys).length+(xs.flatten.length+j))) := by
      unfold data b
      omega
    change asHeap (0 :: (headers b (xs++w::ys) ++ _)).toArray (8*data+j*8) = _
    rw [e,qword,Nat.add_comm 1,List.getElem?_cons_succ,List.getElem?_append_right (by omega),
      f,Nat.add_sub_cancel_left,List.getElem?_map,List.flatten_append,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.flatten_cons,
      List.getElem?_append_left hj,List.getElem?_eq_getElem hj]
    rfl

def tracks (ps : List State) := ps.flatMap fun p => [p.1,p.2]
def fields (s : Sigma) (ps : List State) : List Word := [s 0,s 1,s 2] ++ tracks ps
def packed (s : Sigma) (ps : List State) := asHeap (storage (fields s ps)).toArray
def tableHeader : Header := ⟨8,3,3⟩
def graphHeader (n : Nat) : Header := ⟨80,n,n⟩

theorem track_count (ps : List State) : (tracks ps).length = 2*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (p.1::p.2::tracks ps).length = 2*(ps.length+1)
    simp [ih]; omega

theorem packed_table (s : Sigma) (ps : List State) (fit : LayoutFits (fields s ps)) :
    Table (packed s ps) tableHeader s := by
  refine ⟨⟨rfl,rfl,Nat.le_refl _,by decide,by decide⟩,rfl,?_⟩
  intro a
  have h : a = 0 ∨ a = 1 ∨ a = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) a
  rcases h with rfl|rfl|rfl
  · exact slot [] (s 1::s 2::tracks ps) (s 0) fit
  · exact slot [s 0] (s 2::tracks ps) (s 1) fit
  · exact slot [s 0,s 1] (tracks ps) (s 2) fit

theorem packed_graph (s : Sigma) (ps : List State) (fit : LayoutFits (fields s ps)) :
    Graph (packed s ps) (graphHeader ps.length) ps := by
  have size : 80+ps.length*48 < 2^64 := by
    unfold LayoutFits fields at fit
    simp only [List.length_append,track_count,List.length_cons,List.length_nil] at fit
    omega
  refine ⟨⟨by simp [graphHeader],by decide,Nat.le_refl _,by dsimp [graphHeader]; omega,
    by dsimp [graphHeader]; omega⟩,rfl,?_⟩
  intro j hj
  let pre := fields s (ps.take j)
  let post := tracks (ps.drop (j+1))
  have count : pre.length = 3+2*j := by
    simp [pre,fields,track_count,Nat.min_eq_left (Nat.le_of_lt hj)]; omega
  have parts : fields s ps = pre ++ ps[j].1::ps[j].2::post := by
    have h := List.take_append_drop j ps
    rw [List.drop_eq_getElem_cons hj] at h
    have e := congrArg tracks h
    simp only [tracks,List.flatMap_append,List.flatMap_cons] at e
    unfold fields pre post tracks
    rw [← e]
    simp [fields,tracks]
  have parts' : fields s ps = (pre++[ps[j].1]) ++ ps[j].2::post := by
    rw [parts]; simp
  have a := slot pre (ps[j].2::post) ps[j].1 (parts ▸ fit)
  have b := slot (pre++[ps[j].1]) post ps[j].2 (parts' ▸ fit)
  rw [← parts,show 8+pre.length*24 = 80+j*48 by omega] at a
  rw [← parts',show 8+(pre++[ps[j].1]).length*24 = 80+j*48+24 by
    rw [List.length_append,List.length_singleton]; omega] at b
  obtain ⟨u,hu,tu⟩ := a
  obtain ⟨v,hv,tv⟩ := b
  exact ⟨u,v,hu,hv,tu,tv⟩

end Renewal64.Memory
#print axioms Renewal64.Memory.header_count
#print axioms Renewal64.Memory.split_headers
#print axioms Renewal64.Memory.qword
#print axioms Renewal64.Memory.slot
#print axioms Renewal64.Memory.track_count
#print axioms Renewal64.Memory.packed_table
#print axioms Renewal64.Memory.packed_graph
