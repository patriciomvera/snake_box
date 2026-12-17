import AllCrossings

namespace SnakeTwoCrossings
open SnakeCut SnakeOneCrossing SnakeCrossingCaps SnakeAllCrossings

-- Three consecutive runs with the outside runs in the same half of the cube.
structure ThreeRuns (g : Graph V) (a b c : Nat) where
  left : Fin (a+1) → V
  middle : Fin (b+1) → V
  right : Fin (c+1) → V
  leftOrdered : Ordered g left
  middleOrdered : Ordered g middle
  rightOrdered : Ordered g right
  leftOverlap : ∀ i j, left i = middle j ↔ i.val=a ∧ j.val=0
  rightOverlap : ∀ j k, middle j = right k ↔ j.val=b ∧ k.val=0
  separated : ∀ i k, left i ≠ right k ∧ ¬ g (left i) (right k)

theorem two_change_shape (s : Bool) (xs : List Bool) (h : changes s xs = 2) :
    ∃ a b c, xs = List.replicate a s ++ List.replicate (b+1) (!s) ++ List.replicate (c+1) s := by
  induction xs generalizing s with
  | nil => simp [changes] at h
  | cons x xs ih =>
    by_cases hx : s=x
    · subst x
      obtain ⟨a,b,c,shape⟩ := ih s (by simpa [changes] using h)
      exact ⟨a+1,b,c,by simp [List.replicate_succ,shape]⟩
    · have other : x = !s := by cases s <;> cases x <;> simp_all
      subst x
      have htail : changes (!s) xs = 1 := by
        have adj : s ≠ !s := by cases s <;> decide
        simp only [changes,adj,if_false] at h
        omega
      obtain ⟨b,c,shape⟩ := one_change_split (!s) xs htail
      exact ⟨0,b,c,by simp [shape,List.replicate_succ]⟩

def atRun {e : Nat} (offset len : Nat) (bound : offset+len ≤ e)
    (i : Fin (len+1)) : Fin (e+1) := ⟨offset+i.val,by omega⟩

theorem same_run {V : Type} {g : Graph V} {e len offset : Nat}
    (p : Fin (e+1) → Bool × V) (good : Ordered (productAdj g) p)
    (bound : offset+len ≤ e) (s : Bool)
    (same : ∀ i : Fin (len+1), (p (atRun offset len bound i)).1=s) :
    Ordered g (fun i : Fin (len+1) => (p (atRun offset len bound i)).2) := by
  constructor
  · intro i j eq
    have all : p (atRun offset len bound i)=p (atRun offset len bound j) :=
      Prod.ext ((same i).trans (same j).symm) eq
    have ix := congrArg (fun j : Fin (e+1) => j.val) (good.1 all)
    change offset+i.val = offset+j.val at ix
    exact Fin.ext (by omega)
  · intro i j
    have rel := good.2 (atRun offset len bound i) (atRun offset len bound j)
    rw [productAdj,same i,same j] at rel
    simp [atRun] at rel
    exact rel.trans (by omega)

theorem neighbor_runs {V : Type} {g : Graph V} {e a b offset : Nat}
    (p : Fin (e+1) → Bool × V) (good : Ordered (productAdj g) p)
    (leftBound : offset+a ≤ e) (rightBound : offset+a+1+b ≤ e)
    (s : Bool)
    (leftSide : ∀ i : Fin (a+1), (p (atRun offset a leftBound i)).1=s)
    (rightSide : ∀ j : Fin (b+1), (p (atRun (offset+a+1) b rightBound j)).1= !s)
    (i : Fin (a+1)) (j : Fin (b+1)) :
    (p (atRun offset a leftBound i)).2 = (p (atRun (offset+a+1) b rightBound j)).2 ↔
      i.val=a ∧ j.val=0 := by
  have rel := good.2 (atRun offset a leftBound i) (atRun (offset+a+1) b rightBound j)
  have diff : s ≠ !s := by cases s <;> decide
  rw [productAdj,leftSide i,rightSide j] at rel
  simp [diff, atRun] at rel
  exact rel.trans (by have hi := i.isLt; omega)

theorem apart_runs {V : Type} {g : Graph V} {e a c left right : Nat}
    (p : Fin (e+1) → Bool × V) (good : Ordered (productAdj g) p)
    (lb : left+a ≤ e) (rb : right+c ≤ e) (gap : left+a+1 < right)
    (s : Bool)
    (sameL : ∀ i : Fin (a+1), (p (atRun left a lb i)).1=s)
    (sameR : ∀ k : Fin (c+1), (p (atRun right c rb k)).1=s)
    (i : Fin (a+1)) (k : Fin (c+1)) :
    (p (atRun left a lb i)).2 ≠ (p (atRun right c rb k)).2 ∧
      ¬ g (p (atRun left a lb i)).2 (p (atRun right c rb k)).2 := by
  have hi := i.isLt
  constructor
  · intro h
    have both : p (atRun left a lb i) = p (atRun right c rb k) :=
      Prod.ext ((sameL i).trans (sameR k).symm) h
    have eq := congrArg (fun j : Fin (e+1) => j.val) (good.1 both)
    change left+i.val = right+k.val at eq
    omega
  · intro h
    have edge : productAdj g (p (atRun left a lb i)) (p (atRun right c rb k)) := by
      rw [productAdj,sameL i,sameR k]
      exact Or.inl ⟨rfl,h⟩
    have v := (good.2 _ _).mp edge
    change left+i.val+1=right+k.val ∨ right+k.val+1=left+i.val at v
    omega

theorem get_side {V : Type} {e : Nat} (p : Fin (e+1) → Bool × V)
    (u : Fin (e+1)) (j : Nat) (hj : j+1=u.val)
    {b : Bool} (lookup : (sideSequence p)[j]? = some b) : (p u).1=b := by
  have h : j<e := by have := u.isLt; omega
  rw [sideSequence,List.getElem?_ofFn,dif_pos h] at lookup
  have eq : (⟨j+1,by omega⟩ : Fin (e+1)) = u := Fin.ext hj
  rw [eq] at lookup
  exact Option.some.inj lookup

theorem split_two {V : Type} {g : Graph V} {e : Nat}
    (p : Fin (e+1) → Bool × V) (good : Ordered (productAdj g) p)
    (two : changes (p 0).1 (sideSequence p) = 2) :
    ∃ a b c : Nat, e=a+b+c+2 ∧ Nonempty (ThreeRuns g a b c) := by
  let side := (p 0).1
  obtain ⟨a,b,c,shape⟩ := two_change_shape side (sideSequence p) two
  have count := congrArg List.length shape
  simp only [sideSequence,List.length_ofFn,List.length_append,List.length_replicate] at count
  have lb : 0+a ≤ e := by omega
  have mb : 0+a+1+b ≤ e := by omega
  have rb : (0+a+1)+b+1+c ≤ e := by omega
  let l := fun i => (p (atRun 0 a lb i)).2
  let m := fun j => (p (atRun (0+a+1) b mb j)).2
  let r := fun k => (p (atRun ((0+a+1)+b+1) c rb k)).2
  have leftSide (i : Fin (a+1)) : (p (atRun 0 a lb i)).1=side := by
    cases h : i.val with
    | zero =>
      have eq : atRun 0 a lb i = 0 := Fin.ext (by simp [atRun,h])
      simp [eq,side]
    | succ j =>
      have small : j<a := by have := i.isLt; omega
      apply get_side p _ j (by simp [atRun,h])
      rw [shape,List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left (by simp; omega),List.getElem?_replicate,if_pos small]
  have middleSide (j : Fin (b+1)) : (p (atRun (0+a+1) b mb j)).1= !side := by
    apply get_side p _ (a+j.val) (by simp [atRun]; omega)
    have small : a+j.val < a+(b+1) := by have := j.isLt; omega
    rw [shape,List.getElem?_append_left (by simpa using small),
      List.getElem?_append_right (by simp),List.length_replicate]
    have eq : a+j.val-a=j.val := by omega
    rw [eq,List.getElem?_replicate,if_pos j.isLt]
  have rightSide (k : Fin (c+1)) :
      (p (atRun ((0+a+1)+b+1) c rb k)).1=side := by
    apply get_side p _ (a+(b+1)+k.val) (by simp [atRun]; omega)
    rw [shape,List.getElem?_append_right (by simp),List.length_append,
      List.length_replicate,List.length_replicate]
    have eq : a+(b+1)+k.val-(a+(b+1))=k.val := by omega
    rw [eq,List.getElem?_replicate,if_pos k.isLt]
  have rm (k : Fin (c+1)) :
      (p (atRun ((0+a+1)+b+1) c rb k)).1= !(!side) := by rw [rightSide k, Bool.not_not]
  refine ⟨a,b,c,by omega,⟨⟨l,m,r,same_run p good lb side leftSide,
    same_run p good mb (!side) middleSide,same_run p good rb side rightSide,
    neighbor_runs p good lb mb side leftSide middleSide,
    neighbor_runs p good mb rb (!side) middleSide rm,
    apart_runs p good lb rb (by omega) side leftSide rightSide⟩⟩⟩

theorem cube_three_runs {axis : Fin 7} {w : Fin 52 → Word 7}
    (good : Ordered (@wordAdj 7) w) (two : count axis w = 2) :
    ∃ a b c : Nat, a+b+c=49 ∧ Nonempty (ThreeRuns (@wordAdj 6) a b c) := by
  let p : Fin 52 → Bool × Word 6 := fun i => splitWord (swapWord axis (w i))
  have order : Ordered (productAdj (@wordAdj 6)) p := by
    constructor
    · intro i j eq
      apply good.1
      have e := congrArg (@joinWord 6) eq
      simp only [p,join_split] at e
      simpa only [swapWord_invol] using congrArg (swapWord axis) e
    · intro i j
      exact (arbitrary_cut_adj axis (w i) (w j)).symm.trans (good.2 i j)
  obtain ⟨a,b,c,len,t⟩ := split_two p order two
  exact ⟨a,b,c,by omega,t⟩

theorem middle_bounds {a b c : Nat} (t : ThreeRuns (@wordAdj 6) a b c)
    (cap : CapSix) : 2 ≤ b ∧ b ≤ 26 := by
  let lEnd : Fin (a+1) := ⟨a,by omega⟩
  let mEnd : Fin (b+1) := ⟨b,by omega⟩
  have left := (t.leftOverlap lEnd 0).mpr ⟨rfl,rfl⟩
  have right := (t.rightOverlap mEnd 0).mpr ⟨rfl,rfl⟩
  have equalEnd := (t.separated lEnd 0).1
  have noEdge := (t.separated lEnd 0).2
  refine ⟨?_,cap b t.middle t.middleOrdered⟩
  by_cases zero : b=0
  · have eq : (0 : Fin (b+1)) = mEnd := Fin.ext (by simp [mEnd,zero])
    exact False.elim (equalEnd (left.trans ((congrArg t.middle eq).trans right)))
  · by_cases one : b=1
    · have adj := (t.middleOrdered.2 0 mEnd).mpr (Or.inl (by simp [mEnd,one]))
      rw [←left,right] at adj
      exact False.elim (noEdge adj)
    · omega

-- Reversal lets the certified search name the shorter outer arm first.
def reverse_three {V : Type} {g : Graph V} (sym : Undirected g)
    {a b c : Nat} (t : ThreeRuns g a b c) : ThreeRuns g c b a := by
  refine ⟨fun i => t.right i.rev,fun j => t.middle j.rev,fun k => t.left k.rev,
    reverse_ordered t.rightOrdered,reverse_ordered t.middleOrdered,
    reverse_ordered t.leftOrdered,?_,?_,?_⟩
  · intro i j
    rw [eq_comm,t.rightOverlap]
    have hi := i.isLt
    have hj := j.isLt
    simp only [Fin.val_rev]
    omega
  · intro j k
    rw [eq_comm,t.leftOverlap]
    have hj := j.isLt
    have hk := k.isLt
    simp only [Fin.val_rev]
    omega
  · intro i k
    exact ⟨fun e => (t.separated k.rev i.rev).1 e.symm,
      fun e => (t.separated k.rev i.rev).2 (sym e)⟩

theorem needs_only_short_left
    (cap : CapSix)
    (reject : ∀ a b c, a+b+c=49 → a≤c → (2 ≤ b ∧ b ≤ 26) →
      a≤26 → c≤26 → ¬ Nonempty (ThreeRuns (@wordAdj 6) a b c)) :
    ¬ CaseWitness 2 := by
  rintro ⟨axis,w,valid,two⟩
  obtain ⟨a,b,c,sum,⟨t⟩⟩ := cube_three_runs valid two
  have left := cap a t.left t.leftOrdered
  have right := cap c t.right t.rightOrdered
  have center := middle_bounds t cap
  by_cases h : a≤c
  · exact reject a b c sum h center left right ⟨t⟩
  · exact reject c b a (by omega) (by omega) center right left ⟨reverse_three (wordAdj_sym 6) t⟩

#print axioms two_change_shape
#print axioms same_run
#print axioms neighbor_runs
#print axioms apart_runs
#print axioms split_two
#print axioms cube_three_runs
#print axioms middle_bounds
#print axioms reverse_three
#print axioms needs_only_short_left
end SnakeTwoCrossings
