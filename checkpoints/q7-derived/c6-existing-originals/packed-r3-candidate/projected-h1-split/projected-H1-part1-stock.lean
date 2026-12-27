import Lean

/- Direct consequences of the no-triangle fork hypotheses at five and
   six crossings. The final theorems specialize their fourth-port tests.
   No private replay modules or assumed exclusions. -/

namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega

end Wedge

namespace Wedge

set_option maxHeartbeats 1000000 in
theorem six (a : Nat) (ha : a < 64) : cube.countP (adjacent a) = 6 := by
  have uniform : ∀ x : Fin 64, cube.countP (adjacent x.val) = 6 := by decide
  exact uniform ⟨a,ha⟩

-- Translate by a. Only the nonzero displacement of the two centers matters.
theorem two (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    cube.countP (fun x => adjacent a x && adjacent b x) ≤ 2 := by
  let axes : List Nat := [1,2,4,8,16,32]
  have small : ∀ d : Fin 64, d.val ≠ 0 → (axes.filter (adjacent d.val)).length ≤ 2 := by
    decide
  have nz : b ^^^ a ≠ 0 := by
    intro h
    apply ab
    have t := congrArg (fun z => b ^^^ z) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using t
  have lt : b ^^^ a < 64 := Nat.xor_lt_two_pow (n := 6) hb ha
  rw [List.countP_eq_length_filter]
  let candidates := (axes.filter (adjacent (b ^^^ a))).map (fun i => a ^^^ i)
  have bound : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    exact small ⟨_,lt⟩ nz
  refine Nat.le_trans ((List.nodup_range.sublist List.filter_sublist).length_le_of_subset ?_) bound
  intro x h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  refine List.mem_map.mpr ⟨a ^^^ x,List.mem_filter.mpr ⟨List.contains_iff_mem.mp h₁,?_⟩,?_⟩
  · rw [adjacent,Nat.xor_assoc,← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]
    exact h₂
  · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem triple (d : List Nat) (nd : d.Nodup) (sz : 5 ≤ d.length) (c : Nat → Bool) :
    ∃ a b z, a ∈ d ∧ b ∈ d ∧ z ∈ d ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c a = c z := by
  have split (xs : List Nat) :
      (xs.filter c).length + (xs.filter (fun x => !c x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : c x <;> simp [h] <;> omega
  have large : ∃ t : Bool, 3 ≤ (d.filter (fun x => c x == t)).length := by
    by_cases h : 3 ≤ (d.filter c).length
    · exact ⟨true, by simpa using h⟩
    · have h' : 3 ≤ (d.filter (fun x => !c x)).length := by
        have := split d
        omega
      exact ⟨false, by simpa using h'⟩
  obtain ⟨t,ht⟩ := large
  have hn : (d.filter (fun x => c x == t)).Nodup := nd.filter (fun x => c x == t)
  have hm (a : Nat) (h : a ∈ d.filter (fun x => c x == t)) : a ∈ d ∧ c a = t :=
    ⟨(List.mem_filter.mp h).1, eq_of_beq (List.mem_filter.mp h).2⟩
  generalize d.filter (fun x => c x == t) = xs at ht hn hm
  revert ht hn hm
  match xs with
  | a :: b :: z :: _ =>
    intro _ hn hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hz := hm z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, z, ha.1, hb.1, hz.1, hn.1.1, hn.1.2.1, hn.2.1.1,
      ha.2.trans hb.2.symm, ha.2.trans hz.2.symm⟩
  | [] | [_] | [_, _] => simp


def overlap (a b : Nat) := cube.countP (fun x => adjacent a x && adjacent b x)

-- The first two terms of inclusion-exclusion suffice, even if a column
-- neighbors all three ports.
theorem coverBound (a b c : Nat) :
    cube.countP (adjacent a) + cube.countP (adjacent b) + cube.countP (adjacent c) ≤
    cube.countP (near [a,b,c]) + overlap a b + overlap a c + overlap b c := by
  unfold overlap
  generalize cube = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq : near [a,b,c] x = (adjacent a x || adjacent b x || adjacent c x) := by
      simp [near,Bool.or_assoc]
    simp only [List.countP_cons,eq]
    cases adjacent a x <;> cases adjacent b x <;> cases adjacent c x <;> simp <;> omega

theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩


end Wedge
namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

theorem Carries.port {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {k n : Nat}
    {w d : List Nat} (h : Carries s q n) (lt : n < 64)
    (sh : Sheet (fun i => (s i,q i)) k w d) : n ∈ d := by
  obtain ⟨i,j,ne,u,v⟩ := h
  have tab : ∀ x : Fin 64, pack (fun h : Fin 6 => x.val.testBit h.val) = x.val := by decide
  have eq := tab ⟨n,lt⟩
  have a : pack (q i) = n := (congrArg pack u).trans eq
  have b : pack (q j) = n := (congrArg pack v).trans eq
  apply (sh.ports n).mpr
  rcases (sh.good.2 i j).mp (Or.inr ⟨ne,u.trans v.symm⟩) with e|e
  · exact ⟨i,j,e,a,b,ne⟩
  · exact ⟨j,i,e,b,a,Ne.symm ne⟩

set_option maxHeartbeats 3000000 in
theorem narrowed (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : jumps (List.ofFn s) ≤ 6)
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (n : Nat) (hn : n ∈ [3,15,23,29,63]) (pn : Carries s q n) : False := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have facts : n < 64 ∧ odd6 n = false ∧ 18 ≤ cube.countP (near [0,12,48,n]) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl <;> decide
  have sub : [0,12,48,n] ⊆ d := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact p0.port (by decide) h
    · exact p12.port (by decide) h
    · exact p48.port (by decide) h
    · exact pn.port facts.1 h
  have u := h.cut [0,12,48,n] sub false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · exact facts.2.1)
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def Triangle (p : Path) : Prop :=
  ∃ u v z, Port p u ∧ Port p v ∧ Port p z ∧ Near u v ∧ Near u z ∧ Near v z

def square : List Nat := [0,12,48,60]

def outer : List Nat := [7,11,19,31,35,47,55,59,21,22,25,26,37,38,41,42]

theorem separate (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (x y : (Fin 6 → Bool))
    (px : ∃ i j, s i ≠ s j ∧ q i=x ∧ q j=x)
    (py : ∃ i j, s i ≠ s j ∧ q i=y ∧ q j=y) : ¬ (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) := by
  intro e
  have both (z : (Fin 6 → Bool)) (h : ∃ i j, s i ≠ s j ∧ q i=z ∧ q j=z) (b : Bool) :
      ∃ i, s i=b ∧ q i=z := by
    obtain ⟨i,j,ne,a,c⟩ := h
    by_cases eq : s i=b
    · exact ⟨i,eq,a⟩
    exact ⟨j,by cases g : s i <;> cases f : s j <;> cases b <;> simp_all,c⟩
  obtain ⟨i,si,ix⟩ := both x px false
  obtain ⟨j,sj,jx⟩ := both x px true
  obtain ⟨l,sl,ly⟩ := both y py false
  obtain ⟨m,sm,my⟩ := both y py true
  have ij := (rel i j).mp (.inr ⟨by simp [si,sj],ix.trans jx.symm⟩)
  have lm := (rel l m).mp (.inr ⟨by simp [sl,sm],ly.trans my.symm⟩)
  have il := (rel i l).mp (.inl ⟨si.trans sl.symm,by rwa [ix,ly]⟩)
  have jm := (rel j m).mp (.inl ⟨sj.trans sm.symm,by rwa [jx,my]⟩)
  have im : i ≠ m := by rintro rfl; simp [si] at sm
  have jl : j ≠ l := by rintro rfl; simp [sj] at sl
  omega

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.noThird (h : Sheet p k w d) (nt : ¬Triangle p)
    {a b x : Nat} (ha : a ∈ d) (hb : b ∈ d) (hx : x ∈ d)
    (ab : a ≠ b) (ax : x ≠ a) (bx : x ≠ b)
    (pos : 0 < overlap a b) : overlap a x = 0 ∨ overlap b x = 0 := by
  obtain ⟨u,pu,hu⟩ := h.port a ha
  obtain ⟨v,pv,hv⟩ := h.port b hb
  obtain ⟨z,pz,hz⟩ := h.port x hx
  apply Classical.byContradiction; intro no
  exact nt ⟨u,v,z,pu,pv,pz,liftNear _ _ _ _ hu hv ab pos,
    liftNear _ _ _ _ hu hz ax.symm (by omega),liftNear _ _ _ _ hv hz bx.symm (by omega)⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem squareData : ∀ t : Fin 64, t.val ∉ square → near square t.val = false →
    (overlap 0 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 0 t.val = 0 ∨ overlap 48 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 48 t.val = 0) →
    t.val ∈ outer ∨ (odd6 t.val = false ∧ 20 ≤ cube.countP (near [0,12,48,60,t.val])) := by decide

set_option maxHeartbeats 2000000 in
theorem Sheet.squareOuter (h : Sheet p k w d) (hi : k ≤ 6) (nt : ¬Triangle p)
    (sub : square ⊆ d) (x : Nat) (hx : x ∈ d) (nx : x ∉ square) : x ∈ outer := by
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have notAdj : near square x = false := by
    apply Classical.byContradiction; intro bad
    obtain ⟨a,ha,adj⟩ := List.any_eq_true.mp (show near square x = true from by cases t : near square x <;> simp [t] at bad ⊢)
    obtain ⟨u,pu,hu⟩ := h.port a (sub ha)
    exact separate (fun i => (p i).1) (fun i => (p i).2) h.good.2 u z pu pz
      ((adj_pack _ _).mp (by rw [hu,hz]; exact adj))
  have noThird (a b : Nat) (as : a ∈ square) (bs : b ∈ square)
      (ne : a ≠ b) (pos : 0 < overlap a b) :=
    h.noThird nt (sub as) (sub bs) hx ne (fun e => nx (e.symm ▸ as))
      (fun e => nx (e.symm ▸ bs)) pos
  rcases squareData ⟨x,lt⟩ nx notAdj
    (noThird 0 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 0 48 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 48 (by decide) (by decide) (by decide) (by decide)) with fine|⟨mono,large⟩
  · exact fine
  have subs : [0,12,48,60,x] ⊆ d := by
    intro y hy
    by_cases e : y = x
    · exact e.symm ▸ hx
    · exact sub (by simpa [square,e] using hy)
  have u := h.cut [0,12,48,60,x] subs false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · exact mono)
  change 20 ≤ cube.countP (near [0,12,48,60,x]) at large
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def fringe (x : Nat) : Bool := [1,2,13,14,49,50,61,62].contains x
def common (x : Nat) : Bool := [4,8,16,32,28,44,52,56].contains x
def farOdd (x : Nat) : Bool := outer.contains x
def wt (f : Nat → Bool) (x : Nat) := if f x then 1 else 0

set_option maxHeartbeats 5000000 in
theorem squareCounts (l : List Nat) (bd : ∀ x ∈ l, x < 64) :
    l.countP fringe + l.countP common + l.countP farOdd = l.countP odd6 ∧
    l.countP fringe + 2*l.countP common =
      l.countP (adjacent 0) + l.countP (adjacent 12) +
      l.countP (adjacent 48) + l.countP (adjacent 60) := by
  have tab : ∀ x : Fin 64,
      wt fringe x.val + wt common x.val + wt farOdd x.val = wt odd6 x.val ∧
      wt fringe x.val + 2*wt common x.val =
        wt (adjacent 0) x.val + wt (adjacent 12) x.val +
        wt (adjacent 48) x.val + wt (adjacent 60) x.val := by decide
  induction l with
  | nil => decide
  | cons x xs ih =>
    have a := ih (by intro y hy; exact bd y (by simp [hy]))
    -- Identify the bounded entry with the head of this list.
    have t := tab ⟨x,bd x (by simp)⟩
    dsimp only at t
    have row (f : Nat → Bool) : (x :: xs).countP f = xs.countP f + wt f x := by
      cases h : f x <;> simp [wt,h]
    simp only [row]
    omega

set_option maxHeartbeats 2000000 in
theorem Sheet.saturation (h : Sheet p k w d) (hi : k ≤ 6) (sub : square ⊆ d) :
    6 ≤ w.countP fringe ∧ w.countP common ≤ 1 ∧ 15 ≤ w.countP farOdd ∧
    (24 ≤ w.countP odd6 → w.countP fringe = 8 ∧ w.countP common = 0 ∧ w.countP farOdd = 16) := by
  have o := h.split odd6
  have c := (h.capacity.2 true).2
  rw [show shade true = odd6 by funext x; simp [shade]] at c
  rw [show cube.countP odd6 = 32 by decide] at o
  unfold cap at c
  have outerSize := h.split farOdd
  rw [show cube.countP farOdd = 16 by decide] at outerSize
  have sums := squareCounts w h.bound
  have a := h.degree 0 (sub (by decide))
  have b := h.degree 12 (sub (by decide))
  have c12 := h.degree 48 (sub (by decide))
  have d12 := h.degree 60 (sub (by decide))
  omega

theorem flipInj (a b c : Bool) : (a != b) = (a != c) ↔ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem isometry (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i) = i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    (∀ x y, f x = f y ↔ x=y) ∧ (∀ x y, edge (f x) (f y) ↔ edge x y) := by
  intro edge f
  have bit (x y : (Fin 6 → Bool)) (i : Fin 6) : f x i = f y i ↔ x (r i) = y (r i) := flipInj _ _ _
  constructor
  · intro x y
    refine ⟨fun e => ?_,congrArg f⟩
    funext j
    simpa only [forth] using (bit x y (t j)).mp (congrFun e _)
  intro x y
  constructor
  · rintro ⟨i,d,e⟩
    refine ⟨r i,fun same => d ((bit x y i).mpr same),fun j ji => ?_⟩
    have ne : t j ≠ i := fun eq => ji ((forth j).symm.trans (congrArg r eq))
    simpa only [forth] using (bit x y _).mp (e (t j) ne)
  · rintro ⟨i,d,e⟩
    refine ⟨t i,?_, fun j ji => (bit x y _).mpr (e _ ?_)⟩
    · intro same
      apply d
      simpa only [forth] using (bit x y _).mp same
    exact fun eq => ji ((back j).symm.trans (congrArg t eq))

theorem transport (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (inj : ∀ i j, s i=s j → q i=q j → i=j)
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i)=i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    let p := fun i => f (q i)
    let port := fun (z : Fin 52 → (Fin 6 → Bool)) (x : (Fin 6 → Bool)) => ∃ i j, s i ≠ s j ∧ z i=x ∧ z j=x
    let near := fun x y : (Fin 6 → Bool) => x ≠ y ∧ ∃ z, edge x z ∧ edge y z
    let triangle := fun z => ∃ x y w, port z x ∧ port z y ∧ port z w ∧
      near x y ∧ near x w ∧ near y w
    (∀ i j, s i=s j → p i=p j → i=j) ∧
    (∀ i j, ((s i=s j ∧ edge (p i) (p j)) ∨ (s i ≠ s j ∧ p i=p j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    (∀ x, port q x → port p (f x)) ∧ (¬triangle q → ¬triangle p) := by
  intro edge f p port near tri
  obtain ⟨iso,adj⟩ := isometry u r t back forth
  have eq (x y) : f x=f y ↔ x=y := iso _ _
  have ed (x y) : edge (f x) (f y) ↔ edge x y := adj _ _
  refine ⟨fun i j z e => inj i j z ((eq _ _).mp e),?_,?_,?_⟩
  · intro i j
    unfold p
    rw [eq,ed]
    exact rel i j
  · rintro x ⟨i,j,d,e,g⟩
    exact ⟨i,j,d,congrArg f e,congrArg f g⟩
  · intro nt h
    have surj (x : (Fin 6 → Bool)) : ∃ y, f y=x := by
      refine ⟨fun i => u i != x (t i),?_⟩
      funext j
      simp only [f,back]
      cases u (r j) <;> cases x j <;> rfl
    have lift (x) (hp : port p (f x)) : port q x := by
      obtain ⟨i,j,d,e,g⟩ := hp
      exact ⟨i,j,d,(eq _ _).mp e,(eq _ _).mp g⟩
    have liftEdge (x y) (h : near (f x) (f y)) : near x y := by
      obtain ⟨ne,z,a,b⟩ := h
      obtain ⟨z,rfl⟩ := surj z
      exact ⟨fun e => ne (congrArg f e),z,(ed _ _).mp a,(ed _ _).mp b⟩
    obtain ⟨a,b,c,x,y,z,h1,h2,h3⟩ := h
    obtain ⟨a,rfl⟩ := surj a
    obtain ⟨b,rfl⟩ := surj b
    obtain ⟨c,rfl⟩ := surj c
    exact nt ⟨a,b,c,lift _ x,lift _ y,lift _ z,liftEdge _ _ h1,liftEdge _ _ h2,liftEdge _ _ h3⟩

-- The stabilizer of the four even ports has two types of extra port.
-- A translation by a corner and a swap of coordinate pairs, or of the
-- first two coordinates, suffice to send these types to 31 and 21.
def bits (n : Nat) : Word 6 := fun i => n.testBit i.val
def pairSwap (x : Nat) := [7,11,55,59].contains x
def lowSwap (x : Nat) := [22,26,38,42].contains x
def destination (x : Nat) := if [7,11,19,31,35,47,55,59].contains x then 31 else 21
def trans (x : Nat) := x ^^^ (if pairSwap x then 55 else if lowSwap x then 22 else destination x)
def perm (x : Nat) (i : Fin 6) : Fin 6 :=
  if pairSwap x then ([0,1,4,5,2,3] : List (Fin 6))[i.val]'(by simp)
  else if lowSwap x then ([1,0,2,3,4,5] : List (Fin 6))[i.val]'(by simp)
  else i
def action (x : Nat) (z : Word 6) := fun i => bits (trans x) (perm x i) != z (perm x i)
def pre (x y : Nat) := trans x ^^^ (if pairSwap x then if y=12 then 48 else if y=48 then 12 else y else y)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem data : ∀ x : Fin 64, x.val ∈ outer →
    let n := x.val
    (∀ i, perm n (perm n i) = i) ∧
    (∀ y ∈ square, pre n y ∈ square ∧ ∀ i, action n (bits (pre n y)) i = bits y i) ∧
    destination n ∈ [21,31] ∧ (∀ i, action n (bits n) i = bits (destination n) i) := by decide

def Normal (s : Fin 52 → Bool) :=
  ∃ (q : Fin 52 → Word 6) (y : Nat),
      Good (fun i => (s i,q i)) ∧ ¬Triangle (fun i => (s i,q i)) ∧
      (∀ a ∈ square, Carries s q a) ∧ y ∈ [21,31] ∧ Carries s q y

set_option maxHeartbeats 4000000 in
theorem normalized (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : 5 ≤ jumps (List.ofFn s) ∧ jumps (List.ofFn s) ≤ 6)
    (nt : ¬Triangle (fun i => (s i,q i)))
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (p60 : Carries s q 60) : Normal s := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have all : ∀ a ∈ square, Carries s q a := by
    intro a ha
    simp only [square,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  have sub : square ⊆ d := by
    intro a ha
    exact (all a ha).port (by simp [square] at ha; omega) h
  obtain ⟨x,hx,out⟩ : ∃ x ∈ d, x ∉ square := by
    apply Classical.byContradiction
    intro no
    have small := h.distinct.length_le_of_subset (show d ⊆ square by
      intro a ha
      apply Classical.byContradiction; intro e; exact no ⟨a,ha,e⟩)
    rw [h.size,show square.length = 4 by rfl] at small
    omega
  have xx := h.squareOuter count.2 nt sub x hx out
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have ez : z = bits x := by
    funext i
    exact (pack_bit z i).symm.trans (congrArg (fun a : Nat => a.testBit i.val) hz)
  have px : Carries s q x := by rwa [ez] at pz
  obtain ⟨invol,kept,dest,toDest⟩ := data ⟨x,lt⟩ xx
  obtain ⟨inj',adj',lift,nt'⟩ := transport s q inj adj (bits (trans x)) (perm x) (perm x) invol invol
  let q' := fun i => action x (q i)
  have take (a b : Nat) (pa : Carries s q a) (toB : ∀ i, action x (bits a) i = bits b i) :
      Carries s q' b := by
    have pb := lift (bits a) pa
    change Port (fun i => (s i,q' i)) (action x (bits a)) at pb
    rw [funext toB] at pb
    exact pb
  refine ⟨q',destination x,⟨fun i j e => inj' i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj'⟩,
      nt' nt,?_,dest,take _ _ px toDest⟩
  intro y hy
  exact take _ _ (all _ (kept y hy).1) (kept y hy).2

end Wedge

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1
theorem exclude5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1
theorem exclude6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃


namespace Higher
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def crossings (p : Path) := changes (p 0).1 (tailSides p 0 51 rfl)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sheetOf {p : Path} (g : Good p) : ∃ w d, Sheet p (crossings p) w d := projection p g
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := Wedge.close g eq
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Banned (k : Nat) (s : List Nat) := ∀ p : Path, Good p → crossings p = k →
    (∀ x ∈ s, Double p x) → False
variable {k : Nat} {p : Path} {w d : List Nat}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem independent (g : Good p) {x y} (a : Double p x) (b : Double p y) :
    adjacent x y = false := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := a
  obtain ⟨u,v,uv,cu,cv,dif⟩ := b
  by_cases e : x=y
  · rw [e,adjacent,Nat.xor_self]; rfl
  have dis : j.val < u.val ∨ v.val < i.val := by
    have a : i ≠ u := fun q => e (ci.symm.trans (q.symm ▸ cu))
    have b : i ≠ v := fun q => e (ci.symm.trans (q.symm ▸ cv))
    have c : j ≠ u := fun q => e (cj.symm.trans (q.symm ▸ cu))
    omega
  apply Bool.eq_false_iff.mpr
  intro ad
  have edge (a b : Fin 52) (ca : col p a=x) (cb : col p b=y) (s : (p a).1=(p b).1) :
      a.val+1=b.val ∨ b.val+1=a.val := by
    rw [←ca,←cb] at ad
    exact (g.2 a b).mp (.inl ⟨s,(adj_pack _ _).mp ad⟩)
  rcases dis with h|h
  · by_cases s : (p i).1=(p u).1
    · have := edge i u ci cu s; omega
    have := edge i v ci cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega
  · by_cases s : (p j).1=(p u).1
    · have := edge j u cj cu s; omega
    have := edge j v cj cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Compatible (k : Nat) (d : List Nat) :=
  d.length = k ∧ d.Nodup ∧ (∀ x ∈ d, x < 64) ∧ (∀ x ∈ d, ∀ y ∈ d, adjacent x y = false) ∧
  ∀ s ⊆ d, ∀ b, (∀ y ∈ s, odd6 y = b) → cube.countP (near s) ≤ 2*s.length + cap k

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem compatible (h : Sheet p k w d) : Compatible k d := by
  refine ⟨h.size,h.distinct,?_,?_,h.cut⟩
  · intro x hx
    obtain ⟨i,j,_,rfl,_⟩ := (h.ports x).mp hx
    exact pack_lt _
  intro x hx y hy
  exact independent h.good ((h.ports x).mp hx) ((h.ports y).mp hy)


end Higher

-- Tight
namespace Higher
open Wedge
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from Wedge.pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Higher

-- Slack
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Higher.Slack

-- RootBounds
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Higher.Slack

-- OneLoss
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Higher.Slack

-- Glued
namespace Higher.Glued
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- Phase
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- Residue
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x y z m i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem chooseC (h : Labels f idx p m) (hm : 0<m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i<m) (hj : j<m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i<m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Higher.Glued

-- Extend
namespace Higher.Glued
open Wedge
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def ind (n x i : Nat) := n + 128*i + x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Higher.Glued

-- SixEnds
namespace Higher
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sideIff (p : Path) : crossings p % 2 = 1 ↔ (p 0).1 ≠ (p 51).1 := by
  have aux (n : Nat) (a : Nat) (h : a+n=51) :
      changes ((p ⟨a,by omega⟩).1) (List.ofFn fun j : Fin n => (p ⟨a+j.val+1,by omega⟩).1) % 2 = 1 ↔
      (p ⟨a,by omega⟩).1 ≠ (p 51).1 := by
    induction n generalizing a with
    | zero =>
      have e : (⟨a,by omega⟩ : Fin 52) = 51 := Fin.ext (by simp; omega)
      simp [e,changes]
    | succ n ih =>
      have t := ih (a+1) (by omega)
      rw [List.ofFn_succ,changes]
      have eq : (List.ofFn fun j : Fin n => (p ⟨a+j.succ.val+1,by omega⟩).1) =
          (List.ofFn fun j : Fin n => (p ⟨a+1+j.val+1,by omega⟩).1) := by
        apply congrArg List.ofFn
        funext j
        exact congrArg (fun x => (p x).1) (Fin.ext (by simp; omega))
      rw [eq]
      simp only [Fin.val_zero,Nat.add_zero]
      have step (x y z : Bool) (l : List Bool) (r : changes y l % 2 = 1 ↔ y ≠ z) :
          ((if x=y then 0 else 1) + changes y l) % 2 = 1 ↔ x ≠ z := by
        cases x <;> cases y <;> cases z <;> simp at r ⊢ <;> omega
      exact step _ _ _ _ t
  exact aux 51 0 rfl

variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixEnds (h : Sheet p 6 w d) (c : crossings p = 6) :
    Glued.layer p 51 = 0 ∧ bit (col p 0) + bit (col p 51) = 1 ∧
    ∀ b, (emptyCols w).countP (shade b) = 9 := by
  have e : (p 51).1 = (p 0).1 := by
    apply Eq.symm
    exact Classical.byContradiction (fun ne => by have := (sideIff p).mpr ne;omega)
  refine ⟨if_pos e,?_,fun b => Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1⟩
  have b := h.balance
  have a := h.area
  have f (x) : bit x ≤ 1 := by unfold bit;split <;>decide
  have := f (col p 0)
  have := f (col p 51)
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def isSixEnd (p : Path) (x : Nat) := x = col p 0 ∨ x = col p 51
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem singleByColor (h : Sheet p 6 w d) (c : crossings p = 6)
    {x y : Nat} (a : isSixEnd p x) (b : isSixEnd p y) (same : odd6 x = odd6 y) : x = y := by
  have z := (sixEnds h c).2.1
  have ne : odd6 (col p 0) ≠ odd6 (col p 51) := by
    intro e
    unfold bit at z
    rw [e] at z
    split at z <;> omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | rfl | exact False.elim (ne same) | exact False.elim (ne same.symm)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoHoles (h : Sheet p 6 w d) (sub : [0,12,48] ⊆ d) :
    ∀ x ∈ Slack.side true, ∀ y ∈ Slack.side true, x ≠ y →
    Slack.regular [0,12,48] w x ∨ Slack.regular [0,12,48] w y := by
  intro x hx y hy ne
  exact Slack.pairCut h (.inr rfl) sub x y hx hy ne

end Higher

-- SixPorts
namespace Higher
open Wedge
open Wedge
variable {p : Path} {w d r : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sixChoices (r : List Nat) := cube.filter fun x =>
  !r.contains x && r.all fun y => !adjacent x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem exactExtras (h : Sheet p 6 w d) (sub : r ⊆ d) (nd : r.Nodup) (size : r.length=4) :
    ∃ x ∈ sixChoices r, ∃ y ∈ sixChoices r, x ≠ y ∧ d.Perm (x::y::r) := by
  have c := compatible h
  have extra (s : List Nat) (l : s.length < 6) : ∃ x ∈ d, x ∉ s := by
    apply Classical.byContradiction;intro no
    have sub' : d ⊆ s := fun x hx => Classical.byContradiction fun n => no ⟨x,hx,n⟩
    have := List.Nodup.length_le_of_subset h.distinct sub'
    have := h.size; omega
  have ok (x : Nat) (a : x ∈ d) (b : x ∉ r) : x ∈ sixChoices r := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (c.2.2.1 _ a),?_⟩
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
    refine ⟨by simp [b],fun y hy => ?_⟩
    simp [c.2.2.2.1 x a y (sub hy)]
  obtain ⟨y,hy,ny⟩ := extra r (by omega)
  obtain ⟨x,hx,nx⟩ := extra (y::r) (by simp [size])
  rw [List.mem_cons,not_or] at nx
  refine ⟨x,ok x hx nx.2,y,ok y hy ny,nx.1,?_⟩
  have distinct : (x::y::r).Nodup := by simp [nx.1,nx.2,ny,nd]
  have s : x::y::r ⊆ d := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|m
    · exact hx
    rcases List.mem_cons.mp m with rfl|k
    · exact hy
    exact sub k
  have back : d ⊆ x::y::r := by
    intro z hz
    apply Classical.byContradiction;intro bad
    have n : (z::x::y::r).Nodup := List.nodup_cons.mpr ⟨bad,distinct⟩
    have s' : z::x::y::r ⊆ d := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|m
      · exact hz
      exact s m
    have := List.Nodup.length_le_of_subset n s'
    simp [size,h.size] at this
  exact (List.perm_ext_iff_of_nodup h.distinct distinct).mpr (fun _ => ⟨fun a => back a,fun a => s a⟩)

end Higher

-- SixCap
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def track (b : Bool) := Slack.side b
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def missing (w : List Nat) (b : Bool) (n : Nat) :=
  (((track b).take n).filter fun x => !w.contains x).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def H (x : Nat) := 257+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def T (b : Bool) (x j : Nat) := 320+330*b.toNat+10*x+j
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem trackLen (b : Bool) : (track b).length=32 := by cases b <;> decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem finished (h : Sheet p 6 w d) (b : Bool) : missing w b 32 = 9 := by
  have e : ((track b).filter fun x => !w.contains x).length = (emptyCols w).countP (shade b) := by
    simp only [track,Slack.side,emptyCols,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm]
  unfold missing
  rw [List.take_of_length_le (by rw [trackLen];exact Nat.le_refl _),e]
  exact Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def next (b : Bool) (i x : Nat) := i<32 ∧ (track b)[i]? = some x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (b i x) : Decidable (next b i x) := by unfold next;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem step (w : List Nat) {b i x} (a : next b i x) :
    missing w b (i+1) = missing w b i + if x ∈ w then 0 else 1 := by
  have l : i < (track b).length := by rw [trackLen]; exact a.1
  have e : (track b)[i]=x := by simpa [List.getElem?_eq_getElem l] using a.2
  unfold missing
  rw [List.take_succ_eq_append_getElem l,e,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (H x) = true ↔ x ∉ w)
  count : ∀ b x j, x≤32 → 1≤j → j≤10 → (f (T b x j) = true ↔ j ≤ missing w b x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def aux (w : List Nat) (f : Assignment) (n : Nat) :=
  if n ≤ 256 then f n else if n ≤ 320 then !(w.contains (n-257))
  else decide ((n-321)%10+1 ≤ missing w (decide (650 < n)) ((n-321)%330/10))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem auxCounts (w : List Nat) (f : Assignment) : Counts (aux w f) w := by
  constructor
  · intro x hx
    rw [aux,if_neg (by unfold H;omega),if_pos (by unfold H;omega)]
    simp [H]
  intro b x j hx l u
  unfold aux T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true]
  · rw [decide_eq_false (by omega),show (320+330*0+10*x+j-321)%330/10=x by omega,
        show (320+330*0+10*x+j-321)%10+1=j by omega]
  · rw [decide_eq_true (by omega),show (320+330*1+10*x+j-321)%330/10=x by omega,
        show (320+330*1+10*x+j-321)%10+1=j by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capC (h : Sheet p 6 w d) (c : Counts f w) (b : Bool) :
    Glued.Valid f (neg (T b 32 10)) := by
  apply negOk
  rw [ne_eq,c.count _ _ _ (by decide) (by decide) (by decide),finished h b]
  decide

end Higher.Six

-- SixClauses
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment} {b : Bool} {x i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem nextBound (a : next b i x) : x<64 := by
  have mem := List.mem_of_getElem? a.2
  exact List.mem_range.mp (List.mem_filter.mp mem).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem stay (h : Counts f w) (ok : i<32 ∧ 1≤j ∧ j≤10) :
    Glued.Valid f (neg (T b i j) ||| pos (T b (i+1) j)) := by
  by_cases a : f (T b i j)
  · obtain ⟨l,u,v⟩ := ok
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) u v] at a
    rw [h.count _ _ _ (by omega) u v]
    have l' : i < (track b).length := by rw [trackLen];exact l
    have t : next b i ((track b)[i]) := ⟨l,List.getElem?_eq_getElem l'⟩
    rw [step _ t]; omega
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem first (h : Counts f w) (a : next b i x) :
    Glued.Valid f (neg (H x) ||| pos (T b (i+1) 1)) := by
  by_cases e : f (H x)
  · have := a.1
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) (by decide) (by decide),step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
    omega
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inc (h : Counts f w) (a : next b i x) (l : 2≤j) (u : j≤10) :
    Glued.Valid f (neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))) := by
  by_cases e : f (H x)
  · apply right
    have := a.1
    by_cases q : f (T b i (j-1))
    · apply right;apply posOk
      rw [h.count _ _ _ (by omega) (by omega) (by omega)] at q
      rw [h.count _ _ _ (by omega) (by omega) u,step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
      omega
    exact left (negOk q)
  exact left (negOk e)

end Higher.Six

-- SixAssignment
namespace Higher.Six
open Wedge
open Wedge Glued
open scoped Classical
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def E (x : Nat) := 129+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def D (x : Nat) := 193+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def early (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n≤128 then assign p n else if n≤192 then decide (isSixEnd p (n-129)) else decide (n-193 ∈ d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def mid (p : Path) (d w : List Nat) (n : Nat) : Bool :=
  if n ≤ 980 then aux w (early p d) n else phase p (n-980)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def model (p : Path) (d w : List Nat) := extend p (mid p d w) 1108
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem small {u} (b : u≤980) :
    model p d w u = aux w (early p d) u := by
  unfold model extend
  rw [if_pos (by omega),mid,if_pos b]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem counters : Counts (model p d w) w := by
  constructor
  · intro x hx
    rw [small (by unfold H;omega)]
    exact (auxCounts _ _).empty _ hx
  intro b i j hi hj l
  have ub : T b i j ≤ 980 := by
    unfold T; cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  rw [small ub]
  exact (auxCounts _ _).count _ _ _ hi hj l
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occ (x : Nat) (b : inside x) : model p d w x = assign p x := by
  unfold inside at b
  rw [small (by omega),aux,if_pos (by omega),early,if_pos b.2]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem labels : Labels (model p d w) (ind 1108) p 3 ∧ Labels (model p d w) (ind 1492) p 5 := by
  have a (x) (b : inside x) : mid p d w x = assign p x := by
    unfold inside at b
    rw [mid,if_pos (by omega),aux,if_pos (by omega),early,if_pos b.2]
  exact (extendLabels (n:=1108) (by decide) a).2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endE {x} (b : x<64) : model p d w (E x) = true ↔ isSixEnd p x := by
  unfold E
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_pos (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem portD {x} (b : x<64) : model p d w (D x) = true ↔ x ∈ d := by
  unfold D
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endC (h : Sheet p 6 w d) (c : crossings p = 6) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y) :
    Glued.Valid (model p d w) (neg (E x) ||| neg (E y)) := by
  by_cases a : model p d w (E x)
  · exact right (negOk (fun b => ok.2.2.2 (singleByColor h c ((endE ok.1).mp a)
      ((endE ok.2.1).mp b) ok.2.2.1)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extraC (h : Sheet p 6 w d) {r} (s : r ⊆ d) (n : r.Nodup) (l : r.length=4)
    (a : Nat) (xs : List Nat) (ok : ∀ x ∈ sixChoices r, x≠a → x ∈ xs) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,hx,y,hy,ne,m⟩ := exactExtras h s n l
  have use (v : Nat) (z : v ∈ sixChoices r) (e : v ≠ a) (v0 : v ∈ x::y::r) :
      Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) :=
    anyOk (g:=fun x => pos (D x)) (ok v z e)
      (posOk ((portD (List.mem_range.mp (List.mem_filter.mp z).1)).mpr (m.mem_iff.mpr v0)))
  by_cases b : x = a
  · exact use y hy (by omega) (by simp)
  exact use x hx b (by simp)

end Higher.Six

-- SixGraph
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Good p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lower (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) (a : assign p x) :
    (sheet x = 0 ∧ isSixEnd p (project x)) ∨ ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    exact .inl ⟨by simp [layer],Or.inl rfl⟩
  by_cases r : i=51
  · subst i
    exact .inl ⟨(sixEnds h c).1,Or.inr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h.good e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


open Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upperC (h : Sheet p 6 w d) (x ns) (ok : triple x ns) :
    Valid (model p d w) (neg x ||| lits neg ns) := by
  by_cases a : model p d w x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [occ _ ok.1] at a
    apply upper h.good x ns ok a
    intro y hy
    rw [←occ (d:=d) (w:=w) _ (ok.2.2.2 y hy).1]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lowerC (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) :
    Valid (model p d w) ((neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)) := by
  by_cases a : model p d w x
  · rw [occ _ ok.1] at a
    rcases lower h c x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [if_pos e]
      exact posOk ((endE (by unfold project;omega)).mpr z)
    · apply left;apply right;apply anyOk (g:=pos) hy;apply posOk
      rw [occ _ (ok.2.2.2 y hy).1]
      exact r
  exact left (left (negOk a))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gluedC (h : Sheet p 6 w d) (xs) (ok : cycleOK xs) :
    Valid (model p d w) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest h.good xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←occ (d:=d) (w:=w) x ⟨b.1,b.2.1⟩]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- SixLink
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occSlot (x s : Nat) (b : x<64) (u : s<2) :
    model p d w (slot x s) = true ↔ Seen p x s := by
  rw [occ _ (by unfold inside slot;omega),cell b u]
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pinC (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (model p d w) (pos (slot x s)) := by
  have b := (compatible h).2.2.1 x a
  apply posOk
  rw [occSlot _ _ b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (model p d w) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : model p d w (D x)
  · exact right (pinC h x s ((portD ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def notD (x : Nat) := neg (slot x 0) ||| neg (slot x 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem absentC (x : Nat) (b : x<64) (no : x ∉ d) : Valid (model p d w) (notD x) := by
  unfold notD
  by_cases a : model p d w (slot x 0)
  · apply right;apply negOk;intro u
    rw [occSlot _ _ b (by decide)] at a
    rw [occSlot _ _ b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w'⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.ports x).mpr
    rcases Higher.close h.good (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem noThree {r} (sub : r ⊆ d) (nd : r.Nodup) (len : r.length=4)
    (x y z : Nat) (ok : x<64 ∧ y<64 ∧ z<64 ∧ x ∉ r ∧ y ∉ r ∧ z ∉ r ∧ x<y ∧ y<z) :
    Valid (model p d w) (notD x ||| (notD y ||| notD z)) := by
  obtain ⟨a,b,c,u,v,k,l,t⟩ := ok
  obtain ⟨i,_,j,_,ne,m⟩ := exactExtras h sub nd len
  by_cases hx : x ∈ d
  · apply right
    by_cases hy : y ∈ d
    · apply right; apply absentC h z c
      intro hz
      rw [m.mem_iff] at hx hy hz
      simp only [List.mem_cons,u,v,k,or_false] at hx hy hz
      rcases hx with ex|ex <;> rcases hy with ey|ey <;> rcases hz with ez|ez <;> omega
    exact left (absentC h _ b hy)
  exact left (absentC h _ a hx)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem presentC (x : Nat) (b : x<64) (a : x ∈ w) :
    Valid (model p d w) (pos (slot x 0) ||| pos (slot x 1)) := by
  obtain ⟨i,rfl⟩ := (h.seen x).mp a
  have := layer_lt p i
  by_cases e : layer p i = 0
  · exact left (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,e⟩))
  exact right (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,by omega⟩))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem holeC (x : Nat) (b : x<64) :
    Valid (model p d w) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)) := by
  by_cases a : x ∈ w
  · exact left (presentC h _ b a)
  exact right (posOk ((Six.counters.empty _ b).mpr a))

end Higher.Glued

-- SixPhase
namespace Higher.Glued
open Wedge
open Wedge
open Higher.Six
variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseSix (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (model p d t0)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]) := by
  let f := model p d t0
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    exact occ v bv
  have ext (v : Nat) (bv : inside v) : f (980+v) = phase p v := by
    unfold inside at bv
    unfold f model extend
    rw [if_pos (by omega),mid,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=980+x) (by simp) (negOk h)
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+x) (by simp) (posOk h)
          · exact anyOk (x:=980+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- SixPair
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def trouble (x s : Nat) := x ∈ Slack.side true ∧ s<2 ∧ Slack.mult [0,12,48] x ≠ 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x s) : Decidable (trouble x s) := by unfold trouble;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def fixC (x s : Nat) :=
  if Slack.mult [0,12,48] x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem repair (x s : Nat) (e : trouble x s) (r : Slack.regular [0,12,48] w x) :
    Valid (model p d w) (fixC x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  unfold Slack.regular Slack.penalty at r
  unfold fixC
  split
  · rename_i z
    apply presentC h x b
    apply Classical.byContradiction;intro m
    simp [m,z] at r
  · rename_i z
    have v := e.2.2
    apply negOk;intro a
    obtain ⟨i,a,_⟩ := (occSlot _ _ b e.2.1).mp a
    have hx := (h.seen x).mpr ⟨i,a⟩
    simp [hx] at r
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairC (sub : [0,12,48] ⊆ d) (x s y a : Nat)
    (ok : trouble x s ∧ trouble y a ∧ x ≠ y) :
    Valid (model p d w) (fixC x s ||| fixC y a) := by
  rcases twoHoles h sub x ok.1.1 y ok.2.1.1 ok.2.2 with r|r
  · exact left (repair h x s ok.1 r)
  exact right (repair h y a ok.2.1 r)

end Higher.Glued

-- Forty
namespace Higher.Forty
open Wedge
open Wedge Higher.Glued Higher.Six Higher.Slack
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cost (s : List Nat) (x : Nat) := if mult s x = 0 then 1 else mult s x - 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lit (s : List Nat) (x a : Nat) :=
  if mult s x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x a)
variable {p : Path} {w d : List Nat} (h : Sheet p 6 w d) {s : List Nat}
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pay (x a : Nat) (b : x ∈ side true) (u : a < 2)
    (fail : ¬ Glued.Valid (model p d w) (lit s x a)) :
    cost s x ≤ penalty s w x := by
  have xb : x<64 := List.mem_range.mp (List.mem_filter.mp b).1
  unfold cost penalty
  unfold lit at fail
  by_cases r : w.contains x = true
  · rw [if_pos r]
    split
    · rename_i m
      rw [if_pos m] at fail
      exact False.elim (fail (presentC h _ xb (List.contains_iff_mem.mp r)))
    · exact Nat.le_refl _
  · rw [if_neg r]
    split
    · exact Nat.le_refl _
    · rename_i m
      rw [if_neg m] at fail
      exfalso
      apply fail
      apply negOk
      intro t
      obtain ⟨i,e,_⟩ := (occSlot _ _ xb u).mp t
      exact r (List.contains_iff_mem.mpr ((h.seen x).mpr ⟨i,e⟩))
omit h in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tripleLoss (s w : List Nat) (x y z : Nat) (l : List Nat)
    (a : x ∈ l) (b : y ∈ l) (c : z ∈ l) (ab : x ≠ y) (ac : x ≠ z) (bc : y ≠ z) :
    penalty s w x + penalty s w y + penalty s w z ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at a
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp a with rfl|ax
    ·
      have := pair s w l y z ((List.mem_cons.mp b).resolve_left (Ne.symm ab))
        ((List.mem_cons.mp c).resolve_left (Ne.symm ac)) bc
      omega
    rcases List.mem_cons.mp b with rfl|byy
    · have := pair s w l x z ax ((List.mem_cons.mp c).resolve_left (Ne.symm bc)) ac
      omega
    rcases List.mem_cons.mp c with rfl|cz
    · have := pair s w l x y ax byy ab
      omega
    have := ih ax byy cz
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem budget (sub : s ⊆ d) {k : Nat} (e : pool s (side true) + k = 9 + 2*s.length) :
    ((side true).map (penalty s w)).sum ≤ k := by
  have t := cut h _ sub true
  unfold losses at t
  rw [sumLoss] at t
  change pool s (side true) + _ ≤ 9 + 2*s.length at t
  omega
variable {k : Nat} (lim : ((side true).map (penalty s w)).sum ≤ k)
include lim
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem one (x a : Nat) (ok : x ∈ side true ∧ a<2 ∧ k < cost s x) :
    Glued.Valid (model p d w) (lit s x a) := by
  apply Classical.byContradiction;intro n
  have := pay h x a ok.1 ok.2.1 n
  have := point s w _ x ok.1
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem two (x a y b : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ x≠y ∧ k < cost s x + cost s y) :
    Glued.Valid (model p d w) (lit s x a ||| lit s y b) := by
  rcases ok with ⟨X,A,Y,B,N,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right v))
  have := pair s w _ x y X Y N
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem three (x a y b z c : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ z ∈ side true ∧ c<2 ∧
      x≠y ∧ x≠z ∧ y≠z ∧ k < cost s x + cost s y + cost s z) :
    Glued.Valid (model p d w) (lit s x a ||| (lit s y b ||| lit s z c)) := by
  rcases ok with ⟨X,A,Y,B,Z,C,N,M,L,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right (left v)))
  have t := pay (s:=s) h z c Z C (fun v => n (right (right v)))
  have := tripleLoss s w x y z _ X Y Z N M L
  omega

end Higher.Forty

-- Family
namespace Higher.Family
open Wedge
open Wedge Glued Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Pairs := List (Nat × Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Done (r : List Nat) (ps : Pairs) := ∀ q ∈ ps, Banned 6 (r ++ [q.1,q.2])
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Fits (r : List Nat) (ps : Pairs) (d : List Nat) :=
  ∃ q ∈ ps, d.Perm (r ++ [q.1,q.2])
variable {r d w : List Nat} {ps : Pairs} {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pickC (fit : Fits r ps d) (xs : List Nat)
    (ok : ∀ q ∈ ps, ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨q,hq,e⟩ := fit
  obtain ⟨x,m,b,v⟩ := ok q hq
  exact anyOk (g:=fun x => pos (D x)) m
    (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v)))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edgeC (fit : Fits r ps d) (a : Nat) (xs : List Nat)
    (ok : a < 64 ∧ ∀ q ∈ ps, a ∈ r ++ [q.1,q.2] → ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (neg (D a) ||| lits (fun x => pos (D x)) xs) := by
  by_cases u : model p d w (D a)
  · obtain ⟨q,hq,e⟩ := fit
    obtain ⟨x,m,b,v⟩ := ok.2 q hq (e.mem_iff.mp ((portD ok.1).mp u))
    exact right (anyOk (g:=fun x => pos (D x)) m
      (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v))))))
  exact left (negOk u)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gone (h : Sheet p 6 w d) (fit : Fits r ps d) (x : Nat)
    (ok : x<64 ∧ ∀ q ∈ ps, x ∉ r ++ [q.1,q.2]) :
    Glued.Valid (model p d w) (notD x) := by
  obtain ⟨q,hq,e⟩ := fit
  exact absentC h x ok.1 (fun m => ok.2 q hq (e.mem_iff.mp m))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem doneOf (nd : ∀ q ∈ ps, (r ++ [q.1,q.2]).Nodup) (len : r.length=4)
    (f : ∀ {p : Path} {d w}, Sheet p 6 w d → crossings p = 6 → r ⊆ d → Fits r ps d → False) :
    Done r ps := by
  intro q hq p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  have sub : r ++ [q.1,q.2] ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have z : d ⊆ r ++ [q.1,q.2] := by
    intro x hx
    apply Classical.byContradiction;intro bad
    have t := (List.nodup_cons.mpr ⟨bad,nd _ hq⟩).length_le_of_subset
      (show x :: (r ++ [q.1,q.2]) ⊆ d from fun y hy => by
        rcases List.mem_cons.mp hy with rfl | m
        · exact hx
        · exact sub m)
    simp [len,h.size] at t
  exact f h e (fun x hx => sub (List.mem_append.mpr (.inl hx)))
    ⟨q,hq,List.perm_ext_iff_of_nodup h.distinct (nd _ hq) |>.mpr (fun _ => ⟨fun m => z m,fun m => sub m⟩)⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capacity {s t : List Nat} (sub : t ⊆ s) (b : Bool)
    (col : ∀ x ∈ t, odd6 x = b) (big : 2*t.length + 9 < cube.countP (Wedge.near t)) :
    Banned 6 s := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  exact Nat.not_lt.mpr (h.cut t (fun x hx => (h.ports x).mpr (dbl x (sub hx))) b col) big

end Higher.Family

namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast
namespace DonorSeed
open Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack
inductive Rule where
  | pin (x s : Nat)
  | up (x : Nat) (ns : List Nat)
  | low (x : Nat) (ns : List Nat)
  | cycle (xs : List Nat)
  | endpt (x y : Nat)
  | dbl (x s : Nat)
  | absent (x : Nat)
  | extra (a : Nat) (xs : List Nat)
  | pair (x s y a : Nat)
  | nth (x y z : Nat)
  | hole (x : Nat)
  | stayc (b : Bool) (i j : Nat)
  | firstc (b : Bool) (i x : Nat)
  | incc (b : Bool) (i j x : Nat)
  | capc (b : Bool)
  | phasec (x y z : Nat) (sign : Bool)
  | choose3 (x : Nat)
  | choose5 (x : Nat)
  | adj3 (x y i j : Nat)
  | adj5 (x y i j : Nat)
  | diff3 (x y z i : Nat)
  | diff5 (x y z i : Nat)
def Rule.good (root : List Nat) : Rule → Prop
  | .pin x s => x ∈ root ∧ s < 2
  | .up x ns => triple x ns
  | .low x ns => six x ns
  | .cycle xs => cycleOK xs
  | .endpt x y => x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y
  | .dbl x s => x<64 ∧ s<2
  | .absent x => x<64 ∧ x ∉ root ∧ x ∉ sixChoices root
  | .extra a xs => ∀ x ∈ sixChoices root, x≠a → x ∈ xs
  | .pair x s y a => trouble x s ∧ trouble y a ∧ x≠y
  | .nth x y z => x<64 ∧ y<64 ∧ z<64 ∧ x ∉ root ∧ y ∉ root ∧ z ∉ root ∧ x<y ∧ y<z
  | .hole x => x<64
  | .stayc b i j => i<32 ∧ 1≤j ∧ j≤10
  | .firstc b i x => next b i x
  | .incc b i j x => next b i x ∧ 2≤j ∧ j≤10
  | .capc b => True
  | .phasec x y z sign => turn x y z
  | .choose3 x => inside x
  | .choose5 x => inside x
  | .adj3 x y i j => touches x y ∧ i<3 ∧ j<3 ∧ ¬consecutive 3 i j
  | .adj5 x y i j => touches x y ∧ i<5 ∧ j<5 ∧ ¬consecutive 5 i j
  | .diff3 x y z i => turn x y z ∧ i<3
  | .diff5 x y z i => turn x y z ∧ i<5
instance (x y : Nat) : Decidable (touches x y) := by unfold touches inside; infer_instance
instance (m i j : Nat) : Decidable (consecutive m i j) := by unfold consecutive; infer_instance
instance (x s : Nat) : Decidable (trouble x s) := by unfold trouble; infer_instance
instance (root : List Nat) (r : Rule) : Decidable (r.good root) := by
  cases r <;> unfold Rule.good <;> infer_instance
def Rule.val : Rule → Nat
  | .pin x s => pos (slot x s)
  | .up x ns => neg x ||| lits neg ns
  | .low x ns => (neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)
  | .cycle xs => lits neg xs
  | .endpt x y => neg (E x) ||| neg (E y)
  | .dbl x s => neg (D x) ||| pos (slot x s)
  | .absent x => notD x
  | .extra a xs => lits (fun x => pos (D x)) xs
  | .pair x s y a => fixC x s ||| fixC y a
  | .nth x y z => notD x ||| (notD y ||| notD z)
  | .hole x => (pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)
  | .stayc b i j => neg (T b i j) ||| pos (T b (i+1) j)
  | .firstc b i x => neg (H x) ||| pos (T b (i+1) 1)
  | .incc b i j x => neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))
  | .capc b => neg (T b 32 10)
  | .phasec x y z sign => lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]
  | .choose3 x => neg x ||| lits pos ((List.range 3).map (ind 1108 x))
  | .choose5 x => neg x ||| lits pos ((List.range 5).map (ind 1492 x))
  | .adj3 x y i j => neg (ind 1108 x i) ||| neg (ind 1108 y j)
  | .adj5 x y i j => neg (ind 1492 x i) ||| neg (ind 1492 y j)
  | .diff3 x y z i => neg (ind 1108 x i) ||| (neg y ||| neg (ind 1108 z i))
  | .diff5 x y z i => neg (ind 1492 x i) ||| (neg y ||| neg (ind 1492 z i))
theorem Rule.sound {p : Path} {d w root : List Nat}
    (h : Sheet p 6 w d) (c : crossings p=6) (sub : root ⊆ d) (base : [0,12,48] ⊆ root)
    (rootND : root.Nodup) (rootLen : root.length=4)
    (r : Rule) (ok : r.good root) : Replay.Sat (model p d w) r.val := by
  change Higher.Glued.Valid (model p d w) r.val
  cases r with
  | pin x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pinC h x s (sub ok.1) ok.2
  | up x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact upperC h x ns ok
  | low x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact lowerC h c x ns ok
  | cycle xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact gluedC h xs ok
  | endpt x y =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact endC h c x y ok
  | dbl x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact dblC h x s ok
  | absent x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    apply absentC h x ok.1
    intro hx
    obtain ⟨u,hu,v,hv,ne,m⟩ := exactExtras h sub rootND rootLen
    rw [m.mem_iff] at hx
    rcases List.mem_cons.mp hx with rfl|q
    · exact ok.2.2 hu
    rcases List.mem_cons.mp q with rfl|q
    · exact ok.2.2 hv
    exact ok.2.1 q
  | extra a xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact extraC h sub rootND rootLen a xs ok
  | pair x s y a =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pairC h (fun x hx => sub (base hx)) x s y a ok
  | nth x y z =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact noThree h sub rootND rootLen x y z ok
  | hole x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact holeC h x ok
  | stayc b i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact stay counters ok
  | firstc b i x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact first counters ok
  | incc b i j x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact inc counters ok.1 ok.2.1 ok.2.2
  | capc b =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact capC h counters b
  | phasec x y z sign =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact phaseSix h.good w d x y z ok sign
  | choose3 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.1 (by decide) ok
  | choose5 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.2 (by decide) ok
  | adj3 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.1 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | adj5 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.2 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | diff3 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.1 h.good ok.1 (by decide) ok.2
  | diff5 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.2 h.good ok.1 (by decide) ok.2
end DonorSeed
namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
def wordOf (x : Fin 64) : Wedge.Word 6 := fun j => x.val.testBit j.val
theorem packWord (x : Fin 64) : Wedge.pack (wordOf x) = x.val := by
  have h : ∀ x : Fin 64, Wedge.pack (wordOf x) = x.val := by decide +kernel
  exact h x
def ofZ (z : Fin 52 → Bool × Fin 64) : Wedge.Path := fun i => ((z i).1, wordOf (z i).2)
theorem colOfZ (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    Wedge.col (ofZ z) i = (z i).2.val := packWord _
theorem wordEq (z : Fin 52 → Bool × Fin 64) (i j : Fin 52) :
    ((ofZ z) i).2 = ((ofZ z) j).2 ↔ (z i).2 = (z j).2 := by
  constructor
  · intro h
    apply Fin.ext
    have e := congrArg Wedge.pack h
    exact (colOfZ z i).symm.trans (e.trans (colOfZ z j))
  · intro h
    change wordOf (z i).2 = wordOf (z j).2
    rw [h]
theorem goodOfZ (z : Fin 52 → Bool × Fin 64) (inj : Function.Injective z)
    (adj : ∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) :
    Wedge.Good (ofZ z) := by
  constructor
  · intro i j e
    apply inj
    have es : (ofZ z i).1 = (ofZ z j).1 := congrArg Prod.fst e
    change (z i).1 = (z j).1 at es
    exact Prod.ext es ((wordEq z i j).mp (congrArg Prod.snd e))
  intro i j
  rw [← Wedge.adj_pack, wordEq z i j]
  change (((z i).1=(z j).1 ∧ Wedge.adjacent (Wedge.col (ofZ z) i) (Wedge.col (ofZ z) j)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val
  rw [colOfZ z i,colOfZ z j]
  exact adj i j
def seenZ (z : Fin 52 → Bool × Fin 64) (n : Nat) : Prop :=
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
theorem modelSeenZ (z : Fin 52 → Bool × Fin 64) (d w : List Nat) (n : Nat) (hn : Higher.Glued.inside n) :
    Higher.Six.model (ofZ z) d w n = true ↔ seenZ z n := by
  classical
  rw [Higher.Six.occ n hn, Higher.Glued.assign, decide_eq_true_eq]
  unfold Higher.Glued.Seen seenZ
  simp only [colOfZ, Higher.Glued.layer, ofZ]
  rfl
theorem sheetZ (z : Fin 52 → Bool × Fin 64) (w d : List Nat)
    (h : Function.Injective z ∧
      (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
      (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
      (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
      (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
      (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
      (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
        (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
      ([0,12,48,7] : List Nat) ⊆ d) :
    ∃ w' d' : List Nat, Wedge.Sheet (ofZ z) 6 w' d' ∧
      Higher.crossings (ofZ z)=6 ∧ ([0,12,48,7] : List Nat) ⊆ d' := by
  rcases h with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,sub⟩
  have g := goodOfZ z inj adj
  obtain ⟨w',d',hs⟩ := Higher.sheetOf g
  have ports : ∀ x, x ∈ d' ↔ x ∈ d := by
    intro x
    rw [hs.ports x, dm x]
    unfold Wedge.Double
    simp only [colOfZ,ofZ]
  have perm : d'.Perm d := (List.perm_ext_iff_of_nodup hs.distinct dn).mpr ports
  have c : Higher.crossings (ofZ z) = 6 := hs.size.symm.trans (perm.length_eq.trans dl)
  refine ⟨w',d',?_,c,fun x hx => (ports x).mpr (sub hx)⟩
  simpa only [c] using hs

-- Exact projection of a proven clause under occupancy facts that falsify all removed literals.
def prune (m cut : Nat) : Nat := m ^^^ (m &&& cut)
theorem pruneSound {f : Nat → Bool} {m cut : Nat}
    (h : Replay.Sat f m)
    (hf : ∀ k, cut.testBit k = true → f (k/2) ≠ (k%2 == 0)) :
    Replay.Sat f (prune m cut) := by
  obtain ⟨i,hi,e⟩ := h
  have a : cut.testBit i = false := by
    cases eq : cut.testBit i
    · rfl
    exact (hf i eq e).elim
  exact ⟨i,by simp [prune,Nat.testBit_xor,Nat.testBit_and,hi,a],e⟩

def evens : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t
theorem evensSub : ∀ (xs : List Nat) a, a ∈ evens xs → a ∈ xs
  | [], a, h => by simp [evens] at h
  | [x], a, h => by simpa [evens] using h
  | x::y::t, a, h => by
    simp only [evens,List.mem_cons] at h ⊢
    rcases h with rfl|h
    · exact .inl rfl
    · exact .inr (.inr (evensSub t a h))
def mkStore : Nat → List Nat → Replay.Store
  | 0, xs => .tip (Replay.readBits 40 (xs.headD 0))
  | _+1, [] => .tip 0
  | _+1, [a] => .tip (Replay.readBits 40 a)
  | d+1, a::b::t => .fork (mkStore d (evens (a::b::t))) (mkStore d (evens (b::t)))
theorem mkClaims {f : Nat → Bool} (depth : Nat) (xs : List Nat) (nonempty : xs ≠ [])
    (h : ∀ a ∈ xs, Replay.Sat f (Replay.readBits 40 a)) :
    Replay.Claims f (mkStore depth xs) := by
  induction depth generalizing xs with
  | zero =>
    cases xs with
    | nil => exact (nonempty rfl).elim
    | cons a t => exact h a (by simp)
  | succ depth ih =>
    cases xs with
    | nil => exact (nonempty rfl).elim
    | cons a xs =>
      cases xs with
      | nil => exact h a (by simp)
      | cons b t =>
        change Replay.Claims f (mkStore depth (evens (a::b::t))) ∧ Replay.Claims f (mkStore depth (evens (b::t)))
        constructor
        · apply ih
          · simp [evens]
          · intro v hv; exact h v (evensSub _ v hv)
        · apply ih
          · cases t <;> simp [evens]
          · intro v hv; exact h v (List.mem_cons_of_mem a (evensSub _ v hv))
end C6Projection
namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
abbrev Row := DonorSeed.Rule × Nat
def root : List Nat := [0,12,48,7]
def checkRows (cut : Nat) (rows : List Row) : Bool :=
  rows.all fun t => decide (t.1.good root) && (prune t.1.val cut == Replay.readBits 40 t.2)
theorem checkAppend (cut : Nat) (a b : List Row) :
    checkRows cut (a++b) = (checkRows cut a && checkRows cut b) := by
  simp only [checkRows,List.all_append]
theorem checkJoin (cut : Nat) (a b : List Row) (ha : checkRows cut a = true) (hb : checkRows cut b = true) :
    checkRows cut (a ++ b) = true := by
  rw [checkAppend,ha,hb]; rfl
theorem rowsSound {p : Path} {w d : List Nat} (h : Sheet p 6 w d) (c : crossings p=6)
    (sub : root ⊆ d) (cut : Nat) (rows : List Row) (checked : checkRows cut rows = true)
    (hf : ∀ k, cut.testBit k = true → model p d w (k/2) ≠ (k%2 == 0)) :
    ∀ u ∈ rows.map Prod.snd, Replay.Sat (model p d w) (Replay.readBits 40 u) := by
  intro u hu
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp hu
  subst u
  have a := List.all_eq_true.mp checked t ht
  obtain ⟨good,eq⟩ := Bool.and_eq_true_iff.mp a
  rw [←beq_iff_eq.mp eq]
  exact pruneSound (DonorSeed.Rule.sound h c sub (by decide) (by decide) rfl t.1 (of_decide_eq_true good)) hf
end C6Projection

namespace C6R7Projected
namespace Case0
def cut : Nat := 0x620100120000000a010100010000005280020000000100010000000000000100
private def rows0 : List C6Projection.Row := [((.pin 0 1), 0x82),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.cycle [7, 8, 71, 72]), 0x12223c0880f),
((.up 10 [12, 26, 42]), 0xaa0d40c815),
((.up 10 [26, 42, 74]), 0x12a1541a815),
((.up 11 [12, 27, 43]), 0xae0dc0c817),
((.up 11 [12, 27, 75]), 0x12e0dc0c817),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x4604c0580700800c814),
((.low 12 [11, 10, 4, 28, 44, 76]), 0x4604c0580700640b014),
((.up 16 [12, 8, 48]), 0xc20840c811),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.up 24 [23, 8, 56]), 0xc417811),
((.up 24 [22, 8, 56]), 0xc416811),
((.up 24 [20, 8, 56]), 0xc414811),
((.up 28 [27, 26, 12]), 0x720dc1a819),
((.up 34 [36, 38, 42]), 0xaa13424845),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.low 36 [34, 40, 44, 52, 4, 100]), 0xa40c80d016024844),
((.low 36 [35, 40, 44, 52, 4, 100]), 0xa40c80d016024846),
((.low 36 [35, 34, 40, 44, 4, 100]), 0xa40c80b012423044),
((.endpt 35 11), 0xa4919),
((.endpt 35 21), 0xa492d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.low 38 [40, 34, 46, 54, 6, 102]), 0x5306606c0b81342200c),
((.endpt 37 35), 0xa6949),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x5386706e0bc13c2300e),
((.endpt 38 35), 0xa7949),
((.up 44 [43, 42, 12]), 0xb215c2a819),
((.up 44 [42, 48, 12]), 0xc21642a819),
((.up 44 [42, 36, 12]), 0xb215424819),
((.up 44 [42, 12, 108]), 0x1b21642a819),
((.up 46 [42, 38, 110]), 0x1ba1742a84d),
((.up 52 [56, 60, 36]), 0x1e434849),
((.up 52 [56, 60, 116]), 0x3a43c869),
((.up 52 [56, 36, 20]), 0x1a424829),
((.up 52 [56, 36, 116]), 0x3a434849),
((.up 52 [56, 20, 116]), 0x3a434829),
((.up 54 [56, 38, 22]), 0x1b42682d),
((.up 54 [56, 38, 118]), 0x3b43684d),
((.up 54 [56, 22, 118]), 0x3b43682d),
((.up 55 [56, 63, 119]), 0x7786f),
((.cycle [55, 56, 63, 64]), 0x6f),
((.low 56 [55, 54, 52, 40, 24, 120]), 0x1700dc1b034030),
((.endpt 55 11), 0xb8919),
((.endpt 55 21), 0xb892d),
((.endpt 55 35), 0xb8949),
((.endpt 55 37), 0xb894d),
((.up 64 [63, 62, 56]), 0x7d),
((.up 64 [63, 56, 48]), 0x61),
((.up 64 [63, 56, 128]), 0x101),
((.up 68 [72, 76, 84]), 0x15226448889),
((.up 68 [72, 76, 100]), 0x19226448889),
((.up 72 [70, 68, 8]), 0x12223444811),
((.up 72 [70, 104, 8]), 0x1a224446811),
((.up 72 [68, 104, 8]), 0x1a224444811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 73 [74, 77, 65]), 0x13625449883),
((.low 74 [73, 78, 66, 90, 106, 10]), 0x6a0b413825449014),
((.up 75 [76, 91, 107]), 0x1ae2dc4c897),
((.low 75 [76, 73, 79, 67, 91, 11]), 0x5b09e13025c49016),
((.low 76 [74, 80, 68, 92, 108, 12]), 0xd813225044018),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a),
((.up 78 [77, 70, 94]), 0x17a2744d88d),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.up 79 [77, 75, 95]), 0x17e27c4d897),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b),
((.up 81 [82, 65, 113]), 0x1c629451883),
((.low 82 [81, 86, 90, 66, 114, 18]), 0xb415829451024),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x730b615c29c51026),
((.low 84 [82, 88, 92, 68, 116, 20]), 0xe815229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0xe815229844028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0xe815229852028),
((.up 87 [83, 95, 23]), 0x17e2bc5382f),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x770be15e2984702e),
((.up 91 [95, 75, 27]), 0x17e2dc4b837),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [95, 77, 125]), 0x1f62fc5d89b),
((.up 94 [93, 96, 126]), 0x5e8bb),
((.up 94 [96, 90, 126]), 0x5e8b5),
((.up 94 [96, 86, 126]), 0x5e8ad),
((.up 94 [96, 78, 126]), 0x5e89d),
((.up 94 [96, 126, 30]), 0x5e83d),
((.cycle [94, 96, 126, 128]), 0x808bd),
((.up 95 [96, 91, 87]), 0x2fc5b8af),
((.up 95 [96, 91, 79]), 0x2fc5b89f),
((.up 95 [96, 87, 79]), 0x2fc5789f),
((.low 96 [94, 92, 88, 80, 128, 32]), 0x800bc)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.low 96 [95, 92, 88, 80, 128, 32]), 0x800be),
((.low 96 [95, 94, 92, 88, 80, 32]), 0x5f0bc),
((.up 97 [98, 113, 65]), 0x38c62883),
((.up 97 [99, 113, 65]), 0x38c63883),
((.up 97 [101, 113, 65]), 0x38c65883),
((.up 97 [105, 113, 65]), 0x38c69883),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 102 [101, 98, 110, 118, 70, 38]), 0x3b06e0cd1943104604c),
((.low 102 [101, 104, 98, 118, 70, 38]), 0x3b0680cd1943104604c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0x370680cd1943104604c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x3b06e0d019a3286204c),
((.cycle [102, 110, 118, 126]), 0x3b46e8cd),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.up 104 [103, 112, 72]), 0x34467891),
((.up 104 [102, 112, 72]), 0x34466891),
((.up 104 [100, 112, 72]), 0x34464891),
((.up 106 [110, 74, 42]), 0x1ba3544a855),
((.up 106 [122, 74, 42]), 0x1ea3544a855),
((.low 106 [105, 108, 110, 98, 122, 42]), 0x3d06e0d81aa34862054),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.up 108 [107, 112, 124]), 0x6c8d7),
((.up 108 [106, 112, 124]), 0x6c8d5),
((.up 108 [112, 100, 124]), 0x6c8c9),
((.up 108 [112, 124, 76]), 0x6c899),
((.up 108 [100, 124, 76]), 0x36464899),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.up 110 [109, 112, 126]), 0x6e8db),
((.up 110 [112, 106, 126]), 0x6e8d5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 110 [112, 102, 126]), 0x6e8cd),
((.up 110 [112, 126, 78]), 0x6e89d),
((.up 110 [112, 126, 46]), 0x6e85d),
((.up 111 [112, 109, 107]), 0x37c6d8d7),
((.up 111 [112, 109, 103]), 0x37c6d8cf),
((.up 111 [112, 109, 47]), 0x37c6d85f),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x1001b836068060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x1001bc36068060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x1001bc37068060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x1001bc3706c060),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 116 [124, 100, 84]), 0x3a4648a9),
((.up 116 [124, 100, 52]), 0x3a464869),
((.up 116 [124, 84, 52]), 0x3a454869),
((.low 116 [115, 114, 120, 100, 84, 52]), 0xe91cc32054068),
((.up 118 [126, 102, 54]), 0x3b46686d),
((.up 118 [126, 86, 54]), 0x3b45686d),
((.low 118 [117, 120, 114, 102, 86, 54]), 0xed1d43305606c),
((.low 119 [120, 117, 115, 127, 103, 55]), 0xef1d43986706e),
((.up 122 [124, 126, 106]), 0x7a8d5),
((.up 122 [124, 126, 90]), 0x7a8b5),
((.up 123 [124, 107, 91]), 0x3dc6b8b7),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x1001e83a06c078),
((.low 126 [125, 128, 122, 118, 110, 62]), 0x800fa1e83b06e07c),
((.up 128 [126, 124, 112]), 0x101),
((.up 128 [126, 124, 96]), 0x101),
((.up 128 [126, 112, 96]), 0x101),
((.up 128 [124, 112, 96]), 0x101),
((.up 128 [124, 112, 64]), 0x101),
((.up 128 [124, 96, 64]), 0x101),
((.up 128 [112, 96, 64]), 0x101)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.pair 4 1 32 1), 0x8b),
((.pair 8 1 32 1), 0x93),
((.pair 11 0 32 1), 0x4c018),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 21 0 32 1), 0x5602c),
((.pair 21 0 37 0), 0x1982b02602c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 26 0 32 1), 0x5b036),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 41 0), 0x6a054),
((.pair 32 1 42 0), 0x6b056)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows : List C6Projection.Row := ((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5)))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut (rows0 ++ (rows1 ++ rows2)) (rows3 ++ (rows4 ++ rows5)) (C6Projection.checkJoin cut rows0 (rows1 ++ rows2) rows0OK (C6Projection.checkJoin cut rows1 rows2 rows1OK rows2OK)) (C6Projection.checkJoin cut rows3 (rows4 ++ rows5) rows3OK (C6Projection.checkJoin cut rows4 rows5 rows4OK rows5OK)))
private def store : Replay.Store := C6Projection.mkStore 8 (rows.map Prod.snd)
private def prog : ReplayFast.Prog := ReplayFast.packedGroup 6 0x194071808d015a052c010805b005a000c05d80bd02a6009c000806900ce016402b80128007038c0a5802d00b6033c05a808d0042054409d80830006051404d814302820204002807d0012002c0498155001a0134003809100b2012c0368010800f052c016805b0029001600280e100e604ec0a181410106020406780a9003e018c0ac80e3029600b402d80b5011a00840a880650006051404d80df0222013c07780f3021605740aa8035000e003c02c8039023d001e0aa81590296016c06780b5011a054404d800d006600ec01e8047007e00040228023000d003e0a5802d00b602ac03d800f0122005602b80d70045001e0a980070291004e0508148800304d400181450136050c0a08001018a03e406480ad02a202cc00d8015003a057407780b7014a03b2008c0d50135001e0098007002202640a74007818e0314053400381ea01cc0178137000e026c0028143028201c407180ad01be033c07c8061001202cc044801700be00640738002800f00a402080f5000e009402c8095029201dc04f8027014602b2003c09b009a001a012c0f5000e00a4015803100da012c02d8025029500c6014802b01ea026c09e8073005e00940ab814b006e0174005804b01b201bc0694029829e03d40188073005200bc0ab4029813603d40398007009a050c0a08043027e038c05f80c10106037c043814b01b602f4005805b005a0564014806d0095010e04d80f500e6001c019804d01ba002c0658037008604e408980510186038c0a540298136050c0a08037011e024c0ae808b005100c603a805901ea014c018814900ee027403c8025004101060208137017d010607a809b010a012403980070272019405c814f016a02c4057802b02960544010805b005e055c0198041019a019c0a4805900ee0272017c0cb005d0106006805d00de01ac036804100460364004805500b2024202fc15100fe026a02dc05d00bd015e02c805701a100c602b805b012d006609980188007000c098401d80620072046c0af0119032609c80be803f032400f40df821e021c08640dd827203d4087408781be021a06dc0bf0166042405240d981ea0432069c03301a5035e035804a81a7003402e8040811b04d405f4087817e0304041808d010d02e605c80c08187017406940b7820e03f4089402f826e04040864023805e008a00cc0ff0225005600a80490031007e0848110803300c400c801e814b02b4041808680c7018c093409981320292056c0c1016e030a052c0b90149025e0aa80f7012d010608081050081005e04d801702a1017e02f80ac81ab00dc0aa408181fa040c04040ab818e02ac0ab80d501b6035a03dc157018e02ac004807a81a7003402040ad82ae04040564027804e054a03fc0e5002f005c03f40d182aa03cc04b405980b2046c0aa409b82b603c404d4085800203140ae812d010a03aa056c0c7015602b2066c02f012a012a056c15701a601f406c400782aa002c06280ab000d015600580c90159014e02a8052815b023c0ac4007800e0552029c053012d029e06e81588137056c00080ab025203fc074409580ae016c04b408f812a0552013c14f01c2051c013809a8037023c00d4097818a02ac04b8154813f027c0a44097819a0024068401b814e050c00d4093818e02ac0ab80cb01ad024604e8148810f0244040407b80f6035a00dc01b010d00e608c811d00ce01b401c404b80ca019a012c135016202fa010c093029605440128096803b00840258015003902a605680b30101025601a8038806f00cc01b40838182025405f405f8242048c02f4061824a017e030805f029901fe03f8082800702440548003010103e605780ce81c702c4067c137017d01e6095812e8053041c0404023804600a2003c079019d001600381170009038600381150009000e07d800281bf03e4001400b81c6002a065c0e10015032606f800a8003001c0658000818f001c0648000818b001c06380008157001c0628000815302ac00140958152000a049c001012a001a048c0930005023e0488002811b023c001408b811a000a040c08b000501fe001808100010026005807f001101f6005807d001101ee005807b001101e603c800a80ef01dc005402f805e0022016c02d001100ae01580088043008400440138012004c005401180220022007c009001e002a006c00d0011
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert :
    (ReplayFast.runProg 4 (ReplayFast.evenMask 3) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem close {p : Wedge.Path} {w d : List Nat} (hs : Wedge.Sheet p 6 w d) (hc : Higher.crossings p = 6)
    (sub : C6Projection.root ⊆ d) (hf : ∀ k, cut.testBit k = true → Higher.Six.model p d w (k/2) ≠ (k%2 == 0)) : False := by
  have r := C6Projection.rowsSound hs hc sub cut rows rowsOK hf
  have claims : Replay.Claims (Higher.Six.model p d w) store :=
    C6Projection.mkClaims 8 (rows.map Prod.snd) (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 4 3 good prog cert
  simp at hi
end Case0
namespace Case1
def cut : Nat := 0x1820201020001000a01210001010000026000000101a182460100000402040500
private def rows0 : List C6Projection.Row := [((.pin 0 0), 0x2),
((.pin 0 1), 0x82),
((.pin 12 0), 0x1a),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.low 1 [2, 3, 5, 9, 17, 33]), 0x20401802003),
((.up 6 [8, 14, 22]), 0x5a0740880d),
((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.up 7 [8, 23, 39]), 0xbc0880f),
((.up 8 [7, 6, 72]), 0x1220440780d),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x880300400440700c),
((.up 10 [12, 14, 42]), 0xe815),
((.up 10 [12, 2, 42]), 0xa805),
((.up 11 [12, 15, 43]), 0xf817),
((.up 11 [12, 3, 43]), 0xb807),
((.up 11 [12, 27, 43]), 0x1b817),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x46010014),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x46010016),
((.endpt 11 7), 0x8c911),
((.up 13 [14, 29, 77]), 0x1360ec0e81b),
((.up 13 [15, 29, 77]), 0x1360ec0f81b),
((.up 13 [29, 45, 77]), 0x13616c1d81b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x8d05a0740780e01b),
((.cycle [13, 15, 77, 79]), 0x13e26c0f81b),
((.up 16 [15, 12, 8]), 0x840f811),
((.up 16 [14, 12, 8]), 0x840e811),
((.up 16 [12, 8, 32]), 0x10811),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [23, 27, 3]), 0x6e0bc13807)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.up 19 [23, 27, 51]), 0xce0dc17827),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.up 21 [22, 23, 29]), 0x760bc1682b),
((.up 21 [22, 23, 53]), 0xd60bc1682b),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.endpt 21 11), 0x96919),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.endpt 22 11), 0x97919),
((.up 24 [23, 20, 8]), 0x620bc14811),
((.cycle [30, 32, 62, 64]), 0x3d),
((.up 32 [31, 64, 96]), 0x3f),
((.up 32 [24, 64, 96]), 0x31),
((.up 34 [36, 42, 50]), 0x32845),
((.up 34 [36, 42, 2]), 0x22805),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x52064044),
((.endpt 35 11), 0xa4919),
((.low 37 [38, 33, 45, 53, 5, 101]), 0xa50ca0d41682604b),
((.endpt 36 12), 0xa591b),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x14e19c1b82f00e),
((.low 39 [40, 37, 35, 55, 7, 103]), 0x14e19c1b82500e),
((.endpt 38 11), 0xa7919),
((.up 41 [42, 43, 57]), 0x39853),
((.low 43 [44, 41, 35, 59, 11, 107]), 0x1561ac1d829016),
((.endpt 42 11), 0xab919),
((.up 47 [45, 43, 39]), 0x2f85b),
((.up 49 [50, 51, 113]), 0x1c619c32863),
((.up 49 [50, 53, 113]), 0x1c61ac32863),
((.up 49 [50, 57, 113]), 0x1c61cc32863),
((.up 49 [51, 53, 113]), 0x1c61ac33863),
((.up 49 [51, 57, 113]), 0x1c61cc33863),
((.up 49 [53, 57, 113]), 0x1c61cc35863)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.low 49 [50, 51, 53, 57, 33, 17]), 0xb10720d419832063),
((.endpt 48 0), 0xb1903),
((.up 53 [49, 37, 21]), 0xd618c2582b),
((.up 54 [62, 38, 118]), 0x3b43684d),
((.up 59 [57, 43, 27]), 0x1dc39837),
((.up 64 [62, 56, 32]), 0x71),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803),
((.up 68 [72, 84, 100]), 0x1922a448889),
((.up 77 [78, 79, 13]), 0x13e2744d81b),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x3985b0ae14e28843026),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x15229844028),
((.up 94 [93, 96, 90]), 0x5e8bb),
((.up 94 [96, 90, 86]), 0x5e8ad),
((.up 94 [96, 90, 78]), 0x5e89d),
((.up 95 [96, 91, 127]), 0x5f8b7),
((.low 96 [95, 94, 92, 88, 80, 128]), 0x5f0bc),
((.up 97 [101, 113, 65]), 0x38c65883),
((.up 108 [107, 112, 124]), 0x6c8d7),
((.up 109 [110, 125, 77]), 0x1f63746d89b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.up 111 [112, 109, 127]), 0x6f8db),
((.up 111 [112, 127, 47]), 0x6f85f),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x6f0d8),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x6f0dc),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.up 118 [120, 102, 54]), 0x3b46686d),
((.up 119 [120, 127, 103]), 0x778cf),
((.up 119 [120, 127, 87]), 0x778af),
((.up 119 [120, 127, 55]), 0x7786f),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x76070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x77070),
((.up 123 [124, 127, 91]), 0x7b8b7),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x1f43d86f0be),
((.pair 4 1 32 1), 0x8b),
((.pair 8 1 32 1), 0x93),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 21 0 32 1), 0x5602c),
((.pair 22 0 32 1), 0x5702e),
((.pair 26 0 32 1), 0x5b036),
((.pair 32 1 37 0), 0x6604c),
((.hole 1), 0x81042004),
((.firstc true 0 1), 0x295205),
((.hole 2), 0x81843006),
((.incc true 1 2 2), 0x150295a07),
((.hole 4), 0x10508a),
((.incc true 2 3 4), 0x155aa0a0b),
((.stayc true 3 3), 0x2b5557),
((.hole 8), 0x109092),
((.incc true 4 4 8), 0x1602b5a13),
((.stayc true 5 4), 0x2ca581),
((.hole 13), 0x8704e01c),
((.stayc true 6 4), 0x2d4595),
((.incc true 6 5 13), 0x16aacaa1d),
((.hole 14), 0x8784f01e),
((.stayc true 7 4), 0x2de5a9),
((.stayc true 7 5), 0x2df5ab)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.incc true 7 5 14), 0x16fad4a1f),
((.incc true 7 6 14), 0x1702d5a1f),
((.hole 16), 0x1110a2),
((.incc true 8 5 16), 0x174adea23),
((.incc true 8 6 16), 0x1752dfa23),
((.incc true 8 7 16), 0x175ae0a23),
((.stayc true 9 5), 0x2f35d3),
((.stayc true 9 6), 0x2f45d5),
((.stayc true 9 7), 0x2f55d7),
((.stayc true 10 5), 0x2fd5e7),
((.stayc true 10 6), 0x2fe5e9),
((.stayc true 10 7), 0x2ff5eb),
((.stayc true 11 5), 0x3075fb),
((.stayc true 11 6), 0x3085fd),
((.stayc true 11 7), 0x3095ff),
((.stayc true 12 5), 0x31160f),
((.stayc true 12 6), 0x312611),
((.stayc true 12 7), 0x313613),
((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.stayc true 13 7), 0x31d627),
((.hole 28), 0x8e85d03a),
((.stayc true 14 6), 0x326639),
((.incc true 14 6 28), 0x19331ba3b),
((.stayc true 14 7), 0x32763b),
((.incc true 14 7 28), 0x193b1ca3b),
((.stayc true 15 6), 0x33064d),
((.stayc true 15 7), 0x33164f),
((.stayc true 16 6), 0x33a661),
((.stayc true 16 7), 0x33b663),
((.stayc true 17 6), 0x344675),
((.stayc true 17 7), 0x345677)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.stayc true 18 6), 0x34e689),
((.stayc true 18 7), 0x34f68b),
((.stayc true 19 6), 0x35869d),
((.stayc true 19 7), 0x35969f),
((.stayc true 20 6), 0x3626b1),
((.stayc true 20 7), 0x3636b3),
((.stayc true 21 6), 0x36c6c5),
((.stayc true 21 7), 0x36d6c7),
((.hole 44), 0x9686d05a),
((.stayc true 22 7), 0x3776db),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 7), 0x3816ef),
((.hole 49), 0x99072064),
((.stayc true 24 7), 0x38b703),
((.incc true 24 8 49), 0x1c6381a65),
((.hole 50), 0x99873066),
((.stayc true 25 8), 0x396719),
((.incc true 25 8 50), 0x1cb38ba67),
((.incc true 25 9 50), 0x1cbb8ca67),
((.hole 52), 0x9a87506a),
((.stayc true 26 9), 0x3a172f),
((.incc true 26 9 52), 0x1d0b96a6b),
((.incc true 26 10 52), 0x1d1397a6b),
((.stayc true 27 9), 0x3ab743),
((.stayc true 27 10), 0x3ac745),
((.hole 56), 0x9c879072),
((.stayc true 28 10), 0x3b6759),
((.incc true 28 10 56), 0x1db3aba73),
((.stayc true 29 10), 0x3c076d),
((.stayc true 30 10), 0x3ca781),
((.stayc true 31 10), 0x3d4795),
((.capc true), 0x7a9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows : List C6Projection.Row := ((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5)))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut (rows0 ++ (rows1 ++ rows2)) (rows3 ++ (rows4 ++ rows5)) (C6Projection.checkJoin cut rows0 (rows1 ++ rows2) rows0OK (C6Projection.checkJoin cut rows1 rows2 rows1OK rows2OK)) (C6Projection.checkJoin cut rows3 (rows4 ++ rows5) rows3OK (C6Projection.checkJoin cut rows4 rows5 rows4OK rows5OK)))
private def store : Replay.Store := C6Projection.mkStore 8 (rows.map Prod.snd)
private def prog : ReplayFast.Prog := ReplayFast.packedGroup 6 0xaa015c02c808b00ee032c064803701b6031c03a801700020374021802b004a0144030806b00e20124026800d00d200e40408041007e035c00780ab00be01b4008400180ee036c00b80cb018e00dc01d80d301a2000c06680a5000e029c00080830142012c028806b003600d406c8019009e01a400a8013008a011c03980328003000404280d301a2007401480270042007c005800902ae03cc07680e701c603540178005011a00b401180a2805f0354004815701e603b407380e3026202f405c80b30152027c017808f004702bc07080b501ca048407580df006203c2005c023010d001e0588007019d002604c8095012e00240ad803d00a6002a027c037009e032a016c0d50182048405a80af0136028c04f80ad005a0014037400b80f201f4005809c80730194033400d81b6003401c402f81aa030409080b5015e00bc04780a2809f0314063806701b5012602780da807b026404a80970012056c029803d00c5004602e805b002100f6048807b001500e601e80da800f024c00380b680330064024402f8182048405a80af0136027c056802f00dd00de06180ca80330064027401d807200740134021804200dc014403d807a01fa037c0bf0176044a036c06d011201ba015c03b004a00a200dc02b0035021e077808701d1002e005817280c7018c0b340918122059a031c06302bd027604e815e812302440ac406380c6056204ec09d02b102ce0598104815f02bc08240ad815a0412054c0a901f5027e04f80fa815302a407a40a3814603d206fc0df025502fe05f812a81e303c40a8409182d60242079c153029d03c60aa814c81db052c0a340eb82920512073c143027d03960a0813c81c704ec09b40e1827204d206fc133024d03060968126817f04bc09240bd8252048a05dc11f023102e608e8116816b046c08a40b38222042a057c10f021102b608681068153040c07c40a381fe03e204fc10101ed026e07e80f680c7018c04d409d82d2026e0b2815c812305840ae408781e603c4048808701ce0392048c0ed01d5021e07180e08087010c06e400f801e0272033c01700cd01de06280ca8087036c000809701aa010c04d40758182021c06f405380a601d403b815f02ce05cc0b1816b0017002c0b74083813e028c048407f802e0132032c0b301690046008807e8017002c0bb4063815205b2008c083002100ce019806500c502a60b88175001705e40bd817f02f9002600580bf0011026600580bd0011025e00580bb0011025600580b90011001e0578006812702b40034003801602a400140918132001a002c007012e0012047c007012a0012046c00701260012007c091001d0006001808f00010216001808d00010206042800880ff0204004407d801201fc005407b801201f40054079801201ec0054077801201e40054075801201dc0054053801201d4005400d80a6003201dc03b001900e601c800c806f00dc0064035800a00d4003403380660012018c0050062001a017c005005e001a016c005005a001a00dc01b001900660068019001d005e00b800c802b0054006401380260032008c0110001
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert :
    (ReplayFast.runProg 4 (ReplayFast.evenMask 16) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem close {p : Wedge.Path} {w d : List Nat} (hs : Wedge.Sheet p 6 w d) (hc : Higher.crossings p = 6)
    (sub : C6Projection.root ⊆ d) (hf : ∀ k, cut.testBit k = true → Higher.Six.model p d w (k/2) ≠ (k%2 == 0)) : False := by
  have r := C6Projection.rowsSound hs hc sub cut rows rowsOK hf
  have claims : Replay.Claims (Higher.Six.model p d w) store :=
    C6Projection.mkClaims 8 (rows.map Prod.snd) (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 4 16 good prog cert
  simp at hi
end Case1
namespace Case2
def cut : Nat := 0x1220200000400000a410110010100000001010000012120021001000142000100
private def rows0 : List C6Projection.Row := [((.pin 0 0), 0x2),
((.pin 0 1), 0x82),
((.pin 12 0), 0x1a),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.low 1 [2, 3, 5, 9, 17, 33]), 0x2041081101201401802003),
((.low 2 [4, 6, 10, 18, 34, 66]), 0x4104204404805006005),
((.up 6 [8, 2, 38]), 0x4406805),
((.up 6 [8, 22, 38]), 0xb40880d),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.cycle [7, 8, 71, 72]), 0x12223c0880f),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x2200440700c),
((.up 10 [12, 2, 42]), 0xa805),
((.up 10 [12, 26, 42]), 0x1a815),
((.up 10 [12, 42, 74]), 0x4a815),
((.up 11 [12, 3, 43]), 0x15c0b807),
((.up 11 [12, 27, 43]), 0x15c1b817),
((.up 11 [12, 27, 75]), 0x25c1b817),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x4601c014),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x4601c016),
((.endpt 11 7), 0x8c911),
((.up 13 [14, 29, 77]), 0x1360ec0e81b),
((.up 13 [29, 45, 77]), 0x13616c1d81b),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 22, 82]), 0x14a0b414825),
((.up 18 [22, 26, 2]), 0x6a0b412805),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [23, 27, 3]), 0x6e0bc13807),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x940a80d00e014824)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.low 20 [19, 24, 28, 4, 52, 84]), 0x940a80d00e014826),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x12c0d80b41200c),
((.endpt 21 11), 0x96919),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x4b85706e07c0bc1300e),
((.endpt 22 11), 0x97919),
((.endpt 22 19), 0x97929),
((.up 28 [27, 32, 12]), 0x1c837),
((.up 28 [27, 20, 12]), 0xe41b829),
((.up 28 [26, 32, 12]), 0x1c835),
((.up 28 [26, 20, 12]), 0xe41a829),
((.up 28 [32, 20, 12]), 0x1c829),
((.up 31 [32, 27, 23]), 0xfc1b82f),
((.up 31 [32, 27, 63]), 0x1fc1f837),
((.up 31 [32, 23, 63]), 0x1fc1f82f),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x2802001f038),
((.endpt 31 11), 0xa0919),
((.up 34 [36, 38, 42]), 0x24845),
((.up 34 [36, 42, 2]), 0x12422805),
((.cycle [34, 38, 42, 46]), 0x2e845),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x1481901a024844),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x14819012423044),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x1480d012423044),
((.endpt 35 11), 0xa4919),
((.endpt 35 19), 0xa4929),
((.low 38 [40, 34, 46, 54, 6, 102]), 0xa60cc0d81702200c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0xa60cc0b81282200c),
((.endpt 37 11), 0xa6919),
((.endpt 37 19), 0xa6929),
((.endpt 37 35), 0xa6949),
((.up 39 [37, 35, 47]), 0xbe13c25847)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 39 [37, 35, 7]), 0x9e12c2380f),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x5386706e0bc13c2300e),
((.up 42 [41, 34, 10]), 0x14c22815),
((.low 42 [44, 46, 34, 58, 10, 106]), 0xaa0d40e817022014),
((.endpt 41 1), 0xaa905),
((.up 43 [47, 35, 107]), 0x1ae17c2b847),
((.low 43 [44, 41, 47, 35, 59, 107]), 0x5586b0760bc15c29046),
((.up 46 [48, 42, 38]), 0x3085d),
((.up 46 [42, 38, 14]), 0x2e81d),
((.up 47 [48, 45, 39]), 0xc217c2d84f),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 63]), 0xfe1842f857),
((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [48, 39, 111]), 0x1be1842f84f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.low 48 [46, 44, 40, 64, 16, 112]), 0x1601c02003085c),
((.low 48 [47, 46, 44, 40, 16, 112]), 0x1601c01842f05c),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 19), 0xb0929),
((.endpt 47 35), 0xb0949),
((.endpt 47 37), 0xb094d),
((.endpt 47 38), 0xb094f),
((.endpt 47 42), 0xb0957),
((.up 49 [50, 51, 113]), 0x1c619c32863),
((.up 49 [50, 53, 113]), 0x1c61ac32863),
((.up 49 [50, 57, 113]), 0x1c61cc32863),
((.up 49 [51, 53, 113]), 0x1c61ac33863),
((.up 49 [51, 57, 113]), 0x1c61cc33863),
((.up 49 [53, 57, 113]), 0x1c61cc35863),
((.up 50 [49, 52, 34]), 0xd219431845),
((.up 51 [52, 49, 59]), 0xee1a433863)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.up 51 [52, 49, 35]), 0xd219c31847),
((.low 52 [51, 50, 56, 60, 36, 116]), 0xb40e80d219832048),
((.endpt 51 0), 0xb4903),
((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.up 59 [63, 43, 123]), 0x1ee1fc3b857),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x2fc3f84007f0ec1b82f03e),
((.endpt 62 31), 0xbf941),
((.up 64 [63, 48, 32]), 0x2043f861),
((.up 64 [62, 48, 32]), 0x2043e861),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803),
((.up 68 [72, 84, 100]), 0x1922a448889),
((.up 71 [72, 87, 103]), 0x19e2bc4888f),
((.up 72 [68, 104, 8]), 0x1a224444811),
((.up 75 [79, 91, 107]), 0x1ae2dc4f897),
((.low 75 [76, 73, 79, 67, 91, 11]), 0x5b09e12e24843016),
((.up 77 [78, 79, 13]), 0x13e2744d81b),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x5d09e13826c4908a),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.low 84 [82, 88, 92, 68, 116, 20]), 0xe815229044028),
((.low 90 [92, 94, 82, 74, 122, 26]), 0x7a0bc16a2904a034),
((.up 94 [93, 96, 126]), 0x5e8bb),
((.up 94 [93, 90, 126]), 0x2f45d8b5),
((.up 94 [96, 90, 126]), 0x5e8b5),
((.up 94 [96, 78, 126]), 0x5e89d),
((.up 94 [90, 78, 126]), 0x2f45a89d),
((.low 96 [95, 94, 92, 88, 80, 128]), 0xbc),
((.up 97 [98, 113, 65]), 0x38c62883),
((.up 97 [99, 113, 65]), 0x38c63883)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 97 [101, 113, 65]), 0x38c65883),
((.up 97 [105, 113, 65]), 0x38c69883),
((.up 97 [113, 65, 33]), 0x38c41843),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0d019231862088),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.up 104 [103, 120, 72]), 0x34467891),
((.up 104 [102, 120, 72]), 0x34466891),
((.up 104 [100, 112, 72]), 0x1c234464891),
((.up 104 [100, 120, 72]), 0x34464891),
((.up 104 [112, 120, 72]), 0x38468891),
((.low 107 [105, 111, 99, 123, 75, 43]), 0x3d86f0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.cycle [107, 108, 123, 124]), 0x3dc6c8d7),
((.up 108 [107, 106, 124]), 0x3646b8d5),
((.up 108 [107, 112, 124]), 0x3846c8d7),
((.up 108 [107, 100, 124]), 0x3646b8c9),
((.up 108 [112, 100, 124]), 0x3846c8c9),
((.up 110 [112, 126, 46]), 0x3846e85d),
((.up 111 [112, 107, 127]), 0x1fe3846f8d7),
((.up 111 [112, 103, 127]), 0x1fe3846f8cf),
((.up 111 [107, 103, 127]), 0x1fe37c6b8cf),
((.up 111 [107, 127, 79]), 0x1fe37c6b89f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.low 112 [110, 108, 104, 128, 80, 48]), 0xe11b836068060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0xe11bc37068060),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 116 [120, 124, 100]), 0x748c9),
((.up 116 [120, 124, 84]), 0x748a9),
((.up 116 [120, 124, 52]), 0x74869),
((.up 116 [120, 100, 84]), 0x3a4648a9),
((.up 116 [124, 100, 84]), 0x3a4648a9),
((.up 118 [120, 126, 102]), 0x768cd),
((.up 118 [120, 126, 54]), 0x7686d),
((.up 119 [120, 127, 103]), 0x3fc778cf),
((.up 119 [120, 127, 87]), 0x3fc778af),
((.up 119 [120, 127, 55]), 0x3fc7786f),
((.up 119 [120, 103, 87]), 0x3bc678af),
((.up 119 [120, 87, 55]), 0x3bc5786f),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x3b0740d0),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x3b8740d0),
((.low 120 [119, 118, 128, 104, 88, 56]), 0x3b8760d0),
((.up 122 [124, 126, 90]), 0x7a8b5),
((.up 122 [124, 90, 58]), 0x3d45a875),
((.up 123 [124, 127, 107]), 0x3fc7b8d7),
((.up 123 [124, 127, 91]), 0x3fc7b8b7),
((.up 123 [127, 107, 91]), 0x1fe3dc6b8b7),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x3d0740d8),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x3d87a0e8),
((.up 125 [126, 127, 93]), 0x3fc7d8bb),
((.up 126 [122, 118, 94]), 0x3d4768bd),
((.low 126 [128, 122, 118, 110, 94, 62]), 0xf41d83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0xfa1e83b05e07c),
((.up 127 [125, 119, 111]), 0x1fe3ec778df),
((.up 127 [119, 111, 63]), 0x1fe3bc6f87f),
((.low 127 [128, 123, 119, 111, 95, 63]), 0xff1ec3b86f07e),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 21 0 32 1), 0x2c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 26 0 32 1), 0x5b036),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 47 0), 0x70060),
((.pair 32 1 62 0), 0x7f07e),
((.hole 1), 0x81042004),
((.firstc true 0 1), 0x295205),
((.hole 2), 0x81843006),
((.incc true 1 2 2), 0x150295a07),
((.hole 4), 0x8284500a),
((.incc true 2 3 4), 0x155aa0a0b),
((.stayc true 3 3), 0x2b5557),
((.hole 8), 0x84849012),
((.incc true 4 4 8), 0x1602b5a13),
((.stayc true 5 4), 0x2ca581),
((.hole 13), 0x8704e01c),
((.stayc true 6 4), 0x2d4595),
((.incc true 6 5 13), 0x16aacaa1d),
((.hole 14), 0x10f09e),
((.stayc true 7 4), 0x2de5a9),
((.stayc true 7 5), 0x2df5ab),
((.incc true 7 5 14), 0x16fad4a1f),
((.incc true 7 6 14), 0x1702d5a1f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.hole 16), 0x88851022),
((.incc true 8 5 16), 0x174adea23),
((.incc true 8 6 16), 0x1752dfa23),
((.incc true 8 7 16), 0x175ae0a23),
((.stayc true 9 5), 0x2f35d3),
((.stayc true 9 6), 0x2f45d5),
((.stayc true 9 7), 0x2f55d7),
((.stayc true 10 5), 0x2fd5e7),
((.stayc true 10 6), 0x2fe5e9),
((.stayc true 10 7), 0x2ff5eb),
((.stayc true 11 5), 0x3075fb),
((.stayc true 11 6), 0x3085fd),
((.stayc true 11 7), 0x3095ff),
((.stayc true 12 5), 0x31160f),
((.stayc true 12 6), 0x312611),
((.stayc true 12 7), 0x313613),
((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.stayc true 13 7), 0x31d627),
((.hole 28), 0x8e85d03a),
((.stayc true 14 6), 0x326639),
((.incc true 14 6 28), 0x19331ba3b),
((.stayc true 14 7), 0x32763b),
((.incc true 14 7 28), 0x193b1ca3b),
((.stayc true 15 6), 0x33064d),
((.stayc true 15 7), 0x33164f),
((.stayc true 16 6), 0x33a661),
((.stayc true 16 7), 0x33b663),
((.stayc true 17 6), 0x344675),
((.stayc true 17 7), 0x345677),
((.stayc true 18 6), 0x34e689),
((.stayc true 18 7), 0x34f68b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.stayc true 19 6), 0x35869d),
((.stayc true 19 7), 0x35969f),
((.stayc true 20 6), 0x3626b1),
((.stayc true 20 7), 0x3636b3),
((.stayc true 21 6), 0x36c6c5),
((.stayc true 21 7), 0x36d6c7),
((.hole 44), 0x12d05a),
((.stayc true 22 7), 0x3776db),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 7), 0x3816ef),
((.hole 49), 0x99072064),
((.stayc true 24 7), 0x38b703),
((.incc true 24 8 49), 0x1c6381a65),
((.hole 50), 0x99873066),
((.stayc true 25 8), 0x396719),
((.incc true 25 8 50), 0x1cb38ba67),
((.incc true 25 9 50), 0x1cbb8ca67),
((.hole 52), 0x9a87506a),
((.stayc true 26 9), 0x3a172f),
((.incc true 26 9 52), 0x1d0b96a6b),
((.incc true 26 10 52), 0x1d1397a6b),
((.stayc true 27 9), 0x3ab743),
((.stayc true 27 10), 0x3ac745),
((.hole 56), 0x9c879072),
((.stayc true 28 10), 0x3b6759),
((.incc true 28 10 56), 0x1db3aba73),
((.stayc true 29 10), 0x3c076d),
((.stayc true 30 10), 0x3ca781),
((.stayc true 31 10), 0x3d4795),
((.capc true), 0x7a9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows : List C6Projection.Row := (((rows0 ++ rows1) ++ (rows2 ++ rows3)) ++ ((rows4 ++ rows5) ++ (rows6 ++ (rows7 ++ rows8))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((rows0 ++ rows1) ++ (rows2 ++ rows3)) ((rows4 ++ rows5) ++ (rows6 ++ (rows7 ++ rows8))) (C6Projection.checkJoin cut (rows0 ++ rows1) (rows2 ++ rows3) (C6Projection.checkJoin cut rows0 rows1 rows0OK rows1OK) (C6Projection.checkJoin cut rows2 rows3 rows2OK rows3OK)) (C6Projection.checkJoin cut (rows4 ++ rows5) (rows6 ++ (rows7 ++ rows8)) (C6Projection.checkJoin cut rows4 rows5 rows4OK rows5OK) (C6Projection.checkJoin cut rows6 (rows7 ++ rows8) rows6OK (C6Projection.checkJoin cut rows7 rows8 rows7OK rows8OK))))
private def store : Replay.Store := C6Projection.mkStore 9 (rows.map Prod.snd)
private def prog : ReplayFast.Prog := (.seq (ReplayFast.packedGroup 6 0xae00780e3004a008e03e80a2803f0664047801f014a02cc0c780030152007405380ab009600ac011816101ea03bc0128189006e00fa025c199011e007c00180a9003a02ac02a818901aa0514041815a805b05140a1818900c6064a012c0d5028a020c0ad401d820600740c9401f813e066200ec10300d5000e0018147025e0074007815d018e0194095808f023204e4092812902f2065c04e801f004a016c0c6811b00b2063c033804b0165009606580c902da05840c780b300be017200fc0510352063a00ec1470006003c0ad812f010601e4059818f01ea03ea001c1470332023c00e8081014a014c0c781610006056c08181930026065c008c07702d5000e0528147011e02ac02a802b003e00b40578185000605f40c0814f010605340c980df0316049c00b819700ea025c01280bd010a004406180bf01820232040c09f033101de090816c803b066404781470312035404f80ab0152020c0a0815b020603f403080b5032a01b403b8081003902de0848190806306140c381ad03ba067c0b8814902b2055c0b78031000a031205ac0170315002e05b80bb0016052a041c14d00c2053c09680748077054c0a880828037063401d80e701ca03dc0238195003603f4086404f830a061c02740958332023c087408b831e03d407d408382aa020c0c64087811e042c07681970132028203fc13102d5004e081801280c7069401a4013823e0184009404b80e201b2020c18d0312012c0204029822a04140898009042e02c405c8116802b065c000818301d203940b2802902390036081800d0326018c08f80138326003c07e8199032a025403380a1015201b2006c19300c6022c08f800d01a6065c04481650246066400f80ff021600540d18189028a01fc059818f02da02d40b180eb0026021a03fc07100f20294036807700fe02820d1c0550056068c038807900da020403b411f801e023c0cc408b811603f40ca408b8206064c03180e901ca00540078199011e022c05480a1020e026c08f408b832601b4033819702ca022c0078199011e03fc05080ab00ee020400e411f832e059408f41a981ea03ea029c05300410336007815a8197032c066805c834b01cc035408381060652025c04b01ed050607f81a48173050405c800a81ef03dc0c64029805206420d2c14d02b5068e017802a809f06b40ee819f02e2055a020c04f008100d60298034806f00dc0c540f7807603da062c1a90346073a059c0510041028e03581928113065c09280b280230314008401d81460072017c02f0039004e0448012827b06ac09e81a48017002c1174117822e088a0a0c1410445045e08b821a8297052c10d41418282085208bc1170429052e0a58214833b06740e0417182e207020b7c16f038105a60b481b682af055c0db416982d206c20acc159036106be0d781e6835306a40f341c3838608320a0c22702810716107820a8387084410441bf840e080a0dec205040106ee0ff81fa837307f40fc41b583ee07ca0d9c1f503e106be0f781e2835b07a40f141a983d607820d3c1e503bd068e0ed81d4834307640e9419f83ae07420cec1cd038d05c60e581c482df07240e14169837e06d20acc1bb0369055e0de81b2829306e40d94117822e05220a5c2250293088410c4141843a086209ec1af035a050409e81a3034105060d481a6827b067c0ce4027809a009a097c1930252037a071c12901c503b607380e5032a04bc076413182e2056a087c09f033103760cb816901d2039406e81330239035606a8192821b0544087410982ce05b206ac0d5021100fe01f81888203064c0a180de81af03d40c74035806a00fa063c159018e0632059c0b3032d026604c80e701ca025c04a80d681c7039407180d502960404086410781ce039404f80a1019e025404c80d7820e066a02cc0d70329015e02c80570336054c0c6408380ce0064041412d802e062a088c1530279035e0ab80d68213064c07280e30292040c08440f1830605fc078410b81ce03940ca813101d9041e0ca80ed82a203f408840d781ce03940ca80fd01ad037e07280e301be064a06bc0d7021d022e07480e50115037e083800d021502d607681888117022c09a811e805300a406f40b381d203940b2812d023d02c605880b3016a086c111822f043e089c005c00b045504fe0b0816c827b003c0ae4021804200aa07bc019008d009e013802c81e303c407b80e080d70184035413b82de038209bc14302b5046e07a80fa823304ac09b404180760102005c00b0465045e114822d0462002e11a8237047608e2004c00b0282002208ac00b027e0022089c00b027a0022082c00b02760022007c11b001d040e08c800e8203045c00740ff822a003a07ec113001d000e0058105000503a600581030005039e00581010005039600580ff0005038e00580fd0005001e074800681c3039c0034005800e039400240db800e038c00240d9800e0384002400d801e036c00640d781b2003a06ac0d7001d000600180d50001034e00180d3000103060608008817f02fc00440bd817a002205dc0090176002a05cc0090172002a05bc009016e002a05ac009016a002a059c0090166002a058c0090162002a019c0050066001a018c0050062001a00ec01d0019006e006801b001d006600c800c802f005c0064015802a0032008c0110001) (ReplayFast.packedGroup 5 0x7d818b01ea063c059804500e201e4000814700590006001818b002e003c00080d302fa06040c1817f019a04bc03f814f01060184092812900860244036819700720014034813c8007066400180cf004e001c0c78021014a01e4024808f00160024109800101a605f40c0818302fe028404381070136024c0cb8011002a05940c880d9038606f40bd81b902a6055402b81b3031a006c01880190312011c012803d001a04f2008c199011e009c003818f00420294083800b01ba03c407d40078022001c0c880030332033c0058147028a004c0cb816502160074099817b02a6055402b8040803b002c0098197004606640a38007000603440b0808f005200540ba8177026a057c05080a9003900460cc8161011e002c008816d02d602940908107032d001e0058199000605840848023028a06240a1814701a2009c0c1817f00260374014817302ea04ec00380a300e201cc059801f007d00a607980f90051004e011814303260664047800b020e026400980ad0076057a014c18302fe0382011c1430326051c0cc808f0046020a013c02700a2063a013c00b00aa01340c48191028a00ba005c1990006033c0cd40058012084c0e281bf037606d40c28187004e001406c803100160562013c185030e002410981c5037e06ec0da81ed034e06840ce816902ae013c06d800b82e206cc0cf81b903ba06f40d780330385002608a81050226002410b80290162002a001c003033600ac0768089004e00d4097806700c201bc03880b3011500d60a180a300e202cc06b80fa804f051c013402f82ce04fa013c0ed0222009c0c6818b0032005c017402b812a0294059818f01ea03ea008c0b3031e058400880b6804f02cc0c780f501f5007e01b80ee802302cc013818f032e058400840038006007c015808f001e046409480a300e202cc0c780f501f500ae001801f0056062402580fb031603d401a818e8097003c03d8073014604a409b80830201))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert :
    (ReplayFast.runProg 5 (ReplayFast.evenMask 16) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem close {p : Wedge.Path} {w d : List Nat} (hs : Wedge.Sheet p 6 w d) (hc : Higher.crossings p = 6)
    (sub : C6Projection.root ⊆ d) (hf : ∀ k, cut.testBit k = true → Higher.Six.model p d w (k/2) ≠ (k%2 == 0)) : False := by
  have r := C6Projection.rowsSound hs hc sub cut rows rowsOK hf
  have claims : Replay.Claims (Higher.Six.model p d w) store :=
    C6Projection.mkClaims 9 (rows.map Prod.snd) (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 5 16 good prog cert
  simp at hi
end Case2
namespace Case3
def cut : Nat := 0xa20201020001000801000000010000020000010001a102520000000102000100
private def rows0 : List C6Projection.Row := [((.pin 0 0), 0x2),
((.pin 0 1), 0x82),
((.pin 12 0), 0x1a),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 1), 0x90),
((.up 10 [12, 14, 42]), 0xe815),
((.up 10 [12, 2, 42]), 0xa805),
((.up 10 [12, 26, 42]), 0x1a815),
((.up 11 [12, 15, 43]), 0xf817),
((.up 11 [12, 3, 43]), 0xb807),
((.up 11 [12, 27, 43]), 0x1b817),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x4601c014),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x4601c016),
((.up 13 [14, 29, 77]), 0x1360ec0e81b),
((.up 13 [15, 29, 77]), 0x1360ec0f81b),
((.up 13 [29, 45, 77]), 0x13616c1d81b),
((.up 28 [27, 32, 12]), 0x1c837),
((.up 28 [26, 32, 12]), 0x1c835),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x148),
((.endpt 35 11), 0xa4919),
((.up 49 [50, 51, 113]), 0x1c619c32863),
((.up 49 [50, 53, 113]), 0x1c61ac32863),
((.up 49 [50, 57, 113]), 0x1c61cc32863),
((.up 49 [51, 53, 113]), 0x1c61ac33863),
((.up 49 [51, 57, 113]), 0x1c61cc33863),
((.up 49 [53, 57, 113]), 0x1c61cc35863),
((.up 60 [64, 28, 124]), 0x3c839),
((.up 64 [60, 48, 32]), 0x3c861),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.up 77 [78, 79, 13]), 0x13e2744d81b),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.up 80 [79, 72, 112]), 0x2844f891),
((.up 80 [78, 72, 112]), 0x2844e891),
((.up 110 [109, 112, 126]), 0x6e8db),
((.up 111 [112, 109, 127]), 0x6f8db),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x1001bc37050060),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 122 [124, 126, 90]), 0x7a8b5),
((.up 123 [124, 127, 91]), 0x7b8b7),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x2003d87a078),
((.up 128 [127, 126, 112]), 0x101),
((.up 128 [127, 124, 120]), 0x101),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b),
((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 25 0 32 1), 0x5a034),
((.pair 26 0 32 1), 0x5b036),
((.hole 1), 0x81042004),
((.firstc true 0 1), 0x295205),
((.hole 2), 0x81843006),
((.incc true 1 2 2), 0x150295a07),
((.hole 4), 0x8284500a),
((.incc true 2 3 4), 0x155aa0a0b),
((.stayc true 3 3), 0x2b5557)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.hole 8), 0x84849012),
((.incc true 4 4 8), 0x1602b5a13),
((.stayc true 5 4), 0x2ca581),
((.hole 13), 0x8704e01c),
((.stayc true 6 4), 0x2d4595),
((.incc true 6 5 13), 0x16aacaa1d),
((.hole 14), 0x8784f01e),
((.stayc true 7 4), 0x2de5a9),
((.stayc true 7 5), 0x2df5ab),
((.incc true 7 5 14), 0x16fad4a1f),
((.incc true 7 6 14), 0x1702d5a1f),
((.hole 16), 0x88851022),
((.incc true 8 5 16), 0x174adea23),
((.incc true 8 6 16), 0x1752dfa23),
((.incc true 8 7 16), 0x175ae0a23),
((.stayc true 9 5), 0x2f35d3),
((.stayc true 9 6), 0x2f45d5),
((.stayc true 9 7), 0x2f55d7),
((.stayc true 10 5), 0x2fd5e7),
((.stayc true 10 6), 0x2fe5e9),
((.stayc true 10 7), 0x2ff5eb),
((.stayc true 11 5), 0x3075fb),
((.stayc true 11 6), 0x3085fd),
((.stayc true 11 7), 0x3095ff),
((.stayc true 12 5), 0x31160f),
((.stayc true 12 6), 0x312611),
((.stayc true 12 7), 0x313613),
((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.stayc true 13 7), 0x31d627),
((.hole 28), 0x8e85d03a),
((.stayc true 14 6), 0x326639)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.incc true 14 6 28), 0x19331ba3b),
((.stayc true 14 7), 0x32763b),
((.incc true 14 7 28), 0x193b1ca3b),
((.stayc true 15 6), 0x33064d),
((.stayc true 15 7), 0x33164f),
((.stayc true 16 6), 0x33a661),
((.stayc true 16 7), 0x33b663),
((.stayc true 17 6), 0x344675),
((.stayc true 17 7), 0x345677),
((.stayc true 18 6), 0x34e689),
((.stayc true 18 7), 0x34f68b),
((.stayc true 19 6), 0x35869d),
((.stayc true 19 7), 0x35969f),
((.stayc true 20 6), 0x3626b1),
((.stayc true 20 7), 0x3636b3),
((.stayc true 21 6), 0x36c6c5),
((.stayc true 21 7), 0x36d6c7),
((.hole 44), 0x9686d05a),
((.stayc true 22 7), 0x3776db),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 7), 0x3816ef),
((.hole 49), 0x99072064),
((.stayc true 24 7), 0x38b703),
((.incc true 24 8 49), 0x1c6381a65),
((.hole 50), 0x99873066),
((.stayc true 25 8), 0x396719),
((.incc true 25 8 50), 0x1cb38ba67),
((.incc true 25 9 50), 0x1cbb8ca67),
((.hole 52), 0x9a87506a),
((.stayc true 26 9), 0x3a172f),
((.incc true 26 9 52), 0x1d0b96a6b),
((.incc true 26 10 52), 0x1d1397a6b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.stayc true 27 9), 0x3ab743),
((.stayc true 27 10), 0x3ac745),
((.hole 56), 0x9c879072),
((.stayc true 28 10), 0x3b6759),
((.incc true 28 10 56), 0x1db3aba73),
((.stayc true 29 10), 0x3c076d),
((.stayc true 30 10), 0x3ca781),
((.stayc true 31 10), 0x3d4795),
((.capc true), 0x7a9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows : List C6Projection.Row := ((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4)))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut (rows0 ++ rows1) (rows2 ++ (rows3 ++ rows4)) (C6Projection.checkJoin cut rows0 rows1 rows0OK rows1OK) (C6Projection.checkJoin cut rows2 (rows3 ++ rows4) rows2OK (C6Projection.checkJoin cut rows3 rows4 rows3OK rows4OK)))
private def store : Replay.Store := C6Projection.mkStore 8 (rows.map Prod.snd)
private def prog : ReplayFast.Prog := ReplayFast.packedGroup 5 0x290056004c00c806f00e2016401780390076001c0188001007a018c033806900ca003c00e801b002a0044005800901d2024c0478089010601ac0368017000a000c00f800d00a5005e035806d001203a4049808f0112020c061807500c2017402a8051004200fc006c05b00fe017c04280b3011601f40118090800f0034003806b00da00240748093011e022404180c300ea018402e8001007a018c033806900ca003c00d801d0022005402a800b802e0122004c0450082010c00480ed004e00b4005401f80d601b403c80b300be016c026805300a2015c00f80050049002e01980370016013a010c06b00da01e4059805f00b6008401f8052804f01140208043001203b40168047009600d4005402180f202cc02f805b009a014402b80210049003e007801a802b005400e402580ee01cc0524013804e004a00cc019004a0072024c081009201ea005c00b0209011e02380f88097012c07c4047808e03c2027c04f01e1012e02580ea808f011c075404f809e03aa02ec05d012d016e02d809680af015c04b405580aa0232028c0510119015602a808680a7014c043407d80fa02f203bc0770179024604880e2809703f4025409381ca0382048c0e701bd023e06e80d88117036c06b408981aa0342042c0d3019d020e06680c880ff032c063407d818a02e203cc0bf017101de06080b680eb02ec05a4073816202aa030c0af0151017e05680a680bb028c04e405b8142026a02bc09f0131015604a808a80a70244045405181260222026c08f0111011e023804c809f03ec026c0f701dd012e07980ee80930214041804b009201e403b404b80fe01f2024c07500e500c602f8048805f018402d805c805b00b4017803101e203e408280f501fa002e00581008027004c00d404980960134027400b80160422023c0ff0206041c005c10b021a044408740098016015c00440458016015400440438016014c004404180160144004400d80920032003c047001900160038045000900fe00380430009000e003804100090006001803f000100f6001803d000100de0048037001500d60048035001500ce0048033001500c60048031001500be004802f001500b6004802d0015008e0028023000d00860028021000d007e002801f000d
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert :
    (ReplayFast.runProg 4 (ReplayFast.evenMask 16) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem close {p : Wedge.Path} {w d : List Nat} (hs : Wedge.Sheet p 6 w d) (hc : Higher.crossings p = 6)
    (sub : C6Projection.root ⊆ d) (hf : ∀ k, cut.testBit k = true → Higher.Six.model p d w (k/2) ≠ (k%2 == 0)) : False := by
  have r := C6Projection.rowsSound hs hc sub cut rows rowsOK hf
  have claims : Replay.Claims (Higher.Six.model p d w) store :=
    C6Projection.mkClaims 8 (rows.map Prod.snd) (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 4 16 good prog cert
  simp at hi
end Case3
namespace Case4
def cut : Nat := 0x220200120001000a010100018000005080000000000000010000000000000100
private def rows0 : List C6Projection.Row := [((.pin 0 1), 0x82),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.up 10 [12, 26, 42]), 0xaa0d40c815),
((.up 10 [26, 42, 74]), 0x12a1541a815),
((.up 11 [12, 27, 43]), 0xae0dc0c817),
((.low 12 [11, 10, 4, 28, 44, 76]), 0x4604c0580700640b014),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x4a0540680700c014824),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x4a0540680700c014826),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.endpt 22 11), 0x97919),
((.endpt 22 19), 0x97929),
((.up 24 [23, 22, 8]), 0x620bc16811),
((.up 24 [23, 20, 8]), 0x620bc14811),
((.up 24 [22, 20, 8]), 0x620b414811),
((.up 28 [27, 26, 20]), 0x720dc1a829),
((.up 28 [27, 26, 12]), 0x720dc1a819),
((.up 28 [27, 20, 12]), 0x720dc14819),
((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 31 [27, 23, 63]), 0xfc1b82f),
((.up 31 [23, 63, 95]), 0x2fc1f82f),
((.up 34 [36, 38, 42]), 0xaa13424845),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x520640680b014024844)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.endpt 35 19), 0xa4929),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.endpt 37 35), 0xa6949),
((.up 40 [38, 36, 8]), 0xa213424811),
((.up 40 [36, 48, 8]), 0xc214424811),
((.up 40 [36, 56, 8]), 0xe214424811),
((.up 44 [43, 42, 36]), 0xb215c2a849),
((.up 44 [43, 42, 12]), 0xb215c2a819),
((.up 44 [42, 48, 36]), 0xc21642a849),
((.up 44 [42, 36, 60]), 0xf21642a849),
((.up 46 [48, 42, 38]), 0xc21742a84d),
((.up 46 [48, 42, 110]), 0x1ba1842e855),
((.up 52 [56, 60, 36]), 0xf21c434849),
((.up 52 [56, 60, 116]), 0x1d21e438869),
((.up 52 [56, 36, 20]), 0xe21a424829),
((.up 52 [56, 20, 116]), 0x1d21c434829),
((.up 52 [60, 36, 20]), 0xf21a424829),
((.up 54 [56, 38, 22]), 0xe21b42682d),
((.up 55 [63, 39, 23]), 0x1bc2782f),
((.up 55 [63, 23, 119]), 0x3bc3782f),
((.up 59 [63, 27, 123]), 0x3dc3b837),
((.up 68 [72, 76, 84]), 0x15226448889),
((.up 68 [72, 76, 100]), 0x19226448889),
((.low 74 [73, 78, 66, 90, 106, 10]), 0x6a0b413825449014),
((.low 76 [74, 80, 68, 92, 108, 12]), 0xd813225044018),
((.low 76 [75, 80, 68, 92, 108, 12]), 0xd813225844018),
((.up 79 [77, 75, 95]), 0x2fc4d897),
((.up 79 [77, 71, 95]), 0x2fc4d88f),
((.up 79 [77, 95, 111]), 0x37c5f89b),
((.up 81 [82, 65, 113]), 0x1c629451883),
((.low 82 [81, 86, 90, 66, 114, 18]), 0xb415829451024),
((.up 83 [84, 87, 19]), 0x15e2a453827)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 83 [84, 91, 19]), 0x16e2a453827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x730b615c29c51026),
((.up 84 [83, 82, 68]), 0x15229c52889),
((.low 84 [82, 88, 92, 68, 116, 20]), 0xe815229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0xe815229844028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0xe815229852028),
((.up 87 [83, 95, 119]), 0x1de2fc578a7),
((.up 91 [95, 83, 75]), 0x17e2dc53897),
((.up 94 [96, 90, 126]), 0x5e8b5),
((.up 94 [96, 86, 126]), 0x5e8ad),
((.up 94 [96, 78, 126]), 0x5e89d),
((.cycle [94, 96, 126, 128]), 0x808bd),
((.up 95 [96, 91, 79]), 0x5f8b7),
((.up 95 [96, 87, 79]), 0x5f8af),
((.up 95 [96, 87, 31]), 0x2fc5783f),
((.low 96 [94, 92, 88, 80, 128, 32]), 0x800bc),
((.low 96 [95, 92, 88, 80, 128, 32]), 0x800be),
((.low 96 [95, 94, 92, 88, 80, 32]), 0x5f0bc),
((.up 97 [98, 113, 65]), 0x38c62883),
((.up 97 [99, 113, 65]), 0x38c63883),
((.up 97 [101, 113, 65]), 0x38c65883),
((.up 97 [105, 113, 65]), 0x38c69883),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x740c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x6c0c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x740d819231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x740d819231862088),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x760dc19a3286204c),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x6f0cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x770de19e3286304e),
((.low 106 [105, 108, 110, 98, 122, 42]), 0x3d06e0d81aa34862054),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.up 108 [107, 112, 124]), 0x6c8d7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.up 108 [106, 112, 124]), 0x6c8d5),
((.up 108 [106, 124, 76]), 0x3646a899),
((.up 108 [112, 124, 76]), 0x6c899),
((.up 108 [100, 124, 76]), 0x36464899),
((.up 110 [112, 106, 126]), 0x6e8d5),
((.up 110 [112, 102, 126]), 0x6e8cd),
((.up 111 [112, 107, 79]), 0x6f8d7),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x2003786c060),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 115 [113, 119, 83]), 0x1de39c718a7),
((.up 116 [120, 124, 100]), 0x748c9),
((.up 116 [120, 124, 84]), 0x748a9),
((.up 116 [120, 124, 52]), 0x74869),
((.up 118 [120, 126, 102]), 0x768cd),
((.up 119 [120, 87, 55]), 0x3bc5786f),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x2003b074070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x2003b874070),
((.up 122 [124, 126, 106]), 0x7a8d5),
((.low 123 [121, 127, 115, 107, 91, 59]), 0x3f87b8f21cc3585b076),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x1001e83a06c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x1001ec3a06c078),
((.up 126 [122, 118, 94]), 0x3d4768bd),
((.up 128 [126, 124, 96]), 0x101),
((.up 128 [126, 120, 96]), 0x101),
((.up 128 [126, 112, 96]), 0x101),
((.up 128 [124, 120, 112]), 0x101),
((.up 128 [124, 120, 96]), 0x101),
((.up 128 [124, 112, 96]), 0x101),
((.up 128 [120, 112, 96]), 0x101),
((.nth 11 19 42), 0x6b8a913215c14819),
((.nth 11 19 62), 0xff15226414819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.nth 11 47 55), 0x1321c430819),
((.nth 11 47 59), 0x1321e430819),
((.nth 37 47 55), 0x19a1c43084d),
((.nth 41 47 55), 0x1aa1c430855),
((.nth 41 47 59), 0x1aa1e430855),
((.pair 8 1 32 1), 0x93),
((.pair 11 0 32 1), 0x4c018),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 21 0 32 1), 0x5602c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 26 0 32 1), 0x5b036),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 41 0), 0x6a054),
((.pair 32 1 42 0), 0x6b056)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows : List C6Projection.Row := ((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4)))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut (rows0 ++ rows1) (rows2 ++ (rows3 ++ rows4)) (C6Projection.checkJoin cut rows0 rows1 rows0OK rows1OK) (C6Projection.checkJoin cut rows2 (rows3 ++ rows4) rows2OK (C6Projection.checkJoin cut rows3 rows4 rows3OK rows4OK)))
private def store : Replay.Store := C6Projection.mkStore 8 (rows.map Prod.snd)
private def prog : ReplayFast.Prog := ReplayFast.packedGroup 6 0x8c04980950036044c01680030132026c08c8115003e0004032802b004e003c04581108003001408680bb000201e40558095022e01ac0088123017e025c05e400380060322002c0f3018a029c05d800500a2013400b8122800b031400a8013018a029c0038009000a02ec08380550052024c01c803d020a044c038800d008a002a009c0f3018a001c00280db00b2010c0378111009601c40098032800f01f401480c5014e001c012807700f202cc07d80bb003a00d4055809300a2036c06c81170226011c01780190082008401880990231001e06280050222012c06c80a9011201cc0408006804b031400a80bb018a029c02980050092009408480290156024c01c803d022e044c038804b0016044402080370181009606280a7000a036c01f8061007600940408111010a01cc03e8007821e023c0034035806a03c4062805e807f018405c804e8077036c030807a8073004c057402d8076027408a401581f60072002c06700ba00fc0318057023201fc01c800300da016c00280d9022200b400a80b6800b01fc01f800300b601b407b806300ae046401c80c501d60014088802d002a02da002c057023201a400f80c5014a001402580d101fe039c01f80fd00e901fe08a806781f2026c050406380ce0404031406780ae046406d80670222012c044807f021e0094003807c80cf031406d80b100c203dc07480e101da027a031c0c501f6007202fc08701d1015e04c803e80ab02ec02b805480bb03dc06281030039013e06d804f01a100a6014811c80ab0154056402981ba02d200ac115022200a400a404f81b60184033404380ba017c02140298052003a01fc0f7014100d607b809e801f003c08a400b801600fc0694007800e023404140238122008a019c0f9013d007600e80ce804703bc04f401d8006028200bc0cd019d005601a8022801b018c00640118022013c0198015002d003e00e800e812f000c04ac0a1012e028a037c0c301ca03a2021c11b018e02c2009c091022e02ec009810b012a0244037400d801a010a05ac11d019602d2040c11100fe0202069c00b0235007e00f8118815b047406e80b4810f03b4070407b8172021a033c07900ee02b408d405b80f601e4033806500b5030600c80c080cf037c0338114819301b405b40b98096044205ac07b00ee02d408e40a780f201dc053405b8172047a02cc05b00b1002603c80770012029e053811a818300bc010405980b202c2059c00b01ae02ca05dc12101920484060800100ee039405d40b780f601e405b401f822a0294087801f010502c603c80770162046a05bc0b7023d0346044811080eb000403c8074810f021c0884023805a008a03ec0fb014101d603580030179011e02380d0804b03ec071401b80ea044c08b801b00f9003e007802481a300f401f40ab812202aa049c093015501fe00f807f022902be078809e815703cc04f408181020462011c01d004502a607a80d901c5022e06c808a814f002c057400781aa001a002c00701a60012052c00701a20012000c0070156000203dc0070152000203cc007014e000203bc007014a000203ac00100f6001a001c079000501b603b800280d701d4001400b80da002a025c06b001500260258008809301240044047808e0022017c02f001100b60168008805700ac004400f801e0022006c00d0011
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert :
    (ReplayFast.runProg 4 (ReplayFast.evenMask 3) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem close {p : Wedge.Path} {w d : List Nat} (hs : Wedge.Sheet p 6 w d) (hc : Higher.crossings p = 6)
    (sub : C6Projection.root ⊆ d) (hf : ∀ k, cut.testBit k = true → Higher.Six.model p d w (k/2) ≠ (k%2 == 0)) : False := by
  have r := C6Projection.rowsSound hs hc sub cut rows rowsOK hf
  have claims : Replay.Claims (Higher.Six.model p d w) store :=
    C6Projection.mkClaims 8 (rows.map Prod.snd) (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 4 3 good prog cert
  simp at hi
end Case4
namespace Case5
def cut : Nat := 0x620200020001000a010100014000000000000000010120000000000000000000
private def rows0 : List C6Projection.Row := [((.pin 0 0), 0x2),
((.pin 0 1), 0x82),
((.pin 12 0), 0x1a),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.low 1 [2, 3, 5, 9, 17, 33]), 0x2041081101201401802003),
((.up 3 [1, 7, 11]), 0x2e03c03803),
((.up 4 [8, 12, 20]), 0x5206408809),
((.up 4 [8, 12, 36]), 0x9206408809),
((.up 4 [8, 20, 36]), 0x920a408809),
((.cycle [4, 8, 68, 72]), 0x12222408809),
((.up 6 [8, 22, 38]), 0xb40880d),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.up 7 [8, 3, 23]), 0x5e04407807),
((.up 7 [8, 15, 23]), 0x5e07c0880f),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.cycle [7, 8, 71, 72]), 0x12223c0880f),
((.up 8 [7, 4, 72]), 0x12204407809),
((.up 8 [6, 24, 72]), 0x1220c40880d),
((.up 8 [4, 16, 72]), 0x12208408809),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x4401802002203806008),
((.up 10 [12, 14, 42]), 0xaa0740c815),
((.up 10 [12, 2, 42]), 0xaa0640a805),
((.up 10 [12, 26, 42]), 0xaa0d40c815),
((.up 10 [12, 42, 74]), 0x12a1540c815),
((.up 10 [26, 42, 74]), 0x12a1541a815),
((.up 11 [12, 15, 43]), 0xae07c0c817),
((.up 11 [12, 3, 27]), 0x6e0640b807),
((.up 11 [12, 27, 43]), 0xae0dc0c817)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.up 11 [27, 43, 75]), 0x12e15c1b817),
((.cycle [11, 12, 75, 76]), 0x13225c0c817),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x4604c0380400640a008),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x4604c0380400640b008),
((.low 12 [11, 10, 4, 28, 44, 76]), 0x4604c0380320580a008),
((.low 12 [11, 10, 16, 28, 44, 76]), 0x4604c0380400640b014),
((.endpt 11 7), 0x8c911),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x2341681d01e03806c0900a),
((.cycle [13, 14, 77, 78]), 0x13a26c0e81b),
((.cycle [13, 45, 77, 109]), 0x1b626c2d81b),
((.endpt 12 0), 0x8d903),
((.up 15 [13, 11, 7]), 0x3e06c0b80f),
((.up 16 [15, 12, 8]), 0x4207c0c811),
((.up 16 [14, 12, 8]), 0x420740c811),
((.up 16 [12, 8, 32]), 0x820840c811),
((.up 16 [12, 8, 48]), 0xc20840c811),
((.up 16 [8, 32, 48]), 0xc210410811),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [22, 26, 2]), 0x6a0b412805),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.up 21 [22, 23, 29]), 0x760bc1682b),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.endpt 21 11), 0x96919),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.up 24 [23, 20, 8]), 0x620bc14811),
((.up 24 [23, 32, 8]), 0x820c417811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 24 [22, 20, 8]), 0x620b414811),
((.up 24 [22, 32, 8]), 0x820c416811),
((.up 24 [22, 8, 56]), 0xe20c416811),
((.up 24 [20, 32, 8]), 0x820c414811),
((.up 24 [20, 8, 56]), 0xe20c414811),
((.up 24 [32, 8, 56]), 0xe210418811),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.endpt 26 22), 0x9b92f),
((.up 28 [27, 26, 20]), 0x720dc1a829),
((.up 28 [27, 26, 12]), 0x720dc1a819),
((.up 28 [27, 32, 20]), 0x820e41b829),
((.up 28 [27, 32, 12]), 0x820e41b819),
((.up 28 [27, 32, 60]), 0xf21041c837),
((.up 28 [26, 32, 20]), 0x820e41a829),
((.up 28 [26, 32, 12]), 0x820e41a819),
((.up 28 [26, 20, 12]), 0x720d414819),
((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 28 [26, 12, 60]), 0xf20e41a819),
((.up 28 [32, 20, 12]), 0x820e414819),
((.up 29 [30, 13, 61]), 0xf60f41d81b),
((.up 30 [29, 32, 22]), 0x820f41d82d),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 62]), 0xfa1041e835),
((.low 30 [29, 26, 22, 14, 62, 94]), 0x2782f03e03d0740d01601c),
((.cycle [30, 32, 94, 96]), 0x2f42083d),
((.endpt 29 0), 0x9e903),
((.up 31 [32, 27, 63]), 0xfe1041f837),
((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [27, 23, 63]), 0xfe0fc1b82f),
((.up 31 [23, 63, 95]), 0x17e1fc1f82f),
((.cycle [31, 32, 95, 96]), 0x2fc2083f),
((.up 32 [31, 30, 96]), 0x1041f83d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.up 32 [31, 28, 96]), 0x1041f839),
((.up 32 [30, 28, 96]), 0x1041e839),
((.up 32 [30, 64, 96]), 0x2042083d),
((.up 32 [28, 64, 96]), 0x20420839),
((.up 32 [24, 64, 96]), 0x20420831),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x2802002083e0780e018020),
((.endpt 31 11), 0xa0919),
((.endpt 31 19), 0xa0929),
((.up 34 [36, 38, 42]), 0x15424845),
((.cycle [34, 38, 42, 46]), 0x1742a845),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.low 36 [34, 40, 44, 52, 4, 100]), 0xa40c80d012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0xa40c80d012423008),
((.low 36 [35, 34, 40, 44, 4, 100]), 0xa40c809211822008),
((.endpt 35 7), 0xa4911),
((.endpt 35 11), 0xa4919),
((.endpt 35 19), 0xa4929),
((.endpt 35 21), 0xa492d),
((.endpt 35 31), 0xa4941),
((.low 37 [39, 33, 45, 53, 5, 101]), 0x2943283505a09c12c2100a),
((.endpt 36 12), 0xa591b),
((.low 38 [40, 34, 46, 54, 6, 102]), 0xa60cc0d81702200c),
((.low 38 [37, 40, 34, 54, 6, 102]), 0xa60cc0d81282200c),
((.endpt 37 7), 0xa6911),
((.endpt 37 11), 0xa6919),
((.endpt 37 19), 0xa6929),
((.endpt 37 21), 0xa692d),
((.endpt 37 31), 0xa6941),
((.endpt 37 35), 0xa6949),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x5386706e0bc13c2300e),
((.endpt 38 35), 0xa7949),
((.low 42 [44, 46, 34, 58, 10, 106]), 0x5506a0740b815422014)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.endpt 41 11), 0xaa919),
((.endpt 41 35), 0xaa949),
((.endpt 41 37), 0xaa94d),
((.cycle [43, 47, 59, 63]), 0xfe1dc2f857),
((.up 45 [47, 61, 13]), 0xf617c2d81b),
((.up 46 [45, 42, 38]), 0x1742d855),
((.up 46 [48, 42, 38]), 0x1842e855),
((.up 46 [42, 38, 62]), 0x1f42e855),
((.up 46 [42, 38, 14]), 0x1742a81d),
((.up 46 [42, 38, 110]), 0x3742e855),
((.up 47 [48, 43, 63]), 0xfe1842f857),
((.up 47 [48, 39, 63]), 0xfe1842f84f),
((.up 47 [48, 63, 111]), 0x1be1fc3085f),
((.up 47 [43, 39, 63]), 0xfe17c2b84f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.up 47 [39, 63, 111]), 0x1be1fc2f84f),
((.cycle [47, 48, 111, 112]), 0x37c3085f),
((.low 48 [47, 46, 44, 40, 64, 16]), 0xb00800c21782e020),
((.endpt 47 35), 0xb0949),
((.up 52 [56, 60, 36]), 0xf21c434849),
((.up 52 [56, 60, 20]), 0xf21c434829),
((.up 52 [56, 60, 116]), 0x1d21e438869),
((.up 52 [56, 36, 20]), 0xe21a424829),
((.up 52 [56, 36, 116]), 0x1d21c434849),
((.up 52 [56, 20, 116]), 0x1d21c434829),
((.up 52 [60, 36, 20]), 0xf21a424829),
((.cycle [52, 56, 116, 120]), 0x3a438869),
((.up 54 [56, 38, 22]), 0x1c43682d),
((.cycle [54, 56, 118, 120]), 0x3b43886d),
((.up 55 [56, 63, 39]), 0xfe1c43784f),
((.up 55 [56, 63, 23]), 0xfe1c43782f),
((.up 55 [56, 63, 119]), 0x1de1fc3886f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.up 56 [55, 64, 120]), 0x2043886f),
((.up 56 [54, 64, 120]), 0x2043886d),
((.up 56 [52, 64, 120]), 0x20438869),
((.low 56 [55, 54, 52, 64, 40, 24]), 0x5c0400710dc1b034030),
((.endpt 55 21), 0xb892d),
((.endpt 55 35), 0xb8949),
((.up 58 [62, 42, 26]), 0xfa1d42a835),
((.up 59 [60, 63, 43]), 0xfe1e43b857),
((.up 59 [63, 43, 123]), 0x1ee1fc3b857),
((.up 59 [63, 27, 123]), 0x1ee1fc3b837),
((.up 59 [43, 27, 123]), 0x1ee1dc2b837),
((.up 60 [59, 52, 124]), 0x1e43b869),
((.up 60 [58, 52, 124]), 0x1e43a869),
((.up 60 [64, 52, 124]), 0x2043c869),
((.up 60 [52, 28, 124]), 0x1e434839),
((.up 61 [63, 53, 125]), 0x1f61fc3d86b),
((.up 61 [63, 29, 125]), 0x1f61fc3d83b),
((.up 62 [61, 30, 126]), 0x1f43d83d),
((.up 63 [61, 59, 47]), 0xfe1ec3b85f),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x5f84007f0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0x5f84007f0f41b82f03e),
((.low 63 [64, 61, 59, 55, 31, 127]), 0x5f84007f0f41d83703e),
((.endpt 62 7), 0xbf911),
((.endpt 62 11), 0xbf919),
((.endpt 62 21), 0xbf92d),
((.endpt 62 31), 0xbf941),
((.endpt 62 35), 0xbf949),
((.endpt 62 37), 0xbf94d),
((.endpt 62 47), 0xbf961),
((.up 64 [63, 62, 32]), 0x1021fc3e841),
((.up 64 [63, 60, 32]), 0x1021fc3c841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.up 64 [63, 56, 48]), 0x1021fc38861),
((.up 64 [63, 56, 32]), 0x1021fc38841),
((.up 64 [63, 48, 32]), 0x1021fc30841),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803),
((.up 66 [65, 70, 82]), 0x14a23442883),
((.up 66 [65, 74, 82]), 0x14a25442883),
((.up 68 [72, 76, 84]), 0x15226448889),
((.up 68 [72, 76, 100]), 0x19226448889),
((.up 68 [72, 84, 100]), 0x1922a448889),
((.low 68 [67, 66, 76, 84, 100, 4]), 0x3205409811221842008),
((.low 70 [69, 66, 78, 86, 102, 6]), 0x3305609c11a2284200c),
((.up 71 [72, 87, 103]), 0x19e2bc4888f),
((.up 72 [71, 68, 8]), 0x12223c44811),
((.low 72 [71, 70, 68, 80, 88, 104]), 0x12223846088),
((.up 74 [76, 90, 10]), 0x16a2644a815),
((.low 74 [73, 78, 66, 90, 106, 10]), 0x3505a09c12a24842014),
((.low 74 [73, 76, 78, 66, 106, 10]), 0x3504e09812a24842014),
((.low 74 [73, 76, 78, 66, 90, 10]), 0x2d04e09812a24842014),
((.up 75 [76, 91, 107]), 0x1ae2dc4c897),
((.up 75 [76, 91, 11]), 0x16e2644b817),
((.up 75 [76, 107, 11]), 0x1ae2644b817),
((.low 75 [73, 79, 67, 91, 107, 11]), 0x6b0b612e24843016),
((.low 76 [74, 80, 68, 92, 108, 12]), 0xd813225044018),
((.low 76 [75, 80, 68, 92, 108, 12]), 0xd813225844018),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x6d0ba13826c4908a),
((.up 78 [77, 74, 94]), 0x17a2744d895),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 70, 94]), 0x17a2744d88d),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.up 81 [82, 65, 113]), 0x1c629451883)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x3905a0ac14a28842024),
((.low 82 [81, 84, 90, 66, 114, 18]), 0x3905a0a814a28842024),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.up 83 [84, 87, 19]), 0x15e2a453827),
((.up 83 [84, 91, 19]), 0x16e2a453827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x3985b0ae14e28843026),
((.up 84 [83, 82, 68]), 0x15229c52889),
((.low 84 [82, 88, 92, 68, 116, 20]), 0xe815229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0xe815229844028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0xe815229852028),
((.up 86 [82, 94, 70]), 0x17a2b45288d),
((.low 86 [85, 88, 82, 94, 118, 22]), 0x760bc15a2a85202c),
((.up 87 [83, 95, 119]), 0x1de2fc578a7),
((.up 87 [83, 71, 119]), 0x1de2bc5388f),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x770be15e2984702e),
((.up 89 [90, 91, 93]), 0x1762dc5a8b3),
((.up 90 [94, 82, 74]), 0x17a2d452895),
((.low 90 [89, 92, 94, 74, 122, 26]), 0x7a0bc16a2c84a034),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x7a0bc16a2c852034),
((.up 91 [89, 95, 123]), 0x1ee2fc5b8b3),
((.up 91 [95, 83, 75]), 0x17e2dc53897),
((.up 91 [95, 83, 123]), 0x1ee2fc5b8a7),
((.up 91 [95, 75, 27]), 0x17e2dc4b837),
((.up 91 [95, 123, 27]), 0x1ee2fc5b837),
((.up 91 [83, 75, 123]), 0x1ee2dc53897),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [95, 85, 77]), 0x17e2ec5589b),
((.up 93 [95, 77, 125]), 0x1f62fc5d89b),
((.up 94 [93, 96, 90]), 0x2f45d8b5),
((.up 94 [93, 96, 86]), 0x2f45d8ad)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.up 94 [93, 96, 126]), 0x5e8bb),
((.up 94 [93, 90, 126]), 0x2f45d8b5),
((.up 94 [96, 90, 78]), 0x2f45a89d),
((.up 94 [96, 90, 126]), 0x5e8b5),
((.up 94 [96, 86, 126]), 0x5e8ad),
((.up 94 [96, 78, 126]), 0x5e89d),
((.up 94 [96, 126, 30]), 0x5e83d),
((.cycle [94, 96, 126, 128]), 0x808bd),
((.up 95 [96, 93, 91]), 0x2fc5d8b7),
((.up 95 [96, 93, 87]), 0x2fc5d8af),
((.up 95 [96, 91, 87]), 0x2fc5b8af),
((.up 95 [96, 91, 31]), 0x2fc5b83f),
((.up 95 [96, 87, 31]), 0x2fc5783f),
((.low 95 [93, 91, 87, 79, 127, 31]), 0xbf1742d85703e),
((.up 96 [95, 94, 32]), 0x2fc5e841),
((.low 96 [94, 92, 88, 80, 128, 32]), 0x4005e040),
((.low 96 [95, 92, 88, 80, 128, 32]), 0x4005f040),
((.low 96 [95, 94, 92, 88, 80, 32]), 0x2f85e040),
((.low 96 [95, 94, 92, 88, 80, 128]), 0x4005f0bc),
((.up 97 [98, 113, 65]), 0x38c62883),
((.up 97 [99, 113, 65]), 0x38c63883),
((.up 97 [101, 113, 65]), 0x38c65883),
((.up 97 [105, 113, 65]), 0x38c69883),
((.up 97 [113, 65, 33]), 0x38c41843),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x740c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x6c0c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x740d819231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x740d819231862088),
((.up 102 [110, 118, 70]), 0x1da3746688d),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x770cf1943184704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x6f0cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x770de19e3286304e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 106 [110, 74, 42]), 0x1ba3544a855),
((.low 106 [105, 108, 110, 98, 122, 42]), 0x3d06e0d81aa34862054),
((.low 106 [105, 108, 110, 98, 122, 74]), 0x3d06e0d81aa34862094),
((.up 107 [111, 123, 75]), 0x1ee37c6b897),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.cycle [107, 108, 111, 112]), 0x37c6c8d7),
((.cycle [107, 108, 123, 124]), 0x3dc6c8d7),
((.up 108 [107, 112, 124]), 0x6c8d7),
((.up 108 [106, 112, 124]), 0x6c8d5),
((.up 108 [106, 124, 76]), 0x3646a899),
((.up 108 [112, 100, 124]), 0x6c8c9),
((.up 108 [112, 124, 76]), 0x6c899),
((.up 108 [100, 124, 76]), 0x36464899),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.low 109 [110, 111, 105, 101, 125, 45]), 0x3e86f0dc1b63486505a),
((.up 110 [109, 112, 126]), 0x6e8db),
((.up 110 [112, 106, 126]), 0x6e8d5),
((.up 110 [112, 102, 126]), 0x6e8cd),
((.up 110 [112, 126, 78]), 0x6e89d),
((.up 110 [112, 126, 46]), 0x6e85d),
((.up 111 [112, 109, 107]), 0x37c6d8d7),
((.up 111 [112, 109, 103]), 0x37c6d8cf),
((.up 111 [112, 109, 47]), 0x37c6d85f),
((.up 111 [112, 107, 103]), 0x37c6b8cf),
((.up 111 [112, 107, 47]), 0x37c6b85f),
((.up 111 [112, 103, 47]), 0x37c6785f),
((.low 111 [109, 107, 103, 127, 79, 47]), 0xdf1b43586705e),
((.up 112 [111, 108, 48]), 0x37c6c861),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x2003706c060)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.low 112 [111, 108, 104, 128, 80, 48]), 0x2003786c060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x2003786e060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x1001bc3706c060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x1001bc3706c060),
((.low 112 [111, 110, 108, 104, 128, 80]), 0x2003786e0d8),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 115 [113, 119, 83]), 0x1de39c718a7),
((.up 116 [120, 124, 100]), 0x748c9),
((.up 116 [120, 124, 84]), 0x748a9),
((.up 116 [120, 124, 52]), 0x74869),
((.up 116 [120, 100, 84]), 0x3a4648a9),
((.up 116 [120, 84, 52]), 0x3a454869),
((.up 116 [124, 100, 84]), 0x3a4648a9),
((.up 116 [124, 100, 52]), 0x3a464869),
((.up 118 [120, 126, 102]), 0x768cd),
((.up 118 [120, 126, 86]), 0x768ad),
((.up 118 [120, 126, 54]), 0x7686d),
((.up 119 [120, 103, 87]), 0x3bc678af),
((.up 119 [120, 87, 55]), 0x3bc5786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0x778ea1cc3385706e),
((.up 120 [119, 118, 116]), 0x3bc768e9),
((.up 120 [119, 118, 56]), 0x3bc76871),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x2003b074070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x2003b874070),
((.low 120 [119, 118, 128, 104, 88, 56]), 0x2003b876070),
((.low 120 [119, 118, 116, 128, 104, 88]), 0x2003b8760e8),
((.up 122 [124, 126, 106]), 0x7a8d5),
((.up 122 [124, 126, 90]), 0x7a8b5),
((.up 122 [124, 126, 58]), 0x7a875)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.up 123 [124, 107, 91]), 0x3dc6b8b7),
((.up 123 [124, 107, 59]), 0x3dc6b877),
((.low 123 [121, 127, 115, 107, 91, 59]), 0x7b8f21cc3585b076),
((.up 124 [123, 122, 116]), 0x3dc7a8e9),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x1001e83a06c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x1001ec3a06c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x1001ec3d06c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x1001ec3d074078),
((.low 125 [127, 121, 117, 109, 93, 61]), 0x7d8f21d43685d07a),
((.up 126 [125, 122, 94]), 0x3ec7a8bd),
((.up 126 [125, 118, 94]), 0x3ec768bd),
((.up 126 [122, 118, 110]), 0x3d4768dd),
((.up 126 [122, 118, 94]), 0x3d4768bd),
((.up 126 [122, 110, 94]), 0x3d46e8bd),
((.up 126 [118, 110, 94]), 0x3b46e8bd),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x800f41d83705e07c),
((.low 126 [125, 128, 118, 110, 94, 62]), 0x800fa1d83705e07c),
((.low 126 [125, 128, 122, 110, 94, 62]), 0x800fa1e83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x800fa1e83b05e07c),
((.up 128 [126, 124, 120]), 0x101),
((.up 128 [126, 124, 112]), 0x101),
((.up 128 [126, 124, 96]), 0x101),
((.up 128 [126, 120, 112]), 0x101),
((.up 128 [126, 120, 96]), 0x101),
((.up 128 [126, 112, 96]), 0x101),
((.up 128 [124, 120, 112]), 0x101),
((.up 128 [124, 120, 96]), 0x101),
((.up 128 [124, 112, 96]), 0x101),
((.up 128 [124, 112, 64]), 0x80881),
((.up 128 [120, 112, 96]), 0x101),
((.up 128 [112, 96, 64]), 0x80881),
((.nth 11 19 31), 0xa913210414819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.nth 11 22 31), 0xaf13210417819),
((.nth 11 22 55), 0xaf1321c417819),
((.nth 11 31 35), 0xc913212420819),
((.nth 11 31 37), 0x19a26420819),
((.nth 11 31 38), 0xcf13213c20819),
((.nth 11 31 42), 0xd713215c20819),
((.nth 11 31 47), 0x13218420819),
((.nth 11 31 55), 0x1321c420819),
((.nth 11 31 59), 0x1321e420819),
((.nth 11 35 47), 0xc913218424819),
((.nth 11 47 55), 0x1321c430819),
((.nth 11 47 59), 0x1321e430819),
((.nth 17 31 60), 0xfb14a1ec20825),
((.nth 19 31 59), 0x1521e420829),
((.nth 25 31 55), 0x16a1c420835),
((.nth 31 35 47), 0x19218424841),
((.nth 31 35 55), 0x1921c424841),
((.nth 31 35 61), 0x1921f424841),
((.nth 31 37 55), 0x33438841),
((.nth 31 37 61), 0x3343e841),
((.nth 31 38 60), 0xfb19e1ec27841),
((.nth 31 41 47), 0x1aa1842a841),
((.nth 31 41 55), 0x1aa1c42a841),
((.nth 31 41 61), 0x1aa1f42a841),
((.nth 31 45 55), 0x1ba1c42e841),
((.nth 31 46 55), 0x1be1c42f841),
((.nth 31 47 55), 0x1c430841),
((.nth 31 47 58), 0x1ee1dc30841),
((.nth 31 47 59), 0x1e430841),
((.nth 31 47 61), 0x1f430841),
((.nth 31 55 57), 0x1ea1d438841),
((.nth 31 55 58), 0x1ee1dc38841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.nth 31 55 59), 0x1e438841),
((.nth 31 55 60), 0x1f61ec38841),
((.nth 31 55 61), 0x1f438841),
((.nth 37 47 55), 0x33438861),
((.nth 41 47 55), 0x1aa1c430855),
((.nth 41 47 59), 0x1aa1e430855),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b),
((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 11 0 32 1), 0x4c018),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 21 0 32 1), 0x5602c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 26 0 32 1), 0x5b036),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 41 0), 0x6a054),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 62 0), 0x7e),
((.pair 38 0 42 0), 0x1ac3382b04e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows : List C6Projection.Row := (((rows0 ++ (rows1 ++ rows2)) ++ ((rows3 ++ rows4) ++ (rows5 ++ rows6))) ++ ((rows7 ++ (rows8 ++ rows9)) ++ ((rows10 ++ rows11) ++ (rows12 ++ rows13))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((rows0 ++ (rows1 ++ rows2)) ++ ((rows3 ++ rows4) ++ (rows5 ++ rows6))) ((rows7 ++ (rows8 ++ rows9)) ++ ((rows10 ++ rows11) ++ (rows12 ++ rows13))) (C6Projection.checkJoin cut (rows0 ++ (rows1 ++ rows2)) ((rows3 ++ rows4) ++ (rows5 ++ rows6)) (C6Projection.checkJoin cut rows0 (rows1 ++ rows2) rows0OK (C6Projection.checkJoin cut rows1 rows2 rows1OK rows2OK)) (C6Projection.checkJoin cut (rows3 ++ rows4) (rows5 ++ rows6) (C6Projection.checkJoin cut rows3 rows4 rows3OK rows4OK) (C6Projection.checkJoin cut rows5 rows6 rows5OK rows6OK))) (C6Projection.checkJoin cut (rows7 ++ (rows8 ++ rows9)) ((rows10 ++ rows11) ++ (rows12 ++ rows13)) (C6Projection.checkJoin cut rows7 (rows8 ++ rows9) rows7OK (C6Projection.checkJoin cut rows8 rows9 rows8OK rows9OK)) (C6Projection.checkJoin cut (rows10 ++ rows11) (rows12 ++ rows13) (C6Projection.checkJoin cut rows10 rows11 rows10OK rows11OK) (C6Projection.checkJoin cut rows12 rows13 rows12OK rows13OK))))
private def store : Replay.Store := C6Projection.mkStore 9 (rows.map Prod.snd)
private def prog : ReplayFast.Prog := (.seq ((.seq (ReplayFast.packedGroup 6 0x4cc1184131825a04c412e4191845e0a64099835b031a0e62094c1f7037e04a41c8819106b50796103838d057a07a40f5822483c30a8c0eec2ed056505d60b48175019503ee07d836683b309ac176827e839f03841c1402f805e03aa0d9c2c10595068617a8220833b0bd410f405784e20a22014c02900ae011a0c7c081051505060b4813d828204f415a40b38036063c06b80b281470d8405183548127024c1c5400b801607740e7404d809a01120cdc20703c102360ec808c832f06740d0418b8336062c0f281a083130bdc10f410984120a72051c0a30715023e1768372811b06cc0c4819680f705b4084816880d701ac046808f00f50666140827f044e0662138c21f041609c40254269830604f40a441e381a2078a126c16b020e05b2111c20705bd080e17b811e829f00d40a780fe82a305440a982ca83c7007409b826883c30bac10f4199843e06e40da819883470b0c126411f842a0882002c0050406078c0d181e681df09d4140409f84ca0dfa02dc015013e0e8202cc13701dd00c602d8031008900ee01d8059008d039e1378265050d01ce13b807280ab00cc02a404f809e039a044c089051501ce13c811f06dd00b601a802c807f09c4141402d812600fc016404b83720662024c07300a900b6024802d009507260e481e0811b02e4046420f8442083c11141e1842a078212bc25705760b2212ec36504ba08d21dfc36b01aa036a1c4c23706b509a6134826d01d502be04e83888023004405743bd87060d9216fc2bd05bd0eee1a9834f077309941358198876f081c1b082430072061c1a9820b040e06821d6c1b706b9026e04d83a0839b081c1d640ef803a03aa074c05d007e025c023404386b6072c0e6404180860102059c18f06c9013e074804e802302cc008402f81de00ba026c04d005d05be0b7802e80db01b41b142a186ca096411a423784b208da097c12f05420d921dac36306be025403840dd81ba00ba1d9c2d905650ec615582b6875f0e8c03e43ad841201a214dc29b06c908c60fb81bf04620d921d5c00d0479071e0c6828c80cb0d6c1b08229030e0d6403281c6826b04d40fb81bf024e04a41b2835b032208c214dc19105350ea600d8017002a0a6c1ad419386ca0a5411a413b827a04ec0c9424986a60d3c1bf41a783f607dc1b582c1034e09221d3c11d05010e8603183a083e307ec0fb824d06d506b6000835303e206b21d2c1dd00d90aae155814106bd0e8e0c6835a853f02d41b64267827604f4133413f83f207dc09f422f83ee06fc117413f827604fc11fc23f06cd04ae095829e832704fc1b3819306bd08be1178364874302040374369822a0db214fc127046908de0fb81bf03220a7c11b423b84760d9a189c12d026208d2154c18f052a08da06cc0d906c908ce0fb81bf0626063c119426786be07ce154836682af0dac115800902ae07cc162424386d2099c121408d80d60232121c36904aa07ec0df82bb04850e7e00e835c847b07e40fb823c873707240eb42a985520e6a14dc36503ee06fc14d8230873b0d4c1a7838480db0d7c000822b06b201b40e7439b83f207dc0c98366846b07dc0df823506c9064e0c9823a815b02d40568204847b08f41b3439983aa0d6a03ec1d306b501c61ad807d00e10e5e1a9834f042606621cac2fb04410e4e17d82808723049c0958230871f0a5c17982b2871b0af416742058116060c0654055809e015400841fd85f60ad20e2c1fd040a06620dbc2f104120892034c1b706ba0d8403481c48717017c1c4c035008903ee06a80fa870f035c07c80ea870b0804105819881b3035406c438381a2035a0dcc2210372087a1c0c05304c50dfe108819886fb00d4031837b808a01e403a41a3806e068a0b9c15300ea05cc0b4437984e206621bbc29505ce0aca05ec207017a08920d4c29505ce0b22020c04103510dd61038292851f0bc41474373854a0aca1b8c2090525072e03681cb06bd0a76177821e85270bc410f4291857a0b22147c26d04fd06ae14e81d4808306ac020836a851b0a5c0ea41a986c606a41aa41cd839a0d8a145c06300e901c6035807084c30bcc14b82b484bf05ec0b4422f831e08ca005c293001500260058291001108b6005828f001108ae005828d001108a6005828b0011001e1308006844f097c0034003801608bc00141fb801608b400141f9801608ac00141f7801608a400141bf8016089c00141bd83f6001a0ddc1f9000d06e60fb8006836f000c0df800a836b06f400341b38376001a0cec1b9000d066e0db8006833306d40034005800e06cc002400f833a003a006c00f033600320c9c199001d06460c9800e831f0644007418d831e003a0c5c18d000506260c580028003000c0c48000830f000c0c380008213042400240a7814e0012045c08b00190226044800c810f021c0064085810a0032041c08300190206040800c80ff01fc006407d80fa0032030c0610019017e02f800c80bb0174006405b80b6003202cc0590019015e02b800480a70014029800680a300140288006809f013c002402f805e0032016c00d005a003a015c00d0056003a014c00d0052003a013c00d004e003a012c0250019008e011800c80430084006401f801a007c007401d803a003200dc00d0036003a00cc0190019005e00b800c802b0054006401380260002008c0110001) (ReplayFast.packedGroup 6 0xb3c164825106d60d6c14c806b013e047408d83ab035501261ae801d04860d5c001834d06a20a9c00f807702160122020c1f903ee08ea01cc1fb03ee041c03981a306d5007e151801b8486034415382a5073e03aa00cc023009d003e0fc81f702750036132826b0085002e00782f104b609fc13281150016096c007802b07260ccc117832106da060c04582f104fe09940ec8267048600341a9834f01620874124839707720d7c0368341037603641c1817701f205340b481e304d20cfc1ae813905960b340ed8297057a0192007c00d04b608bc005800f04860d2419a827506e202ec068834706ba06bc02c80f901650036178825b00160db40078229030e0d4c14c812b0262046416482cb04ae0d6c15e818d036206bc0e9804103ea00e41db819700d20d8c0c48141021a06b40aa80b5074a091c142813f003e018404680b88017096c12181f7037e08bc17d82a90036002c1ca8225036e081c08f80d106ba0d8414c829701360d6c070801901ad002e0df81f704b60aa417d822f0486002c00c8057001a0a6414b806304fe0764132804301c20e0a031c00d0532015c10e825b045e002c00c836d016206fc0fb82a905f6090c13a8061030a0cec1c1812502460da4090808d025e07c415781bd058e0b92006c05700360bec1b6825b05920acc16b827f030a003202bc25b045e002c00c801b037e07dc15482fb06da090c116822b06a60d3c0ce809903720dd41b8820d05320a5c1b0835d0706020400e806301c2038c03a806f054e024415b83630556085415683b900ad010e12483970769002e12d800f06b6063414b826103aa06c4021800a80d70db40588070801b0db40fe82ab0036096c17d82cb016207ec0fb82750142018419b80b906d2048408b836b034e092c0f9823d06c601b4020835f001a009c1cc807f012a01aa05cc25f0245028617d82b30036096c16482d9033901c605c82c302d1006e17d825b003609fc1c98227022a096c00d81d905f609fc1c982270226090c11781bf03ee0aa41a9834f06fe0e5c036807101b2073a00dc24304b608bc007813d06720d2c1ba8371017603441b0835d035e006c0c680b306b6038405083a0825f0db41b48117034e04ba08ac39d0449044e17d825b045e003c121835305320454099811303fa010c1ad81d1036206bc00580390482062c112413d85f6096c117800f04860d4c14c81150266044c0fe804306b607440d881af0072002c1ca82250656062a005c00106b207b4005409b86b6006404d4099833a0bbc12d811e80e30d8c1b680b104b608bc1af821b00da06e406c809900e2063418d828c825f07cc10d4119853204c41d18398822b04cc1d1812e82270a6409983ae81df06e41a9834f06ce09c41dc828281b3006c00c828d06b502ee1db829c81730db4058836b045600240a982c502d2085409e835e816302ec10c835e8073090c01c819f06c1027e1b6822b001207bc0a982c4811b07e40fb8117023208fa007c00f06d9017e1148187039900ae17d8198801f003c015825b05ea0234180805f03310236046809f00da02c40c6829705fe0e62058c25b045e0c14015809f06c6025c00783a9048601c40708382811b0bd404f8363005602e40d081b90435003e04f8363005602e412d822d0456002414c808d01620bd4007813d059607f40aa82ad058a03bc18681a10372086a058c25b013e0644007806c811b00ac04f825b06060c4c03681c706b500ae1af808d00be054401582fd04b608bc0cc827f02fe0c1411381d9072e08940db820705b60d7408a82c88057090c12d805f045e034400b809f06c6036417d819904fe02d4182830702260e0c07280b10056021c1c3835b054e0e3a058c363012e017406580b1044a084c1dd40d980be03620a8c25b00be0e4a086c18306e1042600382d080bf090c08682f7061a087c0dc825b045e005c1198243062e054408c838300be0494091818102f60424103811506b905461dd8288811b003c1af401f821a090a007c00f062a0362007c2fb013e0d8c14c815106b606340ea81cb03a6096c007800106b20c340fe800b0729003e000834f06b209fc0fe800b03be0acc112800f003e08e4046415184b60a6411a813305ea0544164417b85ea096c164821f05b20aca0a8c2f504b60acc0a8830d05ae09fa0a8c2d9043d027e17d809e819f0854112409f813e033c186821e82830bdc11240d984b60bec1878198813f096c06782f106a60d3c13f81d9013e0892067c25b04ba07dc0df822f05ea033c06c82a90412081c1ae8115023f0ecc164411586c20ea41218299052e08c41ad40d984b60c3c0c08198819f097417a825b022a09fc067829905b60b22067c25b04ba0bd408a827f019e0b6c16440cf84b608bc17a811503320c14058805d04fe0e4c11381b5034e0e9c1d4829706b6021c052811f0442032c06780e5028203641b3414186b60d4c1a78379038a07fc1b0805b06b9047e12d81a706160d7c0f9830904f5045618681bf03ee096c154805f045e069c08a8275024605ec17a83a90342047c10b835f02a20a640a04275821a090a0a8c243024a0e0a0a0c151028106661a9834f0331097617a831104b60d4c1a78317033108c60e7805a844302dc05d81a0825f0a6411083988253037c06d4127824e04a41b2412d825e04b415042218532))) ((.seq (ReplayFast.packedGroup 6 0x7f40ee808f054e0d7400e800906c60e9400782bd05ae0d84034801306fa075c0ca807c801f000c17c82c9059e094c0ab400986ba0074153836d05560a8400180c9018a031c0c2800b06aa017400382f9048608b41158353069e0854108835f055a0ee4141803f06f201440048035015e003c03c80f10042008c03a806700910026108835d043a000c06480c506da05fc063817d00160d5402e800705f2090c116800906c20af416782e303d60b440f381e9006e0c641bd401186da001c00182f904860d4c1a7819b05260dc40dc8361041a0e141ae83b9003a00440a281430302051c0158013050600fc031825306ca09cc06f80fd01c60dac068802d01f602240178363004a0d6a008c29306da000c17c824303f207ec02a829902ba07f40ee82a1023e0aac16a80d104a609641c0836b04fa00ba007c00b009a0d52001c00306d9001e0058355002e00540134003800e002c1aa83a9001e00a41b1801f012e02d402e801b04860d5c001834d06a20d1400c8005064a0d9403180d101ca05dc06f80f9040a00e40188047015e011402c820d014e00f40198010805b0bac005835504860d4c1a7837503120d84105802d01260dac12980e7009500a6003801f0036002c1aa83a904860d4c1a7834500320014192804106ca018c132826b01a203e41bf80590759009e1c48364803f001c1b8835d026e0214007801b00160d541d4829d02920dd400e820d029605341b080890712018a00dc00b06aa007c00d8363012e02d414c82a1002e090c003812d05d2049c007805d01a2009c1b08035015e03340b88101040a02b4196820d015600e4112835d0686013c15282e1067a0cc407f402786c60ba41158009071a0a440aa82510589006e14c8007024e0ba402b836b025a0d6c11b800b06aa0a8400b8243003e01741a280d1004e0d8404e80af019a037c06d80d503e60d7c05b8205041a02ac112835d054a006a013c01f000e0d14005835505320a8400b812d06b60ba4093800f0116017415e831d040e079411281c10036013c1ae82b1003a00940b7401f85d60a64003822b0012099c09a812d06b60a4c107805f03ae007c1b183a505720b6416482cf04a60554162401f85d6083c149820b037208b41158353069e07e40fd820306fe07bc1dc8053059e0b6416982b904c609c4156401b866a0bb4116800906a60d3c10883b905060b841a1810880330c8414a82a080270bcc01d40078026018400d80058486044408580d3021e09b413a82f300160d5402e83a9045a000c0c3834d06a200241a981f9051e0a0c129825904aa0dac031802901be03e405780e906c20d8c15e82070446001406782e3054e0a94151835f000e0d7403f82d104f600740b081630652037400c80ec8037004c013835b05e6018400583550752006c020826504d6007c02181b7044a0d74103805b06c1007e0058355075203cc070806304b20ddc00f819280830bcc020825903260c7c13f404180160d5402e83a904860d9403180df01f202bc00f822306c1006e005835500c2004c013835b014a021c17983a9064e01941b28063008205dc07c80bf02ca006c1d8803880cb096419181928083090c197800b06aa0174031804101ca0d8405e80ca804f002c1aa83a9046e009c07c8062804f0b9c0134063877a090a030c01300ab0bd4121818906ea0dc41b0835d003a01840ee81fd05420b7415580d100aa09d414782830076094c017836a80ab0a8412180d103ba0b7415381e100160d541d4805500760e1a030c00b06aa0ea41218297052a0d6c118836480ab002c1aa83a9048607840ee82a1054e006c16c80d101e20e1c0518259035101061b2800b06aa090c06883830206053a013c29b052e007c1594025804e010401281c906bd00ee12c827e80530474141401385320a840058355048600a404782ed056a0acc153805500ba0d7400e82ab02160444069826d04ea0ea4147828304a609641b5811d00c200ec00980b706be02f40f9836101aa04a405740138106002c1aa805d0486004c0a982cf057a0d8405780ab019a032a01dc2ed0532023c15a82ab05660a9c1ae801d00520154136827505060a3c129836b023a0184150800b06aa090c0858111075208a40c3815902660d6c009829f016e02f41b1835f00d20e6a009c08300160d5402e824306ae000c1a6835102ea05a4054817102de0114023803b002501861ae80830532002c1aa815f0186029404b809d01820d6c1b18361071a07940e1817280ab0aac12180d304da09d41768299051e0a0c127836b05420964017c2ed00160d541d48243045a08ac1a9834f06ea09c40778361055a035410180db06c6037c016402985320184047835d05da0acc150801f00160d541d4824300ba03c40578361057a05e415a82ab03c2081c05e8225007200bc014815902ce01ac167402f80160d540af80a5009d00a6041800b06aa017400e82a70752090c1ab8003069a0d44068801f005e03dc0bc80f10052032c03d804700620114054801380260152030c299011e0bb415982a7056a0aac12182a101a2007c0bc810501ea01840ad82bf06ba00741768293072a0dd4106804f031e0d82030c00b06aa090c0c3835303f606fc149837504160b7416c8361006a069407f82550489015e12981b2807309340b6816b06d6094c01c404f8532) (ReplayFast.packedGroup 2 0x1b6800700060be4005835504860d4c1a7801100ba061400082250402081c1c283b906c200fc0098283015e0d9c1b2826f01be03441df400186da000c008817d000e000414c8297052a018c002835b01c2003402040018006004406480c506da05fc0638183030a002c1aa805d000e090c1148001030e))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert :
    (ReplayFast.runProg 5 (ReplayFast.evenMask 3) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem close {p : Wedge.Path} {w d : List Nat} (hs : Wedge.Sheet p 6 w d) (hc : Higher.crossings p = 6)
    (sub : C6Projection.root ⊆ d) (hf : ∀ k, cut.testBit k = true → Higher.Six.model p d w (k/2) ≠ (k%2 == 0)) : False := by
  have r := C6Projection.rowsSound hs hc sub cut rows rowsOK hf
  have claims : Replay.Claims (Higher.Six.model p d w) store :=
    C6Projection.mkClaims 9 (rows.map Prod.snd) (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 5 3 good prog cert
  simp at hi
end Case5

end C6R7Projected
open C6R7Projected
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem exactProjectedH1Part1 : ∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 let g := f
 ∀ m ∈ ([102090218006732679851279382669469133731510428610747356825124872,2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325 ] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · intro h4 h32 h40 h56 h63 h64 h66 h67 h80 h88 h92 h96 h97 h112 h114 h120 h124 h126 h127
    have m4 : Higher.Six.model (C6Projection.ofZ z) d' w' 4 = false := Bool.eq_false_iff.mpr (fun e => h4 ((C6Projection.modelSeenZ z d' w' 4 (by decide)).mp e))
    have m32 : Higher.Six.model (C6Projection.ofZ z) d' w' 32 = false := Bool.eq_false_iff.mpr (fun e => h32 ((C6Projection.modelSeenZ z d' w' 32 (by decide)).mp e))
    have m40 : Higher.Six.model (C6Projection.ofZ z) d' w' 40 = false := Bool.eq_false_iff.mpr (fun e => h40 ((C6Projection.modelSeenZ z d' w' 40 (by decide)).mp e))
    have m56 : Higher.Six.model (C6Projection.ofZ z) d' w' 56 = true := (C6Projection.modelSeenZ z d' w' 56 (by decide)).mpr h56
    have m63 : Higher.Six.model (C6Projection.ofZ z) d' w' 63 = true := (C6Projection.modelSeenZ z d' w' 63 (by decide)).mpr h63
    have m64 : Higher.Six.model (C6Projection.ofZ z) d' w' 64 = true := (C6Projection.modelSeenZ z d' w' 64 (by decide)).mpr h64
    have m66 : Higher.Six.model (C6Projection.ofZ z) d' w' 66 = false := Bool.eq_false_iff.mpr (fun e => h66 ((C6Projection.modelSeenZ z d' w' 66 (by decide)).mp e))
    have m67 : Higher.Six.model (C6Projection.ofZ z) d' w' 67 = false := Bool.eq_false_iff.mpr (fun e => h67 ((C6Projection.modelSeenZ z d' w' 67 (by decide)).mp e))
    have m80 : Higher.Six.model (C6Projection.ofZ z) d' w' 80 = false := Bool.eq_false_iff.mpr (fun e => h80 ((C6Projection.modelSeenZ z d' w' 80 (by decide)).mp e))
    have m88 : Higher.Six.model (C6Projection.ofZ z) d' w' 88 = false := Bool.eq_false_iff.mpr (fun e => h88 ((C6Projection.modelSeenZ z d' w' 88 (by decide)).mp e))
    have m92 : Higher.Six.model (C6Projection.ofZ z) d' w' 92 = false := Bool.eq_false_iff.mpr (fun e => h92 ((C6Projection.modelSeenZ z d' w' 92 (by decide)).mp e))
    have m96 : Higher.Six.model (C6Projection.ofZ z) d' w' 96 = true := (C6Projection.modelSeenZ z d' w' 96 (by decide)).mpr h96
    have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
    have m112 : Higher.Six.model (C6Projection.ofZ z) d' w' 112 = true := (C6Projection.modelSeenZ z d' w' 112 (by decide)).mpr h112
    have m114 : Higher.Six.model (C6Projection.ofZ z) d' w' 114 = false := Bool.eq_false_iff.mpr (fun e => h114 ((C6Projection.modelSeenZ z d' w' 114 (by decide)).mp e))
    have m120 : Higher.Six.model (C6Projection.ofZ z) d' w' 120 = false := Bool.eq_false_iff.mpr (fun e => h120 ((C6Projection.modelSeenZ z d' w' 120 (by decide)).mp e))
    have m124 : Higher.Six.model (C6Projection.ofZ z) d' w' 124 = true := (C6Projection.modelSeenZ z d' w' 124 (by decide)).mpr h124
    have m126 : Higher.Six.model (C6Projection.ofZ z) d' w' 126 = true := (C6Projection.modelSeenZ z d' w' 126 (by decide)).mpr h126
    have m127 : Higher.Six.model (C6Projection.ofZ z) d' w' 127 = false := Bool.eq_false_iff.mpr (fun e => h127 ((C6Projection.modelSeenZ z d' w' 127 (by decide)).mp e))
    apply Case0.close hs hc sub
    intro k hk
    change (0x620100120000000a010100010000005280020000000100010000000000000100 : Nat).testBit k = true at hk
    rw [show (0x620100120000000a010100010000005280020000000100010000000000000100 : Nat) = (2^8) ||| ((2^64) ||| ((2^80) ||| ((2^113) ||| ((2^127) ||| ((2^129) ||| ((2^132) ||| ((2^134) ||| ((2^160) ||| ((2^176) ||| ((2^184) ||| ((2^193) ||| ((2^195) ||| ((2^225) ||| ((2^228) ||| ((2^240) ||| ((2^249) ||| ((2^253) ||| ((2^254))))))))))))))))))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [m4,m32,m40,m56,m63,m64,m66,m67,m80,m88,m92,m96,m97,m112,m114,m120,m124,m126,m127]
  · intro h4 h5 h9 h12 h17 h28 h32 h33 h35 h36 h39 h40 h42 h43 h44 h48 h62 h63 h64 h76 h80 h88 h90 h92 h96 h97 h104 h112 h116 h120 h124 h127 h128
    have m4 : Higher.Six.model (C6Projection.ofZ z) d' w' 4 = false := Bool.eq_false_iff.mpr (fun e => h4 ((C6Projection.modelSeenZ z d' w' 4 (by decide)).mp e))
    have m5 : Higher.Six.model (C6Projection.ofZ z) d' w' 5 = false := Bool.eq_false_iff.mpr (fun e => h5 ((C6Projection.modelSeenZ z d' w' 5 (by decide)).mp e))
    have m9 : Higher.Six.model (C6Projection.ofZ z) d' w' 9 = false := Bool.eq_false_iff.mpr (fun e => h9 ((C6Projection.modelSeenZ z d' w' 9 (by decide)).mp e))
    have m12 : Higher.Six.model (C6Projection.ofZ z) d' w' 12 = true := (C6Projection.modelSeenZ z d' w' 12 (by decide)).mpr h12
    have m17 : Higher.Six.model (C6Projection.ofZ z) d' w' 17 = false := Bool.eq_false_iff.mpr (fun e => h17 ((C6Projection.modelSeenZ z d' w' 17 (by decide)).mp e))
    have m28 : Higher.Six.model (C6Projection.ofZ z) d' w' 28 = false := Bool.eq_false_iff.mpr (fun e => h28 ((C6Projection.modelSeenZ z d' w' 28 (by decide)).mp e))
    have m32 : Higher.Six.model (C6Projection.ofZ z) d' w' 32 = true := (C6Projection.modelSeenZ z d' w' 32 (by decide)).mpr h32
    have m33 : Higher.Six.model (C6Projection.ofZ z) d' w' 33 = false := Bool.eq_false_iff.mpr (fun e => h33 ((C6Projection.modelSeenZ z d' w' 33 (by decide)).mp e))
    have m35 : Higher.Six.model (C6Projection.ofZ z) d' w' 35 = false := Bool.eq_false_iff.mpr (fun e => h35 ((C6Projection.modelSeenZ z d' w' 35 (by decide)).mp e))
    have m36 : Higher.Six.model (C6Projection.ofZ z) d' w' 36 = true := (C6Projection.modelSeenZ z d' w' 36 (by decide)).mpr h36
    have m39 : Higher.Six.model (C6Projection.ofZ z) d' w' 39 = true := (C6Projection.modelSeenZ z d' w' 39 (by decide)).mpr h39
    have m40 : Higher.Six.model (C6Projection.ofZ z) d' w' 40 = false := Bool.eq_false_iff.mpr (fun e => h40 ((C6Projection.modelSeenZ z d' w' 40 (by decide)).mp e))
    have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = true := (C6Projection.modelSeenZ z d' w' 42 (by decide)).mpr h42
    have m43 : Higher.Six.model (C6Projection.ofZ z) d' w' 43 = true := (C6Projection.modelSeenZ z d' w' 43 (by decide)).mpr h43
    have m44 : Higher.Six.model (C6Projection.ofZ z) d' w' 44 = false := Bool.eq_false_iff.mpr (fun e => h44 ((C6Projection.modelSeenZ z d' w' 44 (by decide)).mp e))
    have m48 : Higher.Six.model (C6Projection.ofZ z) d' w' 48 = false := Bool.eq_false_iff.mpr (fun e => h48 ((C6Projection.modelSeenZ z d' w' 48 (by decide)).mp e))
    have m62 : Higher.Six.model (C6Projection.ofZ z) d' w' 62 = true := (C6Projection.modelSeenZ z d' w' 62 (by decide)).mpr h62
    have m63 : Higher.Six.model (C6Projection.ofZ z) d' w' 63 = false := Bool.eq_false_iff.mpr (fun e => h63 ((C6Projection.modelSeenZ z d' w' 63 (by decide)).mp e))
    have m64 : Higher.Six.model (C6Projection.ofZ z) d' w' 64 = true := (C6Projection.modelSeenZ z d' w' 64 (by decide)).mpr h64
    have m76 : Higher.Six.model (C6Projection.ofZ z) d' w' 76 = false := Bool.eq_false_iff.mpr (fun e => h76 ((C6Projection.modelSeenZ z d' w' 76 (by decide)).mp e))
    have m80 : Higher.Six.model (C6Projection.ofZ z) d' w' 80 = false := Bool.eq_false_iff.mpr (fun e => h80 ((C6Projection.modelSeenZ z d' w' 80 (by decide)).mp e))
    have m88 : Higher.Six.model (C6Projection.ofZ z) d' w' 88 = false := Bool.eq_false_iff.mpr (fun e => h88 ((C6Projection.modelSeenZ z d' w' 88 (by decide)).mp e))
    have m90 : Higher.Six.model (C6Projection.ofZ z) d' w' 90 = true := (C6Projection.modelSeenZ z d' w' 90 (by decide)).mpr h90
    have m92 : Higher.Six.model (C6Projection.ofZ z) d' w' 92 = false := Bool.eq_false_iff.mpr (fun e => h92 ((C6Projection.modelSeenZ z d' w' 92 (by decide)).mp e))
    have m96 : Higher.Six.model (C6Projection.ofZ z) d' w' 96 = true := (C6Projection.modelSeenZ z d' w' 96 (by decide)).mpr h96
    have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
    have m104 : Higher.Six.model (C6Projection.ofZ z) d' w' 104 = false := Bool.eq_false_iff.mpr (fun e => h104 ((C6Projection.modelSeenZ z d' w' 104 (by decide)).mp e))
    have m112 : Higher.Six.model (C6Projection.ofZ z) d' w' 112 = true := (C6Projection.modelSeenZ z d' w' 112 (by decide)).mpr h112
    have m116 : Higher.Six.model (C6Projection.ofZ z) d' w' 116 = false := Bool.eq_false_iff.mpr (fun e => h116 ((C6Projection.modelSeenZ z d' w' 116 (by decide)).mp e))
    have m120 : Higher.Six.model (C6Projection.ofZ z) d' w' 120 = true := (C6Projection.modelSeenZ z d' w' 120 (by decide)).mpr h120
    have m124 : Higher.Six.model (C6Projection.ofZ z) d' w' 124 = true := (C6Projection.modelSeenZ z d' w' 124 (by decide)).mpr h124
    have m127 : Higher.Six.model (C6Projection.ofZ z) d' w' 127 = true := (C6Projection.modelSeenZ z d' w' 127 (by decide)).mpr h127
    have m128 : Higher.Six.model (C6Projection.ofZ z) d' w' 128 = false := Bool.eq_false_iff.mpr (fun e => h128 ((C6Projection.modelSeenZ z d' w' 128 (by decide)).mp e))
    apply Case1.close hs hc sub
    intro k hk
    change (0x1820201020001000a01210001010000026000000101a182460100000402040500 : Nat).testBit k = true at hk
    rw [show (0x1820201020001000a01210001010000026000000101a182460100000402040500 : Nat) = (2^8) ||| ((2^10) ||| ((2^18) ||| ((2^25) ||| ((2^34) ||| ((2^56) ||| ((2^65) ||| ((2^66) ||| ((2^70) ||| ((2^73) ||| ((2^79) ||| ((2^80) ||| ((2^85) ||| ((2^87) ||| ((2^88) ||| ((2^96) ||| ((2^125) ||| ((2^126) ||| ((2^129) ||| ((2^152) ||| ((2^160) ||| ((2^176) ||| ((2^181) ||| ((2^184) ||| ((2^193) ||| ((2^195) ||| ((2^208) ||| ((2^225) ||| ((2^232) ||| ((2^241) ||| ((2^249) ||| ((2^255) ||| ((2^256))))))))))))))))))))))))))))))))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [m4,m5,m9,m12,m17,m28,m32,m33,m35,m36,m39,m40,m42,m43,m44,m48,m62,m63,m64,m76,m80,m88,m90,m92,m96,m97,m104,m112,m116,m120,m124,m127,m128]
  · intro h4 h12 h15 h16 h24 h30 h32 h38 h40 h42 h44 h56 h60 h76 h80 h86 h88 h92 h95 h96 h97 h109 h120 h124 h126 h128
    have m4 : Higher.Six.model (C6Projection.ofZ z) d' w' 4 = false := Bool.eq_false_iff.mpr (fun e => h4 ((C6Projection.modelSeenZ z d' w' 4 (by decide)).mp e))
    have m12 : Higher.Six.model (C6Projection.ofZ z) d' w' 12 = true := (C6Projection.modelSeenZ z d' w' 12 (by decide)).mpr h12
    have m15 : Higher.Six.model (C6Projection.ofZ z) d' w' 15 = false := Bool.eq_false_iff.mpr (fun e => h15 ((C6Projection.modelSeenZ z d' w' 15 (by decide)).mp e))
    have m16 : Higher.Six.model (C6Projection.ofZ z) d' w' 16 = false := Bool.eq_false_iff.mpr (fun e => h16 ((C6Projection.modelSeenZ z d' w' 16 (by decide)).mp e))
    have m24 : Higher.Six.model (C6Projection.ofZ z) d' w' 24 = false := Bool.eq_false_iff.mpr (fun e => h24 ((C6Projection.modelSeenZ z d' w' 24 (by decide)).mp e))
    have m30 : Higher.Six.model (C6Projection.ofZ z) d' w' 30 = false := Bool.eq_false_iff.mpr (fun e => h30 ((C6Projection.modelSeenZ z d' w' 30 (by decide)).mp e))
    have m32 : Higher.Six.model (C6Projection.ofZ z) d' w' 32 = true := (C6Projection.modelSeenZ z d' w' 32 (by decide)).mpr h32
    have m38 : Higher.Six.model (C6Projection.ofZ z) d' w' 38 = true := (C6Projection.modelSeenZ z d' w' 38 (by decide)).mpr h38
    have m40 : Higher.Six.model (C6Projection.ofZ z) d' w' 40 = false := Bool.eq_false_iff.mpr (fun e => h40 ((C6Projection.modelSeenZ z d' w' 40 (by decide)).mp e))
    have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = true := (C6Projection.modelSeenZ z d' w' 42 (by decide)).mpr h42
    have m44 : Higher.Six.model (C6Projection.ofZ z) d' w' 44 = false := Bool.eq_false_iff.mpr (fun e => h44 ((C6Projection.modelSeenZ z d' w' 44 (by decide)).mp e))
    have m56 : Higher.Six.model (C6Projection.ofZ z) d' w' 56 = false := Bool.eq_false_iff.mpr (fun e => h56 ((C6Projection.modelSeenZ z d' w' 56 (by decide)).mp e))
    have m60 : Higher.Six.model (C6Projection.ofZ z) d' w' 60 = false := Bool.eq_false_iff.mpr (fun e => h60 ((C6Projection.modelSeenZ z d' w' 60 (by decide)).mp e))
    have m76 : Higher.Six.model (C6Projection.ofZ z) d' w' 76 = false := Bool.eq_false_iff.mpr (fun e => h76 ((C6Projection.modelSeenZ z d' w' 76 (by decide)).mp e))
    have m80 : Higher.Six.model (C6Projection.ofZ z) d' w' 80 = false := Bool.eq_false_iff.mpr (fun e => h80 ((C6Projection.modelSeenZ z d' w' 80 (by decide)).mp e))
    have m86 : Higher.Six.model (C6Projection.ofZ z) d' w' 86 = false := Bool.eq_false_iff.mpr (fun e => h86 ((C6Projection.modelSeenZ z d' w' 86 (by decide)).mp e))
    have m88 : Higher.Six.model (C6Projection.ofZ z) d' w' 88 = false := Bool.eq_false_iff.mpr (fun e => h88 ((C6Projection.modelSeenZ z d' w' 88 (by decide)).mp e))
    have m92 : Higher.Six.model (C6Projection.ofZ z) d' w' 92 = false := Bool.eq_false_iff.mpr (fun e => h92 ((C6Projection.modelSeenZ z d' w' 92 (by decide)).mp e))
    have m95 : Higher.Six.model (C6Projection.ofZ z) d' w' 95 = false := Bool.eq_false_iff.mpr (fun e => h95 ((C6Projection.modelSeenZ z d' w' 95 (by decide)).mp e))
    have m96 : Higher.Six.model (C6Projection.ofZ z) d' w' 96 = true := (C6Projection.modelSeenZ z d' w' 96 (by decide)).mpr h96
    have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
    have m109 : Higher.Six.model (C6Projection.ofZ z) d' w' 109 = false := Bool.eq_false_iff.mpr (fun e => h109 ((C6Projection.modelSeenZ z d' w' 109 (by decide)).mp e))
    have m120 : Higher.Six.model (C6Projection.ofZ z) d' w' 120 = true := (C6Projection.modelSeenZ z d' w' 120 (by decide)).mpr h120
    have m124 : Higher.Six.model (C6Projection.ofZ z) d' w' 124 = true := (C6Projection.modelSeenZ z d' w' 124 (by decide)).mpr h124
    have m126 : Higher.Six.model (C6Projection.ofZ z) d' w' 126 = true := (C6Projection.modelSeenZ z d' w' 126 (by decide)).mpr h126
    have m128 : Higher.Six.model (C6Projection.ofZ z) d' w' 128 = false := Bool.eq_false_iff.mpr (fun e => h128 ((C6Projection.modelSeenZ z d' w' 128 (by decide)).mp e))
    apply Case2.close hs hc sub
    intro k hk
    change (0x1220200000400000a410110010100000001010000012120021001000142000100 : Nat).testBit k = true at hk
    rw [show (0x1220200000400000a410110010100000001010000012120021001000142000100 : Nat) = (2^8) ||| ((2^25) ||| ((2^30) ||| ((2^32) ||| ((2^48) ||| ((2^60) ||| ((2^65) ||| ((2^77) ||| ((2^80) ||| ((2^85) ||| ((2^88) ||| ((2^112) ||| ((2^120) ||| ((2^152) ||| ((2^160) ||| ((2^172) ||| ((2^176) ||| ((2^184) ||| ((2^190) ||| ((2^193) ||| ((2^195) ||| ((2^218) ||| ((2^241) ||| ((2^249) ||| ((2^253) ||| ((2^256)))))))))))))))))))))))))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [m4,m12,m15,m16,m24,m30,m32,m38,m40,m42,m44,m56,m60,m76,m80,m86,m88,m92,m95,m96,m97,m109,m120,m124,m126,m128]
  · intro h4 h12 h16 h32 h34 h35 h36 h40 h42 h43 h44 h52 h64 h76 h92 h97 h104 h112 h116 h120 h124 h126 h127
    have m4 : Higher.Six.model (C6Projection.ofZ z) d' w' 4 = false := Bool.eq_false_iff.mpr (fun e => h4 ((C6Projection.modelSeenZ z d' w' 4 (by decide)).mp e))
    have m12 : Higher.Six.model (C6Projection.ofZ z) d' w' 12 = true := (C6Projection.modelSeenZ z d' w' 12 (by decide)).mpr h12
    have m16 : Higher.Six.model (C6Projection.ofZ z) d' w' 16 = false := Bool.eq_false_iff.mpr (fun e => h16 ((C6Projection.modelSeenZ z d' w' 16 (by decide)).mp e))
    have m32 : Higher.Six.model (C6Projection.ofZ z) d' w' 32 = true := (C6Projection.modelSeenZ z d' w' 32 (by decide)).mpr h32
    have m34 : Higher.Six.model (C6Projection.ofZ z) d' w' 34 = false := Bool.eq_false_iff.mpr (fun e => h34 ((C6Projection.modelSeenZ z d' w' 34 (by decide)).mp e))
    have m35 : Higher.Six.model (C6Projection.ofZ z) d' w' 35 = false := Bool.eq_false_iff.mpr (fun e => h35 ((C6Projection.modelSeenZ z d' w' 35 (by decide)).mp e))
    have m36 : Higher.Six.model (C6Projection.ofZ z) d' w' 36 = true := (C6Projection.modelSeenZ z d' w' 36 (by decide)).mpr h36
    have m40 : Higher.Six.model (C6Projection.ofZ z) d' w' 40 = false := Bool.eq_false_iff.mpr (fun e => h40 ((C6Projection.modelSeenZ z d' w' 40 (by decide)).mp e))
    have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = true := (C6Projection.modelSeenZ z d' w' 42 (by decide)).mpr h42
    have m43 : Higher.Six.model (C6Projection.ofZ z) d' w' 43 = true := (C6Projection.modelSeenZ z d' w' 43 (by decide)).mpr h43
    have m44 : Higher.Six.model (C6Projection.ofZ z) d' w' 44 = false := Bool.eq_false_iff.mpr (fun e => h44 ((C6Projection.modelSeenZ z d' w' 44 (by decide)).mp e))
    have m52 : Higher.Six.model (C6Projection.ofZ z) d' w' 52 = false := Bool.eq_false_iff.mpr (fun e => h52 ((C6Projection.modelSeenZ z d' w' 52 (by decide)).mp e))
    have m64 : Higher.Six.model (C6Projection.ofZ z) d' w' 64 = true := (C6Projection.modelSeenZ z d' w' 64 (by decide)).mpr h64
    have m76 : Higher.Six.model (C6Projection.ofZ z) d' w' 76 = false := Bool.eq_false_iff.mpr (fun e => h76 ((C6Projection.modelSeenZ z d' w' 76 (by decide)).mp e))
    have m92 : Higher.Six.model (C6Projection.ofZ z) d' w' 92 = false := Bool.eq_false_iff.mpr (fun e => h92 ((C6Projection.modelSeenZ z d' w' 92 (by decide)).mp e))
    have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
    have m104 : Higher.Six.model (C6Projection.ofZ z) d' w' 104 = false := Bool.eq_false_iff.mpr (fun e => h104 ((C6Projection.modelSeenZ z d' w' 104 (by decide)).mp e))
    have m112 : Higher.Six.model (C6Projection.ofZ z) d' w' 112 = true := (C6Projection.modelSeenZ z d' w' 112 (by decide)).mpr h112
    have m116 : Higher.Six.model (C6Projection.ofZ z) d' w' 116 = false := Bool.eq_false_iff.mpr (fun e => h116 ((C6Projection.modelSeenZ z d' w' 116 (by decide)).mp e))
    have m120 : Higher.Six.model (C6Projection.ofZ z) d' w' 120 = true := (C6Projection.modelSeenZ z d' w' 120 (by decide)).mpr h120
    have m124 : Higher.Six.model (C6Projection.ofZ z) d' w' 124 = true := (C6Projection.modelSeenZ z d' w' 124 (by decide)).mpr h124
    have m126 : Higher.Six.model (C6Projection.ofZ z) d' w' 126 = true := (C6Projection.modelSeenZ z d' w' 126 (by decide)).mpr h126
    have m127 : Higher.Six.model (C6Projection.ofZ z) d' w' 127 = true := (C6Projection.modelSeenZ z d' w' 127 (by decide)).mpr h127
    apply Case3.close hs hc sub
    intro k hk
    change (0xa20201020001000801000000010000020000010001a102520000000102000100 : Nat).testBit k = true at hk
    rw [show (0xa20201020001000801000000010000020000010001a102520000000102000100 : Nat) = (2^8) ||| ((2^25) ||| ((2^32) ||| ((2^65) ||| ((2^68) ||| ((2^70) ||| ((2^73) ||| ((2^80) ||| ((2^85) ||| ((2^87) ||| ((2^88) ||| ((2^104) ||| ((2^129) ||| ((2^152) ||| ((2^184) ||| ((2^195) ||| ((2^208) ||| ((2^225) ||| ((2^232) ||| ((2^241) ||| ((2^249) ||| ((2^253) ||| ((2^255))))))))))))))))))))))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [m4,m12,m16,m32,m34,m35,m36,m40,m42,m43,m44,m52,m64,m76,m92,m97,m104,m112,m116,m120,m124,m126,m127]
  · intro h4 h32 h63 h66 h67 h79 h80 h88 h92 h96 h97 h104 h112 h114 h120 h124 h126
    have m4 : Higher.Six.model (C6Projection.ofZ z) d' w' 4 = false := Bool.eq_false_iff.mpr (fun e => h4 ((C6Projection.modelSeenZ z d' w' 4 (by decide)).mp e))
    have m32 : Higher.Six.model (C6Projection.ofZ z) d' w' 32 = false := Bool.eq_false_iff.mpr (fun e => h32 ((C6Projection.modelSeenZ z d' w' 32 (by decide)).mp e))
    have m63 : Higher.Six.model (C6Projection.ofZ z) d' w' 63 = true := (C6Projection.modelSeenZ z d' w' 63 (by decide)).mpr h63
    have m66 : Higher.Six.model (C6Projection.ofZ z) d' w' 66 = false := Bool.eq_false_iff.mpr (fun e => h66 ((C6Projection.modelSeenZ z d' w' 66 (by decide)).mp e))
    have m67 : Higher.Six.model (C6Projection.ofZ z) d' w' 67 = false := Bool.eq_false_iff.mpr (fun e => h67 ((C6Projection.modelSeenZ z d' w' 67 (by decide)).mp e))
    have m79 : Higher.Six.model (C6Projection.ofZ z) d' w' 79 = true := (C6Projection.modelSeenZ z d' w' 79 (by decide)).mpr h79
    have m80 : Higher.Six.model (C6Projection.ofZ z) d' w' 80 = false := Bool.eq_false_iff.mpr (fun e => h80 ((C6Projection.modelSeenZ z d' w' 80 (by decide)).mp e))
    have m88 : Higher.Six.model (C6Projection.ofZ z) d' w' 88 = false := Bool.eq_false_iff.mpr (fun e => h88 ((C6Projection.modelSeenZ z d' w' 88 (by decide)).mp e))
    have m92 : Higher.Six.model (C6Projection.ofZ z) d' w' 92 = false := Bool.eq_false_iff.mpr (fun e => h92 ((C6Projection.modelSeenZ z d' w' 92 (by decide)).mp e))
    have m96 : Higher.Six.model (C6Projection.ofZ z) d' w' 96 = true := (C6Projection.modelSeenZ z d' w' 96 (by decide)).mpr h96
    have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
    have m104 : Higher.Six.model (C6Projection.ofZ z) d' w' 104 = false := Bool.eq_false_iff.mpr (fun e => h104 ((C6Projection.modelSeenZ z d' w' 104 (by decide)).mp e))
    have m112 : Higher.Six.model (C6Projection.ofZ z) d' w' 112 = true := (C6Projection.modelSeenZ z d' w' 112 (by decide)).mpr h112
    have m114 : Higher.Six.model (C6Projection.ofZ z) d' w' 114 = false := Bool.eq_false_iff.mpr (fun e => h114 ((C6Projection.modelSeenZ z d' w' 114 (by decide)).mp e))
    have m120 : Higher.Six.model (C6Projection.ofZ z) d' w' 120 = true := (C6Projection.modelSeenZ z d' w' 120 (by decide)).mpr h120
    have m124 : Higher.Six.model (C6Projection.ofZ z) d' w' 124 = true := (C6Projection.modelSeenZ z d' w' 124 (by decide)).mpr h124
    have m126 : Higher.Six.model (C6Projection.ofZ z) d' w' 126 = true := (C6Projection.modelSeenZ z d' w' 126 (by decide)).mpr h126
    apply Case4.close hs hc sub
    intro k hk
    change (0x220200120001000a010100018000005080000000000000010000000000000100 : Nat).testBit k = true at hk
    rw [show (0x220200120001000a010100018000005080000000000000010000000000000100 : Nat) = (2^8) ||| ((2^64) ||| ((2^127) ||| ((2^132) ||| ((2^134) ||| ((2^159) ||| ((2^160) ||| ((2^176) ||| ((2^184) ||| ((2^193) ||| ((2^195) ||| ((2^208) ||| ((2^225) ||| ((2^228) ||| ((2^241) ||| ((2^249) ||| ((2^253))))))))))))))))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [m4,m32,m63,m66,m67,m79,m80,m88,m92,m96,m97,m104,m112,m114,m120,m124,m126]
  · intro h38 h40 h44 h79 h80 h88 h92 h96 h97 h104 h112 h120 h124 h126 h127
    have m38 : Higher.Six.model (C6Projection.ofZ z) d' w' 38 = true := (C6Projection.modelSeenZ z d' w' 38 (by decide)).mpr h38
    have m40 : Higher.Six.model (C6Projection.ofZ z) d' w' 40 = false := Bool.eq_false_iff.mpr (fun e => h40 ((C6Projection.modelSeenZ z d' w' 40 (by decide)).mp e))
    have m44 : Higher.Six.model (C6Projection.ofZ z) d' w' 44 = false := Bool.eq_false_iff.mpr (fun e => h44 ((C6Projection.modelSeenZ z d' w' 44 (by decide)).mp e))
    have m79 : Higher.Six.model (C6Projection.ofZ z) d' w' 79 = false := Bool.eq_false_iff.mpr (fun e => h79 ((C6Projection.modelSeenZ z d' w' 79 (by decide)).mp e))
    have m80 : Higher.Six.model (C6Projection.ofZ z) d' w' 80 = false := Bool.eq_false_iff.mpr (fun e => h80 ((C6Projection.modelSeenZ z d' w' 80 (by decide)).mp e))
    have m88 : Higher.Six.model (C6Projection.ofZ z) d' w' 88 = false := Bool.eq_false_iff.mpr (fun e => h88 ((C6Projection.modelSeenZ z d' w' 88 (by decide)).mp e))
    have m92 : Higher.Six.model (C6Projection.ofZ z) d' w' 92 = false := Bool.eq_false_iff.mpr (fun e => h92 ((C6Projection.modelSeenZ z d' w' 92 (by decide)).mp e))
    have m96 : Higher.Six.model (C6Projection.ofZ z) d' w' 96 = true := (C6Projection.modelSeenZ z d' w' 96 (by decide)).mpr h96
    have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
    have m104 : Higher.Six.model (C6Projection.ofZ z) d' w' 104 = false := Bool.eq_false_iff.mpr (fun e => h104 ((C6Projection.modelSeenZ z d' w' 104 (by decide)).mp e))
    have m112 : Higher.Six.model (C6Projection.ofZ z) d' w' 112 = true := (C6Projection.modelSeenZ z d' w' 112 (by decide)).mpr h112
    have m120 : Higher.Six.model (C6Projection.ofZ z) d' w' 120 = true := (C6Projection.modelSeenZ z d' w' 120 (by decide)).mpr h120
    have m124 : Higher.Six.model (C6Projection.ofZ z) d' w' 124 = true := (C6Projection.modelSeenZ z d' w' 124 (by decide)).mpr h124
    have m126 : Higher.Six.model (C6Projection.ofZ z) d' w' 126 = true := (C6Projection.modelSeenZ z d' w' 126 (by decide)).mpr h126
    have m127 : Higher.Six.model (C6Projection.ofZ z) d' w' 127 = false := Bool.eq_false_iff.mpr (fun e => h127 ((C6Projection.modelSeenZ z d' w' 127 (by decide)).mp e))
    apply Case5.close hs hc sub
    intro k hk
    change (0x620200020001000a010100014000000000000000010120000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x620200020001000a010100014000000000000000010120000000000000000000 : Nat) = (2^77) ||| ((2^80) ||| ((2^88) ||| ((2^158) ||| ((2^160) ||| ((2^176) ||| ((2^184) ||| ((2^193) ||| ((2^195) ||| ((2^208) ||| ((2^225) ||| ((2^241) ||| ((2^249) ||| ((2^253) ||| ((2^254))))))))))))))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [m38,m40,m44,m79,m80,m88,m92,m96,m97,m104,m112,m120,m124,m126,m127]

#print axioms exactProjectedH1Part1
