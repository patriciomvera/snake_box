import Mathlib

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
theorem chooseC (h : Labels f idx p m) (hm : Nat.lt 0 m) (hx : inside x) :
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
    (hi : Nat.lt i m) (hj : Nat.lt j m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : Nat.lt i m) :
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
  rw [List.take_of_length_le (by rw [trackLen] <;> exact Nat.le_refl _),e]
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
    exact chooseC _ _ labels.1 (Nat.zero_lt_succ 2) ok
  | choose5 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.2 (Nat.zero_lt_succ 4) ok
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
def cut : Nat := 0x200000008008000040000005200000000001000000000000000000000
private def rows0 : List C6Projection.Row := [((.pin 0 0), 0x2),
((.pin 0 1), 0x82),
((.pin 12 0), 0x1a),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.low 1 [2, 3, 5, 9, 17, 33]), 0x2041081101201401802003),
((.up 2 [1, 6, 10]), 0x2a03402803),
((.up 2 [1, 10, 18]), 0x4a05402803),
((.up 2 [1, 10, 34]), 0x8a05402803),
((.low 3 [4, 7, 11, 19, 35, 67]), 0x4182302602c03804007),
((.up 4 [8, 12, 20]), 0x5206408809),
((.up 4 [8, 12, 36]), 0x9206408809),
((.up 4 [8, 20, 36]), 0x920a408809),
((.cycle [4, 8, 68, 72]), 0x12222408809),
((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.up 7 [8, 3, 23]), 0x5e04407807),
((.up 7 [8, 15, 23]), 0x5e07c0880f),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.low 7 [5, 3, 15, 23, 39, 71]), 0x21c2382702e03c03c05006),
((.cycle [7, 8, 71, 72]), 0x12223c0880f),
((.endpt 6 0), 0x87903),
((.up 8 [7, 16, 72]), 0x1220840880f),
((.up 8 [4, 16, 72]), 0x12208408809),
((.up 8 [16, 24, 72]), 0x1220c410811),
((.up 8 [16, 40, 72]), 0x12214410811),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x2201401802002203806008),
((.cycle [8, 16, 72, 80]), 0x14224410811),
((.cycle [8, 24, 72, 88]), 0x16224418811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.cycle [8, 40, 72, 104]), 0x1a224428811),
((.up 10 [12, 26, 74]), 0x12a0d40c815),
((.low 10 [9, 14, 2, 26, 42, 74]), 0x4504a03403805409004),
((.endpt 9 0), 0x8a903),
((.up 11 [12, 3, 27]), 0x6e0640b807),
((.up 11 [12, 27, 43]), 0xae0dc0c817),
((.up 11 [12, 43, 75]), 0x12e15c0c817),
((.up 12 [10, 16, 76]), 0x1320840c815),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x2302602c0380400640a008),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x2302602c0380400640b008),
((.low 12 [11, 10, 4, 28, 44, 76]), 0x2302602c0380320580a008),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x2301601c0200320580a008),
((.endpt 11 2), 0x8c907),
((.endpt 11 7), 0x8c911),
((.up 13 [14, 15, 77]), 0x13607c0e81b),
((.up 13 [14, 45, 77]), 0x13616c0e81b),
((.cycle [13, 29, 77, 93]), 0x17626c1d81b),
((.cycle [13, 45, 77, 109]), 0x1b626c2d81b),
((.up 14 [13, 10, 6]), 0x3a06c0a80d),
((.up 16 [14, 12, 8]), 0x420740c811),
((.up 16 [12, 8, 32]), 0x820840c811),
((.up 16 [12, 8, 48]), 0xc20840c811),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.low 18 [17, 22, 26, 2, 50, 82]), 0x2482903203405809411004),
((.endpt 17 0), 0x92903),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 83]), 0x14e0dc14827),
((.up 19 [23, 27, 3]), 0x6e0bc13807)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 19 [23, 27, 51]), 0xce0dc17827),
((.up 20 [18, 52, 84]), 0x1521a414825),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.low 20 [19, 18, 24, 28, 4, 84]), 0x2502a01c03005209812008),
((.low 20 [19, 18, 24, 28, 4, 52]), 0x2501a01c03005209812008),
((.endpt 19 11), 0x94919),
((.low 21 [23, 17, 29, 5, 53, 85]), 0x2542a83503a05c0ac1100a),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.endpt 21 7), 0x96911),
((.endpt 21 11), 0x96919),
((.endpt 21 19), 0x96929),
((.up 24 [23, 20, 8]), 0x620bc14811),
((.up 24 [23, 32, 8]), 0x820c417811),
((.up 24 [23, 8, 56]), 0xe20c417811),
((.up 24 [22, 20, 8]), 0x620b414811),
((.up 24 [22, 32, 8]), 0x820c416811),
((.up 24 [20, 32, 8]), 0x820c414811),
((.up 24 [20, 8, 56]), 0xe20c414811),
((.up 24 [32, 8, 56]), 0xe210418811),
((.up 25 [26, 27, 57]), 0xe60dc1a833),
((.up 26 [25, 18, 10]), 0x6a0cc12815),
((.up 26 [30, 58, 90]), 0x16a1d41e835),
((.up 26 [18, 10, 90]), 0x16a0d412815),
((.up 26 [18, 58, 90]), 0x16a1d41a825),
((.up 27 [31, 19, 91]), 0xfc1b827),
((.low 27 [28, 25, 31, 19, 11, 59]), 0x26c1d81f03806e0c813016),
((.up 28 [27, 26, 32]), 0x820e41b835),
((.up 28 [27, 26, 20]), 0x720dc1a829),
((.up 28 [27, 26, 12]), 0x720dc1a819),
((.up 28 [27, 26, 60]), 0xf20e41b835)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.up 28 [27, 26, 92]), 0x1720e41b835),
((.up 28 [27, 32, 12]), 0x820e41b819),
((.up 28 [27, 32, 60]), 0xf21041c837),
((.up 28 [27, 20, 12]), 0x720dc14819),
((.up 28 [27, 20, 60]), 0xf20e41b829),
((.up 28 [27, 12, 60]), 0xf20e41b819),
((.up 28 [27, 12, 92]), 0x1720e41b819),
((.up 28 [26, 32, 20]), 0x820e41a829),
((.up 28 [26, 20, 12]), 0x720d414819),
((.up 28 [26, 12, 60]), 0xf20e41a819),
((.up 28 [32, 20, 12]), 0x820e414819),
((.up 28 [20, 12, 60]), 0xf20e414819),
((.cycle [28, 32, 60, 64]), 0x1e420839),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 62]), 0xfa1041e835),
((.up 30 [32, 22, 62]), 0xfa1041e82d),
((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.up 30 [22, 62, 94]), 0x17a1f41e82d),
((.cycle [30, 32, 62, 64]), 0x1f42083d),
((.up 31 [32, 27, 23]), 0x820fc1b82f),
((.up 31 [32, 27, 63]), 0xfe1041f837),
((.up 31 [32, 27, 95]), 0x17e1041f837),
((.up 32 [31, 64, 96]), 0x3042083f),
((.up 32 [24, 64, 96]), 0x30420831),
((.low 32 [31, 30, 28, 24, 16, 96]), 0x2803002083e0780e018020),
((.endpt 31 7), 0xa0911),
((.endpt 31 11), 0xa0919),
((.endpt 31 19), 0xa0929),
((.endpt 31 26), 0xa0937),
((.up 34 [36, 38, 50]), 0xca13424845),
((.up 34 [36, 38, 2]), 0x9a12422805)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x290320340580a012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x290320340580a012423008),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x2901a02c05009211822008),
((.endpt 35 7), 0xa4911),
((.endpt 35 11), 0xa4919),
((.endpt 35 19), 0xa4929),
((.endpt 35 31), 0xa4941),
((.up 37 [38, 39, 45]), 0xb613c2684b),
((.up 37 [38, 39, 53]), 0xd613c2684b),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.endpt 38 7), 0xa7911),
((.endpt 38 11), 0xa7919),
((.endpt 38 19), 0xa7929),
((.endpt 38 35), 0xa7949),
((.up 40 [39, 38, 8]), 0xa213c26811),
((.up 40 [39, 36, 8]), 0xa213c24811),
((.up 40 [38, 36, 8]), 0xa213424811),
((.up 40 [36, 48, 8]), 0xc214424811),
((.up 40 [36, 56, 8]), 0xe214424811),
((.up 40 [48, 56, 8]), 0xe218428811),
((.low 41 [42, 45, 33, 57, 9, 105]), 0x548690720b414c21012),
((.endpt 40 0), 0xa9903),
((.endpt 40 20), 0xa992b),
((.up 43 [47, 59, 11]), 0xee17c2b817),
((.up 43 [35, 59, 11]), 0xee15c23817),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.endpt 42 11), 0xab919)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.endpt 42 35), 0xab949),
((.endpt 42 38), 0xab94f),
((.up 44 [43, 48, 36]), 0xc21642b849),
((.up 44 [43, 48, 12]), 0xc21642b819),
((.up 44 [43, 36, 12]), 0xb215c24819),
((.up 44 [43, 60, 12]), 0xf21642b819),
((.up 44 [36, 60, 12]), 0xf216424819),
((.cycle [44, 48, 60, 64]), 0x1e430859),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [43, 39, 63]), 0xfe17c2b84f),
((.up 47 [43, 39, 111]), 0x1be17c2b84f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.up 48 [44, 64, 112]), 0x30859),
((.up 49 [53, 57, 113]), 0x1c61cc35863),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022),
((.endpt 48 0), 0xb1903),
((.endpt 48 40), 0xb1953),
((.up 50 [49, 58, 34]), 0xea19431845),
((.low 51 [52, 55, 59, 35, 19, 115]), 0x2cc3983b06e0d019c23026),
((.endpt 50 2), 0xb3907),
((.up 52 [51, 36, 20]), 0xd219c24829),
((.up 52 [50, 36, 20]), 0xd219424829),
((.up 52 [56, 60, 36]), 0xf21c434849),
((.up 52 [56, 60, 116]), 0x1d21e438869),
((.up 52 [56, 36, 20]), 0xe21a424829),
((.up 52 [56, 36, 116]), 0x1d21c434849),
((.up 52 [56, 20, 116]), 0x1d21c434829),
((.up 52 [60, 36, 20]), 0xf21a424829),
((.up 52 [60, 36, 116]), 0x1d21e434849),
((.up 52 [60, 20, 116]), 0x1d21e434829),
((.up 52 [36, 20, 116]), 0x1d21a424829)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.cycle [52, 56, 60, 64]), 0x1e438869),
((.up 54 [56, 62, 38]), 0xfa1c43684d),
((.up 54 [56, 38, 22]), 0xe21b42682d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.cycle [54, 56, 62, 64]), 0x1f43886d),
((.up 55 [56, 39, 23]), 0xe21bc2782f),
((.up 55 [56, 39, 119]), 0x1de1c43784f),
((.up 55 [51, 39, 23]), 0xde19c2782f),
((.up 55 [63, 39, 23]), 0xfe1bc2782f),
((.up 55 [63, 39, 119]), 0x1de1fc3784f),
((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.up 55 [39, 23, 119]), 0x1de1bc2782f),
((.low 56 [55, 54, 52, 40, 24, 120]), 0x2e03c03886e0d81a028030),
((.endpt 55 19), 0xb8929),
((.endpt 55 35), 0xb8949),
((.up 57 [58, 49, 41]), 0xea1cc31853),
((.up 58 [57, 60, 26]), 0xf21d439835),
((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 62, 122]), 0x1ea1f43c875),
((.up 58 [60, 50, 26]), 0xf21d432835),
((.up 58 [60, 26, 122]), 0x1ea1e43a835),
((.low 58 [57, 62, 50, 42, 26, 122]), 0x5d07a07c0ea1c832034),
((.cycle [58, 60, 62, 64]), 0x1f43c875),
((.endpt 57 0), 0xba903),
((.up 59 [60, 63, 27]), 0xfe1e43b837),
((.up 59 [60, 43, 27]), 0xf21dc2b837),
((.up 59 [60, 43, 123]), 0x1ee1e43b857),
((.up 59 [60, 27, 123]), 0x1ee1e43b837),
((.up 59 [63, 43, 27]), 0xfe1dc2b837),
((.up 59 [51, 43, 27]), 0xee19c2b837),
((.up 59 [43, 27, 123]), 0x1ee1dc2b837)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.low 60 [59, 58, 52, 44, 28, 124]), 0x2f03e03c8760e81a02c038),
((.endpt 59 7), 0xbc911),
((.endpt 59 11), 0xbc919),
((.endpt 59 19), 0xbc929),
((.endpt 59 35), 0xbc949),
((.up 61 [63, 53, 125]), 0x1f61fc3d86b),
((.low 62 [61, 58, 54, 46, 30, 126]), 0x2f83f03e87a0e81b02e03c),
((.endpt 61 7), 0xbe911),
((.endpt 61 19), 0xbe929),
((.endpt 61 35), 0xbe949),
((.up 64 [63, 62, 60]), 0x1fc3e879),
((.up 64 [63, 62, 56]), 0x1fc3e871),
((.up 64 [63, 62, 48]), 0x1fc3e861),
((.up 64 [63, 62, 32]), 0x1fc3e841),
((.up 64 [63, 60, 56]), 0x1fc3c871),
((.up 64 [63, 60, 48]), 0x1fc3c861),
((.up 64 [63, 60, 32]), 0x1fc3c841),
((.up 64 [63, 56, 48]), 0x1fc38861),
((.up 64 [63, 56, 32]), 0x1fc38841),
((.up 64 [62, 60, 56]), 0x1f43c871),
((.up 64 [62, 60, 48]), 0x1f43c861),
((.up 64 [62, 60, 32]), 0x1f43c841),
((.up 64 [62, 56, 48]), 0x1f438861),
((.up 64 [62, 56, 32]), 0x1f438841),
((.up 64 [62, 48, 32]), 0x1f430841),
((.up 64 [62, 48, 128]), 0x4043e861),
((.up 64 [60, 56, 48]), 0x1e438861),
((.up 64 [60, 56, 32]), 0x1e438841),
((.up 64 [60, 56, 128]), 0x4043c871),
((.up 64 [60, 48, 32]), 0x1e430841),
((.up 64 [60, 48, 128]), 0x4043c861),
((.up 64 [56, 48, 32]), 0x1c430841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.up 64 [56, 48, 128]), 0x40438861),
((.up 68 [72, 76, 84]), 0x15226448889),
((.up 68 [72, 76, 100]), 0x19226448889),
((.up 68 [72, 84, 100]), 0x1922a448889),
((.low 70 [69, 66, 78, 86, 102, 6]), 0x660ac1382344500c),
((.up 71 [72, 79, 87]), 0x15e27c4888f),
((.up 71 [72, 87, 103]), 0x19e2bc4888f),
((.up 72 [71, 68, 8]), 0x12223c44811),
((.up 72 [71, 80, 8]), 0x14224447811),
((.up 72 [71, 104, 8]), 0x1a224447811),
((.up 72 [70, 68, 8]), 0x12223444811),
((.up 72 [70, 80, 8]), 0x14224446811),
((.up 72 [70, 104, 8]), 0x1a224446811),
((.up 72 [68, 80, 8]), 0x14224444811),
((.up 72 [68, 88, 8]), 0x16224444811),
((.up 72 [68, 104, 8]), 0x1a224444811),
((.up 72 [80, 88, 8]), 0x16228448811),
((.up 72 [80, 104, 8]), 0x1a228448811),
((.up 72 [88, 104, 8]), 0x1a22c448811),
((.low 72 [71, 70, 68, 80, 88, 104]), 0x340580a012223846088),
((.up 74 [76, 78, 106]), 0x1aa2744c895),
((.up 74 [76, 90, 106]), 0x1aa2d44c895),
((.up 74 [78, 90, 106]), 0x1aa2d44e895),
((.up 74 [90, 106, 10]), 0x1aa2d44a815),
((.low 74 [73, 76, 78, 66, 90, 10]), 0x5a09c13025449014),
((.cycle [74, 90, 106, 122]), 0x1ea3545a895),
((.up 75 [76, 79, 107]), 0x1ae27c4c897),
((.up 75 [76, 91, 107]), 0x35c4c897),
((.low 75 [76, 73, 79, 67, 107, 11]), 0x6b09e13025c49016),
((.cycle [75, 76, 91, 92]), 0x2e44c897),
((.cycle [75, 91, 107, 123]), 0x3dc6b897),
((.up 76 [75, 74, 92]), 0x1722644b895)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 76 [75, 74, 12]), 0x13225c4a819),
((.up 76 [75, 68, 12]), 0x13225c44819),
((.up 76 [74, 80, 12]), 0x1422644a819),
((.up 76 [74, 92, 12]), 0x1722644a819),
((.low 76 [74, 80, 68, 92, 108, 12]), 0x3605c0a013225044018),
((.low 76 [75, 80, 68, 92, 108, 12]), 0x3605c0a013225844018),
((.low 76 [75, 74, 80, 92, 108, 12]), 0x3605c0a01322584a018),
((.low 76 [75, 74, 80, 68, 108, 12]), 0x3605009912c25044018),
((.low 76 [75, 74, 80, 68, 92, 108]), 0x3605c0a01322584a088),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [78, 109, 13]), 0x1b62744d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a),
((.up 78 [77, 80, 74]), 0x1422744d895),
((.up 78 [77, 74, 70]), 0x13a26c4a88d),
((.up 78 [77, 74, 94]), 0x17a2744d895),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.up 79 [77, 75, 95]), 0x17e27c4d897),
((.up 79 [77, 75, 111]), 0x1be27c4d897),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b),
((.up 80 [79, 72, 96]), 0x1822844f891),
((.up 80 [79, 72, 112]), 0x2844f891),
((.up 80 [78, 72, 96]), 0x1822844e891),
((.up 80 [78, 72, 112]), 0x2844e891),
((.up 80 [76, 72, 96]), 0x1822844c891),
((.up 80 [76, 72, 112]), 0x2844c891),
((.up 80 [72, 96, 112]), 0x30450891),
((.low 82 [81, 86, 90, 66, 114, 18]), 0xe41682b052824),
((.low 82 [81, 84, 90, 66, 114, 18]), 0xe41682a052824),
((.up 83 [84, 87, 91]), 0x2bc548a7),
((.up 83 [87, 91, 19]), 0x2bc53827),
((.low 83 [84, 81, 87, 67, 115, 19]), 0xe615c2a053826)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.cycle [83, 84, 91, 92]), 0x2e4548a7),
((.up 84 [92, 116, 20]), 0x1d22e454829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 88, 68, 116, 20]), 0x3a0580a914c29044028),
((.up 85 [86, 87, 93]), 0x1762bc568ab),
((.up 85 [87, 93, 21]), 0x1762bc5582b),
((.up 86 [94, 70, 118]), 0x1da2f45688d),
((.low 86 [85, 88, 82, 94, 70, 22]), 0x2f0580ad1542904602c),
((.low 86 [85, 88, 82, 94, 70, 118]), 0x3b05e0b015a2a85208c),
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e),
((.low 87 [88, 85, 83, 95, 119, 23]), 0x3b85f0b015e2a85302e),
((.low 87 [88, 85, 83, 95, 71, 119]), 0x3b85f0b015e2a85308e),
((.cycle [87, 88, 95, 96]), 0x1822fc588af),
((.up 88 [87, 96, 72]), 0x1822c457891),
((.up 88 [87, 72, 120]), 0x1e22c457891),
((.up 88 [86, 96, 72]), 0x1822c456891),
((.up 88 [86, 72, 120]), 0x1e22c456891),
((.up 88 [84, 96, 72]), 0x1822c454891),
((.up 88 [84, 72, 120]), 0x1e22c454891),
((.up 88 [96, 72, 120]), 0x1e230458891),
((.up 90 [92, 74, 26]), 0x1722d44a835),
((.up 90 [92, 122, 26]), 0x1ea2e45a835),
((.up 90 [94, 74, 26]), 0x17a2d44a835),
((.up 90 [94, 122, 26]), 0x1ea2f45a835),
((.cycle [90, 92, 94, 96]), 0x1822f45c8b5),
((.up 91 [92, 75, 27]), 0x2e44b837),
((.up 91 [95, 75, 27]), 0x2fc4b837),
((.up 91 [95, 123, 27]), 0x3dc5f837),
((.up 91 [83, 123, 27]), 0x3dc53837),
((.up 91 [75, 123, 27]), 0x3dc4b837),
((.low 91 [89, 95, 83, 75, 123, 27]), 0x7b0be1642984b036)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.low 91 [92, 95, 83, 75, 123, 27]), 0x7b0be1702984b036),
((.low 91 [92, 89, 95, 83, 123, 27]), 0x7b0be1702c853036),
((.cycle [91, 92, 95, 96]), 0x3045f8b9),
((.up 92 [91, 90, 96]), 0x3045c8b5),
((.up 92 [91, 90, 84]), 0x2e45a8a9),
((.up 92 [91, 90, 124]), 0x3e45c8b5),
((.up 92 [91, 96, 84]), 0x3045c8a9),
((.up 92 [91, 96, 76]), 0x3045c899),
((.up 92 [91, 96, 124]), 0x3e4608b9),
((.up 92 [91, 96, 28]), 0x3045c839),
((.up 92 [91, 84, 124]), 0x3e45c8a9),
((.up 92 [91, 76, 124]), 0x3e45c899),
((.up 92 [91, 124, 28]), 0x3e45c839),
((.up 92 [90, 96, 84]), 0x1822e45a8a9),
((.up 92 [90, 96, 76]), 0x1822e45a899),
((.up 92 [90, 96, 124]), 0x1f23045c8b5),
((.up 92 [90, 84, 124]), 0x1f22e45a8a9),
((.up 92 [96, 84, 76]), 0x1822e454899),
((.up 92 [96, 84, 124]), 0x1f23045c8a9),
((.up 92 [96, 76, 124]), 0x1f23045c899),
((.up 92 [84, 76, 124]), 0x1f22e454899),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [94, 89, 77]), 0x17a2ec5989b),
((.up 93 [94, 85, 77]), 0x17a2ec5589b),
((.up 93 [94, 77, 125]), 0x1f62f45d89b),
((.up 93 [95, 77, 125]), 0x1f62fc5d89b),
((.up 93 [89, 85, 77]), 0x1762cc5589b),
((.up 93 [89, 77, 125]), 0x1f62ec5989b),
((.up 93 [85, 77, 125]), 0x1f62ec5589b),
((.up 94 [93, 96, 90]), 0x1822f45d8b5),
((.up 94 [93, 96, 86]), 0x1822f45d8ad),
((.up 94 [93, 96, 126]), 0x1fa3045e8bb)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.up 94 [96, 90, 86]), 0x1822f45a8ad),
((.up 94 [96, 90, 78]), 0x1822f45a89d),
((.up 94 [96, 90, 126]), 0x1fa3045e8b5),
((.up 94 [96, 86, 126]), 0x1fa3045e8ad),
((.up 94 [96, 78, 126]), 0x1fa3045e89d),
((.up 94 [96, 126, 30]), 0x1fa3045e83d),
((.low 94 [93, 90, 86, 78, 126, 30]), 0x3f05e8ba1682b04e03c),
((.up 95 [96, 93, 91]), 0x3045f8bb),
((.up 95 [96, 93, 87]), 0x1822fc5d8af),
((.up 95 [96, 93, 127]), 0x1fe3045f8bb),
((.up 95 [96, 91, 87]), 0x3045f8af),
((.up 95 [96, 91, 79]), 0x3045f89f),
((.up 95 [96, 91, 127]), 0x3fc608bf),
((.up 95 [96, 87, 79]), 0x1822fc5789f),
((.up 95 [96, 87, 127]), 0x1fe3045f8af),
((.up 95 [96, 79, 127]), 0x1fe3045f89f),
((.up 95 [93, 91, 127]), 0x3fc5f8bb),
((.up 95 [93, 87, 127]), 0x1fe2fc5d8af),
((.up 95 [91, 127, 31]), 0x3fc5f83f),
((.cycle [95, 96, 127, 128]), 0x2023fc608bf),
((.low 96 [94, 92, 88, 80, 128, 32]), 0x400608bc1702c050040),
((.low 96 [95, 92, 88, 80, 128, 32]), 0x400608be1702c050040),
((.low 96 [95, 94, 88, 80, 128, 32]), 0x400608be1782c050040),
((.low 96 [95, 94, 92, 80, 128, 32]), 0x400608be1782e050040),
((.low 96 [95, 94, 92, 88, 128, 32]), 0x400608be1782e058040),
((.low 96 [95, 94, 92, 88, 80, 32]), 0x3045f0bc1702c050040),
((.low 96 [95, 94, 92, 88, 80, 128]), 0x400608be1782e0580a0),
((.up 97 [98, 113, 65]), 0x38c62883),
((.up 97 [99, 113, 65]), 0x38c63883),
((.up 97 [101, 113, 65]), 0x38c65883),
((.up 97 [105, 113, 65]), 0x38c69883),
((.up 97 [113, 65, 33]), 0x38c41843)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.up 100 [108, 116, 36]), 0x1d236464849),
((.up 100 [116, 68, 36]), 0x1d232444849),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0d019231862088),
((.low 102 [101, 98, 110, 118, 70, 38]), 0x3b06e0cd1943104604c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0x370680cd1943104604c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x3b06e0d019a3286204c),
((.up 103 [111, 119, 39]), 0x1de37c6784f),
((.low 103 [101, 99, 111, 119, 71, 39]), 0x3b86f0cf1943184704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.low 103 [104, 101, 99, 111, 119, 71]), 0x3b86f0d019e3286308e),
((.up 104 [103, 112, 72]), 0x34467891),
((.up 104 [103, 120, 72]), 0x1e234467891),
((.up 104 [102, 112, 72]), 0x34466891),
((.up 104 [100, 112, 72]), 0x34464891),
((.up 104 [100, 120, 72]), 0x1e234464891),
((.up 104 [112, 120, 72]), 0x3c468891),
((.up 105 [106, 107, 109]), 0x1b635c6a8d3),
((.up 106 [108, 122, 74]), 0x1ea3646a895),
((.up 106 [110, 122, 74]), 0x1ea3746a895),
((.low 106 [105, 110, 98, 122, 74, 42]), 0x7a0dc1aa34862094),
((.low 106 [105, 108, 98, 122, 74, 42]), 0x7a0d81aa34862094),
((.low 106 [105, 108, 110, 98, 74, 42]), 0x6e0d81aa34862094),
((.low 106 [105, 108, 110, 98, 122, 42]), 0x7a0dc1b0354690c4),
((.cycle [106, 108, 110, 112]), 0x3746c8d5),
((.cycle [106, 108, 122, 124]), 0x1f23d46c8d5),
((.cycle [106, 110, 122, 126]), 0x1fa3d46e8d5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.low 107 [108, 105, 111, 99, 123, 75]), 0x3d86f0d81ae34863096),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 112]), 0x3646b8d5),
((.up 108 [107, 106, 100]), 0x1b235c6a8c9),
((.up 108 [107, 106, 124]), 0x1f23646b8d5),
((.up 108 [106, 112, 100]), 0x3646a8c9),
((.up 108 [106, 112, 124]), 0x3e46c8d5),
((.up 108 [106, 112, 76]), 0x3646a899),
((.up 108 [106, 112, 44]), 0x3646a859),
((.up 108 [106, 100, 124]), 0x1f23646a8c9),
((.up 108 [106, 100, 76]), 0x1b235464899),
((.up 108 [106, 124, 76]), 0x1f23646a899),
((.up 108 [106, 124, 44]), 0x1f23646a859),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.low 109 [110, 111, 105, 101, 125, 45]), 0x3e86f0dc1b63486505a),
((.up 110 [109, 112, 106]), 0x3746d8d5),
((.up 110 [109, 112, 126]), 0x3f46e8db),
((.up 110 [109, 106, 126]), 0x1fa3746d8d5),
((.up 110 [112, 106, 102]), 0x3746a8cd),
((.up 110 [112, 106, 126]), 0x3f46e8d5),
((.up 110 [112, 106, 78]), 0x3746a89d),
((.up 110 [112, 106, 46]), 0x3746a85d),
((.up 110 [106, 102, 126]), 0x1fa3746a8cd),
((.up 110 [106, 126, 78]), 0x1fa3746a89d),
((.up 111 [112, 109, 107]), 0x37c6d8d7),
((.up 111 [112, 109, 103]), 0x37c6d8cf),
((.up 111 [112, 109, 127]), 0x3fc6f8db),
((.up 111 [112, 107, 103]), 0x37c6b8cf)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.up 111 [112, 107, 127]), 0x3fc6f8d7),
((.up 111 [112, 107, 79]), 0x37c6b89f),
((.up 111 [112, 107, 47]), 0x37c6b85f),
((.up 111 [112, 103, 127]), 0x3fc6f8cf),
((.up 111 [112, 103, 79]), 0x37c6789f),
((.up 111 [112, 103, 47]), 0x37c6785f),
((.up 111 [112, 127, 79]), 0x3fc6f89f),
((.up 111 [112, 127, 47]), 0x3fc6f85f),
((.up 111 [109, 107, 127]), 0x1fe37c6d8d7),
((.up 111 [109, 103, 127]), 0x1fe37c6d8cf),
((.up 112 [111, 110, 80]), 0x37c6e8a1),
((.up 112 [111, 108, 128]), 0x4046f8d9),
((.up 112 [111, 108, 80]), 0x37c6c8a1),
((.up 112 [111, 108, 48]), 0x37c6c861),
((.up 112 [110, 128, 80]), 0x4046e8a1),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x800dc1b034050060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x800de1b034050060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x800de1b834050060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x800de1b836050060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x800de1b836068060),
((.low 112 [111, 110, 108, 104, 128, 80]), 0x800de1b8360680a0),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 116 [120, 124, 100]), 0x1f23c4748c9),
((.up 116 [120, 124, 84]), 0x1f23c4748a9),
((.up 116 [120, 124, 52]), 0x1f23c474869),
((.up 116 [120, 100, 84]), 0x1e23a4648a9),
((.up 116 [120, 100, 52]), 0x1e23a464869),
((.up 116 [120, 84, 52]), 0x1e23a454869),
((.up 116 [124, 84, 52]), 0x1f23a454869)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.low 116 [115, 114, 124, 100, 84, 52]), 0x3e0748e61c832054068),
((.low 116 [115, 114, 120, 100, 84, 52]), 0x3c0748e61c832054068),
((.low 116 [115, 114, 120, 124, 84, 52]), 0x3e0780e91cc39054068),
((.low 116 [115, 114, 120, 124, 100, 52]), 0x3e0780e91cc39064068),
((.up 118 [120, 126, 102]), 0x1fa3c4768cd),
((.up 118 [120, 126, 86]), 0x1fa3c4768ad),
((.up 118 [120, 126, 54]), 0x1fa3c47686d),
((.up 118 [120, 102, 54]), 0x1e23b46686d),
((.low 118 [117, 114, 126, 102, 86, 54]), 0x3f0768ea1c83305606c),
((.cycle [118, 120, 126, 128]), 0x2023f4788ed),
((.up 119 [120, 127, 103]), 0x1fe3c4778cf),
((.up 119 [120, 127, 87]), 0x1fe3c4778af),
((.up 119 [120, 127, 55]), 0x1fe3c47786f),
((.up 119 [120, 103, 87]), 0x1e23bc678af),
((.up 119 [120, 87, 55]), 0x1e23bc5786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0x3f8778ea1cc3385706e),
((.cycle [119, 120, 127, 128]), 0x2023fc788ef),
((.up 120 [119, 118, 116]), 0x1e23bc768e9),
((.up 120 [119, 116, 128]), 0x2023c4778e9),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x400788ec1d034058070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x400788ee1d034058070),
((.low 120 [119, 118, 128, 104, 88, 56]), 0x400788ee1d834058070),
((.low 120 [119, 118, 116, 104, 88, 56]), 0x3c4770ec1d034058070),
((.low 120 [119, 118, 116, 128, 104, 88]), 0x400788ee1d83a0680b0),
((.up 122 [124, 126, 106]), 0x1fa3e47a8d5),
((.up 122 [124, 106, 90]), 0x1f23d46a8b5),
((.up 122 [124, 106, 58]), 0x1f23d46a875),
((.up 122 [126, 106, 90]), 0x1fa3d46a8b5),
((.up 122 [126, 106, 58]), 0x1fa3d46a875),
((.up 122 [106, 90, 58]), 0x1ea3545a875),
((.low 122 [121, 124, 126, 114, 90, 58]), 0x3f07c0f51e43905a074),
((.up 123 [124, 127, 107]), 0x1fe3e47b8d7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.up 123 [124, 127, 91]), 0x3fc7c8f7),
((.up 123 [124, 107, 91]), 0x3e47b8d7),
((.up 123 [124, 107, 59]), 0x1f23dc6b877),
((.up 124 [123, 122, 92]), 0x1f23dc7a8b9),
((.up 124 [123, 122, 60]), 0x1f23dc7a879),
((.up 124 [122, 128, 116]), 0x2023e47a8e9),
((.up 124 [122, 128, 60]), 0x2023e47a879),
((.up 124 [122, 116, 92]), 0x1f23d4748b9),
((.up 124 [122, 92, 60]), 0x1f23d45c879),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x4007c8f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x4007c8f61d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x4007c8f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x4007c8f61e83a05c078),
((.low 124 [123, 122, 128, 116, 108, 60]), 0x4007c8f61e83a06c078),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [127, 93, 61]), 0x1fe3ec5d87b),
((.low 125 [127, 121, 117, 109, 93, 61]), 0x3f87d8f21d43685d07a),
((.up 126 [125, 122, 118]), 0x1fa3ec7a8ed),
((.up 126 [122, 118, 94]), 0x1fa3d4768bd),
((.up 126 [122, 94, 62]), 0x1fa3d45e87d),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x4007e8f41d83705e07c),
((.low 126 [125, 128, 122, 110, 94, 62]), 0x4007e8fa1e83705e07c),
((.up 127 [125, 123, 95]), 0x1fe3ec7b8bf),
((.up 127 [123, 111, 95]), 0x1fe3dc6f8bf),
((.up 127 [119, 111, 95]), 0x1fe3bc6f8bf),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 119, 111, 95, 63]), 0x4007f8fa1dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.up 128 [127, 126, 120]), 0x2023fc7e8f1),
((.up 128 [127, 126, 96]), 0x2023fc7e8c1),
((.up 128 [127, 124, 112]), 0x4047f8f9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.up 128 [127, 124, 96]), 0x2023fc7c8c1),
((.up 128 [127, 120, 112]), 0x4047f8f1),
((.up 128 [127, 120, 96]), 0x2023fc788c1),
((.up 128 [127, 112, 96]), 0x4047f8c1),
((.up 128 [126, 120, 112]), 0x4047e8f1),
((.up 128 [126, 120, 96]), 0x2023f4788c1),
((.up 128 [126, 120, 64]), 0x4047e8f1),
((.up 128 [126, 112, 96]), 0x4047e8c1),
((.up 128 [124, 120, 112]), 0x4047c8f1),
((.up 128 [124, 120, 96]), 0x2023e4788c1),
((.up 128 [124, 120, 64]), 0x4047c8f1),
((.up 128 [124, 112, 96]), 0x4047c8c1),
((.up 128 [124, 112, 64]), 0x808f9),
((.up 128 [124, 96, 64]), 0x4047c8c1),
((.up 128 [120, 112, 96]), 0x404788c1),
((.up 128 [120, 112, 64]), 0x808f1),
((.up 128 [120, 96, 64]), 0x404788c1),
((.nth 11 17 35), 0x648a513212412819),
((.nth 11 19 26), 0xa91320dc14819),
((.nth 11 21 35), 0x648ad13212416819),
((.nth 11 25 35), 0x648b51321241a819),
((.nth 11 26 47), 0x1321841b819),
((.nth 11 26 59), 0xf91321e41b819),
((.nth 11 31 51), 0x748c11321a420819),
((.nth 11 35 61), 0x7e8c91321f424819),
((.nth 19 31 46), 0x6f8c115217c20829),
((.nth 26 31 59), 0xf91821e420837),
((.nth 31 35 42), 0x6b8c918215c24841),
((.nth 31 47 59), 0xf91821e430841),
((.nth 35 42 55), 0x788d71921c42b849),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 11 0 32 1), 0x4c018),
((.pair 16 0 32 1), 0x23),
((.pair 19 0 32 1), 0x54028),
((.pair 19 0 35 0), 0x1902a024028),
((.pair 19 0 59 0), 0x1f02a03c028),
((.pair 21 0 32 1), 0x5602c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 31 0 32 1), 0x60040),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 41 0), 0xd4),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 55 0), 0x78070),
((.pair 32 1 59 0), 0x7c078),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0x7f07e),
((.pair 35 0 59 0), 0x1f03203c048),
((.hole 5), 0x8304600c),
((.firstc false 2 5), 0x15f20d),
((.stayc false 3 1), 0x1692bf),
((.stayc false 4 1), 0x1732d3),
((.hole 10), 0x8584b016),
((.stayc false 5 1), 0x17d2e7),
((.incc false 5 2 10), 0xbf173a17),
((.stayc false 6 1), 0x1872fb),
((.stayc false 6 2), 0x1882fd),
((.hole 15), 0x88050020),
((.incc false 7 2 15), 0xc9187a21)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.incc false 7 3 15), 0xc9988a21),
((.hole 17), 0x89052024),
((.stayc false 8 2), 0x19c325),
((.stayc false 8 3), 0x19d327),
((.incc false 8 3 17), 0xce992a25),
((.stayc false 9 2), 0x1a6339),
((.stayc false 9 3), 0x1a733b),
((.hole 20), 0x8a85502a),
((.stayc false 10 2), 0x1b034d),
((.stayc false 10 3), 0x1b134f),
((.incc false 10 3 20), 0xd89a6a2b),
((.hole 23), 0x8c058030),
((.incc false 11 3 23), 0xdd9b0a31),
((.incc false 11 4 23), 0xde1b1a31),
((.hole 24), 0x8c859032),
((.stayc false 12 3), 0x1c5377),
((.stayc false 12 4), 0x1c6379),
((.incc false 12 4 24), 0xe31bba33),
((.hole 27), 0x8e05c038),
((.incc false 13 4 27), 0xe81c5a39),
((.incc false 13 5 27), 0xe89c6a39),
((.stayc false 14 4), 0x1da3a1),
((.stayc false 14 5), 0x1db3a3),
((.hole 30), 0x8f85f03e),
((.incc false 15 5 30), 0xf29daa3f),
((.incc false 15 6 30), 0xf31dba3f),
((.hole 33), 0x91062044),
((.stayc false 16 5), 0x1ef3cb),
((.stayc false 16 6), 0x1f03cd),
((.incc false 16 6 33), 0xf81e5a45),
((.hole 34), 0x91863046),
((.incc false 17 6 34), 0xfd1efa47)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.incc false 17 7 34), 0xfd9f0a47),
((.hole 36), 0x9286504a),
((.stayc false 18 6), 0x2043f5),
((.stayc false 18 7), 0x2053f7),
((.incc false 18 7 36), 0x1029faa4b),
((.hole 39), 0x94068050),
((.incc false 19 7 39), 0x107a04a51),
((.incc false 19 8 39), 0x108205a51),
((.hole 40), 0x94869052),
((.stayc false 20 8), 0x21a421),
((.incc false 20 8 40), 0x10d20fa53),
((.hole 43), 0x9606c058),
((.incc false 21 9 43), 0x112a1aa59),
((.stayc false 22 9), 0x22f44b),
((.stayc false 23 9), 0x23945f),
((.stayc false 24 9), 0x243473),
((.stayc false 25 9), 0x24d487),
((.hole 53), 0x9b07606c),
((.incc false 26 10 53), 0x12c24da6d),
((.stayc false 27 10), 0x2624b1),
((.stayc false 28 10), 0x26c4c5),
((.stayc false 29 10), 0x2764d9),
((.stayc false 30 10), 0x2804ed),
((.stayc false 31 10), 0x28a501),
((.capc false), 0x515),
((.hole 1), 0x102004),
((.firstc true 0 1), 0x295205),
((.hole 2), 0x103006),
((.incc true 1 2 2), 0x150295a07),
((.hole 4), 0x8284500a),
((.incc true 2 3 4), 0x155aa0a0b),
((.stayc true 3 3), 0x2b5557)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.hole 8), 0x84849012),
((.incc true 4 4 8), 0x1602b5a13),
((.stayc true 5 4), 0x2ca581),
((.stayc true 6 4), 0x2d4595),
((.hole 14), 0x8784f01e),
((.incc true 7 5 14), 0x16fad4a1f),
((.hole 16), 0x111022),
((.incc true 8 6 16), 0x1752dfa23),
((.stayc true 9 6), 0x2f45d5),
((.stayc true 10 6), 0x2fe5e9),
((.stayc true 11 6), 0x3085fd),
((.stayc true 12 6), 0x312611),
((.stayc true 13 6), 0x31c625),
((.stayc true 14 6), 0x326639),
((.stayc true 15 6), 0x33064d),
((.stayc true 16 6), 0x33a661),
((.stayc true 17 6), 0x344675),
((.stayc true 18 6), 0x34e689),
((.stayc true 19 6), 0x35869d),
((.stayc true 20 6), 0x3626b1),
((.stayc true 21 6), 0x36c6c5),
((.hole 44), 0x9686d05a),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 7), 0x3816ef),
((.hole 49), 0x99072064),
((.incc true 24 8 49), 0x1c6381a65),
((.hole 50), 0x99873066),
((.incc true 25 9 50), 0x1cbb8ca67),
((.hole 52), 0x9a87506a),
((.stayc true 26 9), 0x3a172f),
((.incc true 26 10 52), 0x1d1397a6b),
((.stayc true 27 9), 0x3ab743)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.stayc true 27 10), 0x3ac745),
((.hole 56), 0x9c879072),
((.stayc true 28 10), 0x3b6759),
((.incc true 28 10 56), 0x1db3aba73),
((.stayc true 29 10), 0x3c076d),
((.stayc true 30 10), 0x3ca781),
((.stayc true 31 10), 0x3d4795),
((.capc true), 0x7a9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows : List C6Projection.Row := ((((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ (rows9 ++ (rows10 ++ rows11)))) ++ (((rows12 ++ (rows13 ++ rows14)) ++ (rows15 ++ (rows16 ++ rows17))) ++ ((rows18 ++ (rows19 ++ rows20)) ++ (rows21 ++ (rows22 ++ rows23)))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut (((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ (rows9 ++ (rows10 ++ rows11)))) (((rows12 ++ (rows13 ++ rows14)) ++ (rows15 ++ (rows16 ++ rows17))) ++ ((rows18 ++ (rows19 ++ rows20)) ++ (rows21 ++ (rows22 ++ rows23)))) (C6Projection.checkJoin cut ((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ((rows6 ++ (rows7 ++ rows8)) ++ (rows9 ++ (rows10 ++ rows11))) (C6Projection.checkJoin cut (rows0 ++ (rows1 ++ rows2)) (rows3 ++ (rows4 ++ rows5)) (C6Projection.checkJoin cut rows0 (rows1 ++ rows2) rows0OK (C6Projection.checkJoin cut rows1 rows2 rows1OK rows2OK)) (C6Projection.checkJoin cut rows3 (rows4 ++ rows5) rows3OK (C6Projection.checkJoin cut rows4 rows5 rows4OK rows5OK))) (C6Projection.checkJoin cut (rows6 ++ (rows7 ++ rows8)) (rows9 ++ (rows10 ++ rows11)) (C6Projection.checkJoin cut rows6 (rows7 ++ rows8) rows6OK (C6Projection.checkJoin cut rows7 rows8 rows7OK rows8OK)) (C6Projection.checkJoin cut rows9 (rows10 ++ rows11) rows9OK (C6Projection.checkJoin cut rows10 rows11 rows10OK rows11OK)))) (C6Projection.checkJoin cut ((rows12 ++ (rows13 ++ rows14)) ++ (rows15 ++ (rows16 ++ rows17))) ((rows18 ++ (rows19 ++ rows20)) ++ (rows21 ++ (rows22 ++ rows23))) (C6Projection.checkJoin cut (rows12 ++ (rows13 ++ rows14)) (rows15 ++ (rows16 ++ rows17)) (C6Projection.checkJoin cut rows12 (rows13 ++ rows14) rows12OK (C6Projection.checkJoin cut rows13 rows14 rows13OK rows14OK)) (C6Projection.checkJoin cut rows15 (rows16 ++ rows17) rows15OK (C6Projection.checkJoin cut rows16 rows17 rows16OK rows17OK))) (C6Projection.checkJoin cut (rows18 ++ (rows19 ++ rows20)) (rows21 ++ (rows22 ++ rows23)) (C6Projection.checkJoin cut rows18 (rows19 ++ rows20) rows18OK (C6Projection.checkJoin cut rows19 rows20 rows19OK rows20OK)) (C6Projection.checkJoin cut rows21 (rows22 ++ rows23) rows21OK (C6Projection.checkJoin cut rows22 rows23 rows22OK rows23OK)))))
private def store : Replay.Store := C6Projection.mkStore 10 (rows.map Prod.snd)
private def prog : ReplayFast.Prog := (.seq ((.seq (ReplayFast.packedGroup 6 0xf9e26e838b098612fc19b82f506ee088412b83ee83cb0b8427181b909a613741c5833705ee0bd41f283e706f20ddc218804309ca17bc22483870782126427383df001e07942704449887e076c27343e785c20f9427184dd075e13941c5833705ee0f9c1c383c103b6139a1f3c4e5087e076c27343e589c606e426e838b048210c41f284e5087e076c273424189ba0cdc17a837506f20ec412043e589c6137424c844884430f9c11083e48893138c218838b09ca138c0f784e107ea0b5422a424189a6130c021824104610e0e0f784e085c306e426984dd07160cdc17a838306ee0dd41d883af074e06ac27282e1089a114422481eb04bb130c25f833705ee135414f826f0b9e0cac11383c304ba0e1a1c1c14d0372134c26e838b0bc6010c2f785ed047a0ebc27484e4847b134c26e838b06ca002419b82f506f206ac21e83a909c205bc0e081c90b920e2c1d484e102de04ac19b82f706720cfc26d810b020217c41c2823d070517c61c583c10bca139a2f6c4d3008617bc26e838b066e0bd42f68379086213a427245ef898609a413682308bdb134c02184c3076212b411845e583ba078427084d504de0ea2170c4dd06ca002419b82f506ee0dd41d7843c837313741c5833705ea08cc1d784e505c206e40f584d4837309bc27441b3866e0bdc0d981b50372179427345eb84de130c25f8313090e0caa2f4c26f093a003c1f045e7866e0bdc21f85e587820e12170c4dd05ea0e2c19b8233075e1394271843305c2179424c84d509c6115c21f81db09cd179627182e108660ebc272838b092e174c229843f07ea139c0eb84e08bc7137406580c3017a134c26a84e3071e125c22185d2840f09c41318207044504e61728481065504de09c8137023517861fa8491084d177e13283cd07c5175e03485d684ab0954118436f88b20dbc22a419f8336067c085458d898e16322bdc4bd097e15ea2c0c4c1098616022eec00f093a10a2241c00f090610a223dc47b081610aa2b3c395075a0f7a181c2fb0606089a274c1e703aa138427384cd801e159a13bc00d04360bd417b834680e3133c269807104ed132e27484cb02f61332274c17d02fe13a22edc26304ce089a2ecc0a502e6021200cc0250031175e0a3804b00a50bfe17f8309044d1216151848506551756080810a849f01ac12745d385be10cc22b45d184d60b9c19545cf86560a9419445cd82f2022a1d2c0610749172e04c80908acb0c3c18b822687130e041c4838286670ca419582ff06650ea6007856486270c4c199c31f044d0bb61d483bd07c5001e13082ed000e089a193c329064e0cca247c3050b8d1176247845c8b9307e40fa83de89170a8c24583288b8f09bc24783288b8b0c6419545c185420fd414345bd84560b74124442d86020ca2210c42d0842109a209c429082610b22b8c2fd065915be03680908adb0c44196456b8052008401c423386ee08cc1bc424f805200e211dc24f047609222b4c077010d159e24183c107c11596244845d875e0f7a1f8c49107ea10a20d3c1a708790fbe1dc83c3044d0db61b683ab08ba0e921f6c26d07bd022e03b806d01150dae1b585c687430e842de400b801615921f5c3f507ee021a11cc04d04710e8e1018348874317042e2836b8b92172c2e785cc8017159c2b4856b0ada15c42b7400980160fc4004436980160fbc004436780160fb4004436580160fac00440078746001a1b1c3a1000d003e1b5800e86c30da4007433f86ce003a19ec365001d0cee1b1800e86730d84007400380160cfc001433780160cf400142f980160cec00142f780160ce400142f580160cdc00142f385f2001a178c2f7000d0bbe17a800685db0bcc00342eb85e2001a154c2ef000d0a9e1768006854b0bac00342a38552003a150c2a7001d0a7e152800e853b0a8c00742758542003a139c29f001d09c614e800e84df09d4007426d84e6003a135c271001d09a6137800e84cf09b4007426584d6003a131c269001d0986133800684bf0994003425d84c6001a12dc261000d096612f800684af0974003425584b6001a129c259000d089e12b8006800b001c12a8004844b001c12980048447089c007400d801e08940064221801e088c006421f801e0884006421d801e087c006421b801e08740064219801e086c0064217801e08640064215801e085c0064213801e08540064211801e084c006420f801e0844006420d801e083c006420b841a003a103c20b001d0816103800e8407081400741a18406003a0b2c1a10011057e0b2800882bb057c004412f80120574005412d825e0032095c12d001904a6095800c824f04a40064125824e0032054c1250019029e054800c814b029c00640a3814a0032050c0a30019027e050800c813b027c006409b813a0032035c09b001901a6035800c80cf01a4006406580ce0032031c065000901860028063000d017e0028061000d0176002805f000d0106002805d000d00fe0068041001d00f6006803f001d00ee006803d001d00e601d800c806f003401c800e806b003401b800e8067003401a800e805f0034019800e80570034017800e805300ac006402780520032012c0270019008e0068025001d0086011800c803f0034010800e803b007c006401b803a003200bc01b0019000600b8000802b0054000401380260002008c0110001) ((.seq (ReplayFast.packedGroup 6 0xfcc05284e509c606d40a581af038a071c01ac05300aa00d40328043010e02140bf807b002a02c402241af835e07020cfc4d705ea0bdc19f84dd07220d241018219048208f419b835909c60fcc1ad83af074e0ec4272836d06ea08c40f784d5092e0f8426184bf05be067c2738313079a0c0c19a436d875e13941d883a709ae0e4412083f305ea0bdc19f8349043208f4227844b07c20e0c26a836b86520d76152832a86b70bd417b84d7067e13741c883490432090419b837908960f7a1acc4dd05ea0bdc26b833f07220d2410c81e70b920ebc272434789ba0bdc17a801f0036135c19f839106910bfe26b82f705ea0fe41b08346825f0e64120406189ba0bdc17a8061003e006c26b838d067e0d22030c4dd07160182081c4c3097e0bfa03fc4d5098612fc198832904ce0c4a02ec5770b1a15ec2c08573008a15d402e85790b5615f42d6857f0b52160c2d385850b4a161c2d1858b0b42163c2cf85910b3a164c2cd85950b32165a031c369001216ec1d085bf0b720dac09785c28027018c009804480b310241a940498092040c03f805300b200621abc30706590d2e02181ab06e508461ae821106ad0cee20a833b06b90c9e17c82f709b60cec1a54045898e000c25e84c1008906ae21d81ab09a509162718171014a13820bfc4d309c613741b28009066e0bd41bb837506fe06ac21e40a587f60ff42654061814a05fc27184dd03d213941d782f909ba02940bf84e303d213940ef84e700c207ec26a81f509c20a8c0fe833705ea0ddc1228247029a094c12b82c50659091619b82f509ba0ddc26a824504a6095c1934245866e0bd426e837709aa130c25f814d048a0cca030c06107a20db21a8c4dd066e0bd41bc8439034d090617b82f50482135a1a5c20b06b10d1626485cf05fa028c267833d80da021218dc40f03121362152c4c3097e0a940c94311853e09d426484cf00da1762170c35b09b50ad626e833705ea0b7c173844f06ea0a6e12c823084830d1410e834a847b135c17b82f5001a086c1a441b985f20bd426c833d06a106ce14284c883270984113418f865e0ca414d803d053e09d426884c90b9a133a096c2f705ea00fc094812d0696135a096c12d025213841f984d682ff13741c780a50bc60cdc17a817f08620ebc1bc417f89ca07cc0ec81ed03d207c427384e109aa0a8c0bf83190ba105fe26a84e70782139c21f833705ee0e141c385d7011a139c15b82d108e6115420b83f707ea13440bec4c9016b01ac2b440a589ba0cdc17b838b037213240be80a504d209b413784d5029a0ebc1ea83dd09ca02d40bf817909c6076c273843f070e0ad422a40b589ba0e2c052826904da05341d784e504de135405a81eb09c502d626e838b014a09a4136814d075e13941ee826f09aa02d421981db03d6139c21f82cb08ad02d6052826909ba0e2c136814d075e13940dc84c904de1354051803b02fa178c26980dd03b6139c2f381490096014c07b808d01e602d4043414d89ba0cdc17a823304620dda052c17d09ba0e2c2f180a509c605340d9818f075e13a4272418f89c613741c5833705ea08cc11e4047875e0eb4272818309b101160228047002102960c984e109ba0e2c05284d5031e0ebc0f784e4831f135427084dd066e0bd41bc843103de1392052c19309c213741c5833705ea125c05283b106f2088421883c109ca075c27340a5892e064c26e838b066e0bd40528379044210c41e084e5033e139a052c49702fa06e4264819309c205cc26e838b06ca0d9c1d783a709ca02940cf84e7087e179c0c784b508aa12dc201419f83ae13820cac4c3097e0c4418d8226831f0f042f5800d07c1029626e83af09ca064c27083ad09b2060c1d3849702fa06e42648173014a04ac1c584c3097e0cdc17a82df05ce08c41ba8447048205240eb84e707820c4c1f0847306720cfc26d8101031e067a0c9c17d0372132426e838b0bc6130c25f833705ea0ea400784cd09ce0b84271849107c20f7c1df83c507720f0c1d883ad09b6089c092819509aa0a8c12e85cf05be0b9c1f281e5011a0484089823106ea113c22382410292012c0808053021600bc25d8193023508c6261804304610f9626a82a309b2136c27384e5001e0da41b2836702fe05cc2ee84270326107c0c483110ae210420cac4dd0716133427383a903b613920c9c193032a1344139842885c313741c583a909d2139212ec4d5013e01ac26784d105fa15b20f2c4d50b9e1324042808700ee1344188832d05fa0acc267806d09a505f60dc84c909ba0e2c1b2836705ee0bd426b833f06960d2410c81e509c605f420283a909d213920d3c4e509c613741b28009066e0bd41bc8233034d08be26a849d0655010e117804309a5090619b82f7056a0e020f2c4d7067e0bd417b84dd07160d2c1f9849909c20e2c17a82f709ae0cfc1a4821907c20f7c1e083af09ce075c27241b989ba0e2c17b82f50372135c19f8205069106e626e838b03ca06cc27184450372135414f82e504de125c2e7832907ce0ec41d3825c8373079426e838b0366138c22281b9066e0bdc17084e70376076c1c084e508620902170c1e509ba0e2c0d984e3088a0cdc17b83c107ca0e1a0f2c2e109c6079426e838b098612fc26a829f05ca09bc24b85cf06520f9c1d883af074e089c2f584e50786139c2f481d709c1) (ReplayFast.packedGroup 6 0x1c082816f084e0114204840b09a21364267809b024e008401c802903c2136c1e384e680cb122400784df041e08541ec81b9024e0194080813b02aa139c085816f0906109c20b840b09a2133c04d856a80cb0be417b82e0800f122426e802b00e60e541a3806109be012c052814909c6032c0338053027e016c1c8800f000206d400383e302de109c02284090816134426c84cf0136049c01080390052136c1e381e109cd016627181eb09c9011600784df07c610a420d84db0202055c09d402b89c613741d784e5005609bc0f584d48057029427180cb09ba0ebc272806109be06d40a4802b038a06bc0b784e102f21324150800f07620e9c1d6837b00020da41b2804500b2135424e8427063610440328075846205fa032c2db0859016627184dd075e07ac272404589c607ac01bc2a1098612fc02c402b89ba0ec41d383af06f6018426f84e3019602940a483470096130c25f802b02de05e427084c9054200b401b804500b3135424e85e905c6173c0c9832a808b13940f584e2806f00b415084dd07620e9c1bd805500a6010c033817f09aa0b6c24e85e9045e0a94194402d807609b4029402b814a13741d684d9024e0ebc272837b00c2137c27181b5019605241a381af038e072401681090216041c02c802b04da0d1c03084df014a052427180cb09ba0ebc27281b5035e07241d684d9024e0dec0168109038e042c083810100b200ac26d83b1074e00dc0f584c3097e135414f849d0bd20b8c2e7804480b30ebc27281e709c100de26d83af09ca138c0d781c707620e9c1bd803700b2079c270405989aa130c25f82a3093a17a401a80458792089a01bc1eb09c500d6264825d03c900b6000806109be02940a482f705ea0cfc1a68205040600d4264400180c2137c27181b5019602940a48347009613741b2836702f600042708407067e0e4400983af03ce1392009c4e309ba0cdc17a81a706ee08cc1a88043038217bc0e2845d00ae019c26a400189c602940bd80cb00c2137c0a483470096137417c82f7001e004c26483f900f60e541bd80010076083c10a83d900a606e408880748003137403d837b072a004c26482a107f2138c052817b00c2137c0da80cb02920d1c025833705ea00b400384e5035e07140e4805300aa00dc03380650086042408584d506e60004083849d05b601141588328800f003c27184df0292137417c833705ea122421b83e306e6010c1168055012e044409f81c5038206bc00380af00b21362057c4df098e000c25e84c1024e042408580ff02be041c080801109b606c41e581ad02ca04f2003c489098612fc15582af016602bc2358469000e1024205840d045e136426780a100420242016c4dd00f60dec1ca801309920a841fc800f09c602940bd806109be06d40658149068e012c058848907c604140e2802d00a6019c16684d4820b052405884d309c613742638369000612f4260800909860cdc17a81c1035e06ac0d181a906e6010c118805504aa08940028257022206e423581270212042c07f8107020a040400884db02c20f1c0ae84e703961182058c4d309c613741b28009066e0bd427281af034a071421e805500860dca03dc01309920fe427180a502f6018426f81b5019605241a384dd00e60ebc1d684e509b206bc09381c5038e0724084810b020e040426d802b04da02c403d84e28163136c00782f905ee0f84212821080f713941e381d509cd00ae27180cb00c2137c0528149068e012c26e833705ea014c02a80010076019c032804309aa01141ba817f093a0ab4015818e80e7137419b82f500f6069a009c06109be138c0da80cb014a0d1c02584dd066e0bd400984e5075e01cc03dc3a906ee08cc129826d046101ce24484dd075e003c271817b09be05241b2836705f20cdc17b82f506820e542008283054200b40e081ab06e6010c02a8111027e01cc1f1820f042a06e403ac12702160404170407389be052403984d503c2139c1e783c70276040426d407389be052402084b303c204ec2738101009f0f1c26d40418b8e123c018c257046100b6244800f029207140e48053007600dc03383e30216135411785c704c2040408183bb09b5004e27180a502f6018426f81b5019605241a3804b09ba0d941b38009066e0bd40d781c50392004c2008283054212940298055007600dc03380650086042408584d50002041c24e804506520694015837b06e60ac4233843c8057137419b82f506ea0ac40bf401389c6032c052817b00c2137c0da8149035e13741c8834307f200d400984b1034d004e03084df014a052426e8391006a09b40e381c509c6032c1a3804b074e0ec400980430456091c02b84d300ce1354151849d0bd20d740c7401389ba0ec41d3806109be02940a48391006a138c065817f002600f4035809f0146134426784d50602127416e81950661004e05284a909ba0ec41d383ad04da071c0e2800f00c2137c0a483470096021c042807700f61344139801300ae019c26a849d05ba065419540138946136409381c9038605242638003097a130425f804f0026005401c8011008a00ac01880750082088c01682090202129c08680fd00e500d60e381c509c6032c1a3806109be012c01a84dc814b0d1c03084df0096137417b82f509ae0cfc1c882410692086410282030992031c0cf84e10752))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0xe4c052821f004a1324008801502e60f8424884e0804b000c26a84dd00260ebc27282a103de138200ac03d0006135403380a509ba004c1d684d9024e0ebc27283a700c2137c0a483470096018c1b28367099200440b9816b02da13842da85b1053a09cc2db84cf09a216cc01080df01d201dc2d780f301ea03dc07c8039049e015c0448027004a136c021801500da0f2402e85888023000c26a80a509ba004c1d784e50002018426f8149068e012c00880e909a209cc0f784e0802300f426a806709ba0ebc2728393066e0bd400884d308660dd4021805701ee006607380f28023132401e84d500ce13741d784e501ba03cc07c808500da133c14e8382800700ac05284dd00260eb426c812700020e4c1a3826f092e0f84001801100aa013a008c04504de137400083930056125c1f08013075e139400884db078e076c273401180c2137c0258347014a0004009802b04de13741c9849707c20114001801100ce0ec41d383ad075e052419b82f50202055c00c84d308660dd40218057027e04ec0da81bf0ba5006626f84e50292012c00c81db09cd006627280dd0992028c033826f09b20da41b284c3097e0f341898227066a0bf42678021030e01b42088091012e026402983450bb212bc21084e08023019c24b84dd075a136409383af09ca0e4c0a482e7056a014c08f81ef03b613842738429079e0f1c005c419082e136c26881010052046a001c26f008a019c27e84dd00020e4c015849707c2029400983ad09b2049c2a583af09ca0ec41d3806109be05242ab836906ca130c25f829f05ca019411380590032017c19a83ff05f60bf415482a709a6133c03880a10042061c0ed85170412104427384eb0ac60f1c276800b09b613bc2b084f10abe15742ad8559000603bc29740038a4a13d427c84ff0a0a142c28885190a3e149c29582f700c2137c080853d0aa6153c2a385410a7205241a3804b098e000c25e84c105f20cdc17a85330a6214b429b853b0a5214fc29a85210a4615142a480ff0a3614742a685430a26145405585550232045c286850f0aa2141c28481310a02140c099813509f6020c008808f09ee0a14024824309e501961e681db09cd006600082e50a4a0a7c137804500ce13f426e83930056125c1f080a500260eb426c81270a960ebc27283b1074e018426f81490aae0da41b284c3097e089c02f8059066a0bec17e82a9054e134c26780a10042061c28b8209082213ac2b184ed001613bc2b084f10abe13d42ae84f90ab613fc2ac85050a16076c27383c709b60064077852e8033154c2a7854705ee018426f81010a7a150429c85110a32147c293852b068e012c2638003097a0d9c26082f9066e0bd429885330a6e14ec296853f0a6a14a42a2854901fe03f429085230a9a150c28d851d0aaa046408b851501561544287813102c604cc09a815d0022023c0c88081037a00640b4816680b3130c25f830f044d011613784dd00020e4c015849707c2004c1d883a7014a0d1c0228059053e0b941b54059892e09bc1d684d9024e0ec41d3804f05a20daa01ac0e3099200d412e82fd0132133c01081870add013e26483af09ca00f4151827109c213440238077010e06740eb819b09ce06340274045814a011402ac29f054613240b984e0808b09bc26e8001072600ac24b83e100260ec41d382d106d500ae26e8013075e13941d883a700020034007802b008a13840eb84e705a217aa022c1ef09c100ae27084e503de1352009c4dd00020e4c03084df014a05241a3833705ea0ddc1bc8233008610c42f784e5002612641ef8221043a003419f800f0672136c0808157007e1384015810b02e605d402281ef09a9011626482e5050e0aec1b7402b8086137c02581110282015402b813b048e08a403381bb09aa0ca419584e7077a0a92009c44d07be003c0f384e08003018426f804b068e029427180cb036a00ac000814909c205bc02284dd067e0e44009404589c204ac271816f02921374022839500260d4419c81c109b607242ea404589c204ac271816f0292137419b82f5008a07040fb81dd03561354273837304de001c02184db00aa0404088810a808b1384095816f029207140e4802d00a6042c033810109aa136c00381dd09cd001e19c8487078e0f8a000c02b0002018426f84e3036a032c0528149068e012c26e833705ea01cc1c88395000e13240bc804509a201ac03b8087011a071c02a834b038101162718179001e137c0a4804500b2136c092810102160444016849f07c5016617c82f70836082c1af404584e6138c00783d700b20f1c20d84e703ba10a2003c4dd005601cc1ca8391001e000403084df09c606d406580a502920d1c02582a1000e1354137849d07c6011426880590796106c2ee832702de04ac080810b028204ea02cc4df0292136c092810102ae04ec09f81430282014c085802f02de046c20e8428808b003c00384d5093a00ac13783e30542137403983910002018426f84e3036a02940a4834700960114092810102ae00a409d81430282042c0b7842906aa066408d404589b6003c00384d5093a00ac13783e3078e139c1e483bb09c60754272800709aa09bc08182cd0915001e15084dd005601cc1ca8391001e000403084df09c606d406580a502920d1c025806700a6016c088813f038a0164244806507c6) (ReplayFast.packedGroup 6 0x1784264801d068901ae13984d906d20d94145828d099e1044010842f01260fd404c84c9003a0cf2027c4d909ca003c1b48365099e061c0108091082201b42f084c88017000426284dd098612fc19b82f509c2002c0fa81ff03da078c10084e309aa1394273839d005609ac1738431009e134c039837909920ed41d583b7011e001405d84d900d60cbc13a8271047a0c2c26784d1003a061403680210b96022a034c2f905ea01a2035c47d066501a603484d880bf130c25f833705ee137c02f843f044e0f441c24069869e085c1a94061803e080c085405f866e0bdc26f823507110016262839d00be001426481a107fe09241b88452809f1204053804b807a012a013c4d7067e000e17b82f50005009601284c48023037407180e1065209d4267400b8002131413684dd072a009c01584d3001602ec05c80c1099213540d0829f092e092c15b85d08017000426284dd072a009c03184e509c2002c13681d7093207bc27384d505ce015c1d883a7009e00442f5405789aa09b426e8395066e0bd41bb822107be08a402b404f89aa0ec41d385eb001a0a7c11e83e1099200740274047808e060c1ef82170371015e1de800d06d5012e04e85d1063a134201fc5e709bd00160b88004804f000426284e1002a138a012c0bf018a032426984d5099206842de401584da13741ca84c3097e0cdc17a81f703ce07740fc84d509ca139c22e83af001a0ddc1108229077a0f3418981030659002e17b82f5007e04ac001c3a309ad000626e8061068e000400a800309c6002c0138024808b027c042402789be06d40a3806900960be417b8391072a0f6c26b8053027e009c26d8211082a077c273402580c2137c000800b0006138c0da8015068e012c27184df028e07a427281fb09aa077c27381fd00d2137419b82f5001e0ebc137835106ee0fa402183c700ae136c09f81c5004e070412282408017000c271800103ea1382002c16f0481000e00a806109be00041a3804b09ba000c1c9800500c61392002c4dd005a051c03481f303e207640f684d509ce138415182df05ce014c08f80250726003c040844f048210a420a800a80071374000801500c2137c0a38069068e012c001806b00a60234002804509ca10c41c98080808b138424a81f103b207a4273807f09a20e4c27084d504de1214022817d07ea0ae422a404589aa09bc27083f7008901fe26a831d04de1212002c4d309ba0cdc17a81ff03da078c10084d509ca139c21880810732135c1888083011e0dcc1188005061201fa047c4c3097e0eac1db83128107135426e833705ea0cac198826704c608c408183ab06e5020626e833705ea0dd414d837880f7138424a82a103e2076426a85d10632139a039c4dd073a0cdc17a81ff03da078c10084d509ca139c135829f086204e41948379063e0eac081402582a20092035c4ab00010116022845480cb00a4091811a80c7137419b82f508620ebc1bc402782a2009a02fc17302ee090202ec3f3069901562ea84d6808b138426a82b90909000e00184d50002137419b82f5008a08cc1d781f109c901161c984dc8007000426e8045053e000c02a83f509260e4c26e84330972114a02ac045053e000c00081ff09c1011626e84c900aa011402e84e102e605dc09784d680bb132402a804509ba10cc24983f707260166120817908a5015601e80a300050116264800100d20d1c03084df0096051c00a802b00a6023426e833705ea021c03b84d104e2000c0228233075e07c4272404587261372015c4dd08660cdc17a839d04560dd2008c2a309c20a7c264805502ee09dc26b400389ba10cc19b82f500060e4c1ba400389ba08b4008800309cd0046240802b002100b6094812d0732135a015c4dd066e0bd41c983a70465000e00081df000500960a98012802b032c06180cd018e02f426a84c909a60a7c001401189aa130c25f83130021004e17c82f709b6084420a81ed09c1004626a84c3097e0cac19882fb0bb5000e27184dd086613541c9826f092e0cac15c84568003137400083930006032c06180cd018e02f426a84c909a609bc24b85d3053e0ae419540038002137400983af09ca00ac00184d50022009400a80a7013613841f884d1082e076c2734015804a004400184d500ce00ac26e8013075e13941d883a700020e4c03084df014a05241a3804b005a0fd4248801507aa01141f88049003203dc029805705d206840218251095a0af422a404981d603a4273841709a1011626e8013075e139400181ef09a900b600184d509ba004c1d784e503de1382012c00309aa137400983af09ca00940f784e0804b000c26a84dd00260ebc27281ef0049009e080813a804b018426f804b068e02940a484dd00020e4c00983a707620ebc272802b0006004426a84c90146124400a8067075a1364093833705ea009400c80f701f203ec08a805300ae010c1ba843309a6009c2688077010e0fac0448179015a02dc0df82d708a9009e26f802703b6139a013c3c7082e136c241810107e60fdc08540258922028c26c812709ca0da41b284c3097e03ac07680e909ce13441e383cd082e136c1138483085604041f983f70312042c208811305160fac03e8296802b135403384c3097e0f841078265005a089c07b801901d603b407484e709a2105c14a82f308e9004601584dd0002))) ((.seq (ReplayFast.packedGroup 6 0x13c04c804480bf0004190800700be005416182f1054e0bbc23c84230525017e19084e5000e137420b828b008e11e414c845f00be07440e6406989b21024034407789ae003c039810100aa091421481b3082e105420c821909a20f8c0148075879e046a039c2f905ee136c1e3833a80d70b3416284c9065a05e4035840106e61194213406f800e1374007839307bd01ae2628305061208c2031c43706e500c626e839300c5002626e833705ea002401883728007135c00384dd0736000a032c4d1005204da030c01500bf09ec13e80870991015e00384dd073e0524008404b80fe107a01dc0070136028c26884c904f606842e04037878e106420b84db09a20404032805480671324269836500de09e2002c005079e139a00fc2a3068a0bf404c804e801b1354003826f001a08ba00dc26b059e0c642424017803e006c00b82ff099100be01784c509ba0cdc17a837704ae0532013c4df098a130c11c401189ae0fcc120400d89ba0ec41d38026800f1374270800d000e06041c984e2800f1374270800d006e00441ca837b07160e4c1cb839100be131426f84e309ae00ec019806703ce07740fc84d509ca139c0258319000e136c02a811300c20b1c16684d30992011402b406189aa0cac1978311060a134a008c00d09c213741b2836703ea07fc0f681e30402138c26a84e509ce0e741cc837d05a2004418c84c508060a7c19883050105017e26e84e1001a00dc19b82f5072a0dec1c58393072e0e4426284df09c6135c0fb81e703ea07740fc801b09aa1394273826f00960c6400384db00aa0444089805100860dcc21b84d306220cac19682cd060e132402284ce80af0c441ab84ce8097135416980d301ae134c264829f091d00de095839109ad0046168844109021162006c4e109ba0cdc17a8011098a002c27181f703ce07d40ee81f909aa139427383af04de0c641bb814d07be095c006832c8017000426e800b09aa126c168803700c609bc27281e703ae139c22080350632174c006829f04ea09c419783df099e005412d80e505860a9c186402f82fe0964017400989a6138c1b2800909ca069421e402f898a01d426e401589a213241b3807904fd0046270801109c607d400a4027898612fc2b2401189c200bc0088026806f13740fa81ed03c6139427384310882115a008c4d5093609ac01584d305ae137403184e503ce07b40eb818b0022139c02b804b088200d41d6845704360a7c13a84d906e213242678249003a01b401080d101220264188403589021712017c00b09c100b623f844108a9004e19b82f709be110c11b8380801707bc03184e4800b05640aa83e10672136a000c4dd000213141ca800b0002131426e833705ea000c002823306f20ddc26982290026138c0d3835100ba02fc246808b09aa053c0ef82a304d6139c01682e3047e1324017801d02f206d40e081c702fa011426884cf063a0d5a016c4c509aa09ac15183190655004e26284c3097e0be419b849508621394012802d03e207a40ec84d509ce0a8c13582e70ba2173c18e831300be134403584c90176004c1fb845508de11b41d240138006132400e8145016a004c089846f07a6115426d83f300a9009600783ec800b0004262800b09ba0014271805d09aa09ac0128035075e139201ac05d09aa128413582a30006130c25f81e903aa17a427383b1075a0e9c02483cd006e136418982dd044e132419684d3003a05e401a405d83d607ec04584e4800b0004262800b09ba125400284d5054609ac17385d10652017427283ab062e040a02ec4d5092a131413582e70091004e00184c9003a051417b82f502fa044c009810100aa01841b0805c80d707b403d84c480931354151832904b60e9c2f5836b09ce07642f4400580c60012017c33705ee0212002c001098a00ac26980b90016125400184dd09ca03740f781f103b6139c13683ad09b201f4002803d04e60a8414e84d10992133c03b801d004201b42e58088800b13740058001098a000c24a802b09a602e427281ef03e2076c273826d075a136403e83b1074e003c1f08005007e0f1c26184bf079a089c1e783b303d600bc00082d7098900be262800309b6040426c812709ce139406e80b900e610d41b88249049a068426482b7057a028c22a83f700d603e40e88121039a117c23c8049083203cc017811a80fb00fc00783e1078e136c0808127079e0c6c0c384cf053a011c2f084210832105c26483f709a200740be80290242046a035c4c9003a05f404384d100fa0c8c20b806b052d01ce2208456800b136426284e503e209b40ed84e703de02e424a82a305ce03c4002808100e6061c267404580da0112045c26d0751011e18d800f008e10aa042c38909bd000e26b8361000501fe20e819709a101661fa84c8800b0fdc24884c504da0e7400783df07620f841b184e50ace009c1b4836506ce130c25f82a305ce00142ee84270636104404084e700b213440cb807f083e13241e48179044e115417e82b90669016626282e706c60e7426184bf032a0cd417e828f044e097c103824d03420dc402c84c88103130c25f83cd0626089c17e833480ff1244262826d073a003c1ef83b105ce0f841b182a306d606841fa824906e212d4229407389ca124400882a3001e0da41b284c3097e0f341898227066a0bf402784110132) (ReplayFast.packedGroup 6 0x2c0008003000e13741b28367066e0bd4007849f000a139c0ef81e103aa077426a84e5054609bc1d785e50722135c0358001000a139c0ef84dd03aa13941d78007001e127c0f084d504de0f8c15181dd000613141b48367066e0bd4020832b0b8e0dcc18a831708ca040c21583bb00950016003849f0016000400184c5002e1374039800509aa0a8c18c826f065a121415982d3059a134c01784c906f60e5c1c8838b0012135c26f8307024a05e4267805502260112002c00700e6127c007800b0002000c262801709ba0d940fb81fb03d6019c27283af00d20014054839707220e2c26b84df0202004c0068015002209140bc84130842132420b84150832102c164828109a2133c0388289013600a4010821900720f8c08e8074802b001c0398003098a019c00081eb09ca13741d78069093e07ec002839707220e2c26f8013001a135c05481f7001e002c00b836506ce09bc16683e309920f3c0bc8401006e1772009c4d7015200040038003098a005c01e827305420a7426884c9099e00a40bc802100aa043c01c400d801a1374003849f000207ec0f584e5075e00141c584df0722135c1cb807300d202a400184c500ce03640fb800f0016005c1b2833705ea004412281790826108420b840b09a2133c04d8029004200e402d811d021e014403b804300c601c2008c4dd000e127c00081fb03d613941d780050716137c1c8839700e601a40548003098a019c06c800b002e0cdc17a805502220724091805100a6010c1b984390382004420b841508320192008c4dd000e127c00081fb03d613941d780050716137c00580d90722000c262801700e60e5c03480a900aa072419b82f500ce0444028804306e610e40e081b7086e134c08a81e103ee003c23d842b099e118c05080db08f20c94079400d800207ec003800f093e13740f584e5075e177c151831904de0cd417681028017001c24a800109ba00c41c984e503d207ac0ea800509aa139c1d883a705460b442f5400189c6002c26a82d10002139c26e839304de004a005c00109ce138c0ed803109c9000600384e30002135416882a304de00d2000c4e30882001c24a8003098a1374018839309ca07c4002800105b2035402c8454800b001c0078003098a0f7c134814c8003138c01884e501ce076c0f884dd072600fc003801100e60404092800b000613140338441092a005c1d684d9001a006422a845b05aa0b2c21a84c909a600cc051800104e60a7426884cf005200840c3806d007202540484001899213741d684d9074e0ec41d984e5000e01cc0078003098a005c1b48365098612fc2148427082e0c6c26880150822000410a826507aa089c190847705d6117c17981cd0522073c010824e8003001c039841709a200a420c8415001e000c26280170002130c25f83e1099a00141e68471004e046c11382bf023a0a9c177824f004600841484019800e13741c9801100e6049400184c5007e015c01884e500ce00042208017066e0bd41f983f507ee132402a80a3022a0444089801900a2014c1928043009a0dd422780610581003626e83a7075a0ec4271803109ca039c0f883930016110400384950006131400b82a301e209bc16883190ba617a422a833509a602041fa83f7003e0c32001c00709ba127c1ca800300ba135415182cf0036003427381df0049000e13684dd072a001c27182d70056134c00984e7005a000c1fa84c9019e013a009c03109ca001c24f84dd03b60764024806e8007138c01584d309ba0e5400982d704da001c24f8003088200b4039845707e60fd41fb8125086a132400e803b00aa044c02284cf053a011c027c01b09a9011e0038073024a01540e984410062139424f800f09ba130c25f81f103b6039c03783e107660ec41d38005079a00dc11380470642073422f84788077000c00383f509920074015803309ba10d41fb844109a600c4272839500260b5c005826d093e003c26184bf02b6052403783e10ace0ecc1d883a700920dc41e682270076076c073823b041a084c10d805f099e))))))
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
    C6Projection.mkClaims 10 (rows.map Prod.snd) (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 5 16 good prog cert
  simp at hi
end Case0
namespace Case1
def cut : Nat := 0x5000000200000008000100000000000200000000000000000000000000000000
private def rows0 : List C6Projection.Row := [((.pin 0 0), 0x2),
((.pin 0 1), 0x82),
((.pin 12 0), 0x1a),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.low 1 [2, 3, 5, 9, 17, 33]), 0x2041081101201401802003),
((.up 2 [1, 10, 18]), 0x4a05402803),
((.up 4 [8, 12, 20]), 0x5206408809),
((.up 4 [8, 12, 36]), 0x9206408809),
((.cycle [4, 8, 68, 72]), 0x12222408809),
((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.up 8 [7, 16, 72]), 0x1220840880f),
((.up 8 [6, 16, 72]), 0x1220840880d),
((.up 8 [4, 16, 72]), 0x12208408809),
((.up 8 [16, 24, 72]), 0x1220c410811),
((.cycle [8, 40, 72, 104]), 0x1a224428811),
((.up 10 [12, 14, 26]), 0x6a0740c815),
((.up 10 [12, 2, 26]), 0x6a0640a805),
((.up 10 [12, 26, 42]), 0xaa0d40c815),
((.up 10 [12, 26, 74]), 0x12a0d40c815),
((.low 10 [9, 14, 2, 26, 42, 74]), 0x2282502a03403805409004),
((.endpt 9 0), 0x8a903),
((.up 11 [12, 27, 43]), 0xae0dc0c817),
((.up 11 [12, 27, 75]), 0x12e0dc0c817),
((.cycle [11, 12, 27, 28]), 0x720dc0c817),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x2302602c0380400640a008),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x2302602c0380400640b008),
((.low 12 [11, 10, 4, 28, 44, 76]), 0x2302602c0380320580a008)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.low 12 [11, 10, 16, 28, 44, 76]), 0x2302602c0380400640b014),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x2341681d01e03806c0900a),
((.cycle [13, 29, 77, 93]), 0x17626c1d81b),
((.cycle [13, 45, 77, 109]), 0x1b626c2d81b),
((.endpt 12 0), 0x8d903),
((.up 16 [15, 12, 8]), 0x4207c0c811),
((.up 16 [14, 12, 8]), 0x420740c811),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 83]), 0x14e0dc14827),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.endpt 19 11), 0x94919),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.endpt 21 19), 0x96929),
((.up 24 [23, 20, 8]), 0x620bc14811),
((.up 24 [22, 20, 8]), 0x620b414811),
((.up 26 [18, 10, 90]), 0x16a0d412815),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.endpt 25 11), 0x9a919),
((.endpt 25 19), 0x9a929),
((.endpt 25 21), 0x9a92d),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.up 28 [27, 26, 12]), 0x720dc1a819),
((.up 28 [27, 32, 12]), 0x820e41b819),
((.up 28 [27, 20, 12]), 0x720dc14819),
((.up 28 [27, 12, 60]), 0xf20e41b819),
((.up 28 [27, 12, 92]), 0x1720e41b819),
((.up 28 [26, 20, 12]), 0x720d414819),
((.up 30 [32, 22, 62]), 0xfa1041e82d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.up 30 [22, 62, 94]), 0x17a1f41e82d),
((.up 31 [27, 23, 63]), 0xfe0fc1b82f),
((.up 31 [27, 23, 95]), 0x17e0fc1b82f),
((.up 31 [23, 63, 95]), 0x17e1fc1f82f),
((.up 34 [36, 38, 42]), 0xaa13424845),
((.up 34 [36, 38, 50]), 0xca13424845),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.up 36 [35, 52, 100]), 0x1921a424847),
((.up 36 [34, 52, 100]), 0x1921a424845),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x290320340580a012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x290320340580a012423008),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x2903202c05009211822008),
((.endpt 35 11), 0xa4919),
((.endpt 35 19), 0xa4929),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0x2983302e05009a1282200c),
((.endpt 37 19), 0xa6929),
((.endpt 37 35), 0xa6949),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.endpt 38 19), 0xa7929),
((.endpt 38 35), 0xa7949),
((.up 40 [39, 36, 8]), 0xa213c24811),
((.up 40 [38, 36, 8]), 0xa213424811),
((.up 41 [43, 45, 57]), 0xe616c2b853),
((.low 42 [44, 46, 34, 58, 10, 106]), 0x2a83503a05c0b015422014),
((.endpt 41 35), 0xaa949),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.endpt 42 11), 0xab919),
((.endpt 42 19), 0xab929),
((.endpt 42 26), 0xab937),
((.endpt 42 35), 0xab949),
((.endpt 42 37), 0xab94d),
((.endpt 42 38), 0xab94f),
((.up 44 [43, 42, 12]), 0xb215c2a819),
((.up 44 [43, 42, 108]), 0x1b21642b855),
((.up 44 [43, 36, 12]), 0xb215c24819),
((.up 44 [43, 60, 12]), 0xf21642b819),
((.up 44 [42, 36, 12]), 0xb215424819),
((.up 44 [42, 36, 108]), 0x1b21642a849),
((.up 45 [41, 37, 13]), 0xb614c2581b),
((.up 46 [42, 38, 62]), 0xfa1742a84d),
((.up 46 [42, 62, 110]), 0x1ba1f42e855),
((.up 46 [38, 62, 110]), 0x1ba1f42e84d),
((.up 47 [43, 39, 63]), 0xfe17c2b84f),
((.up 47 [43, 39, 111]), 0x1be17c2b84f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.up 47 [39, 63, 111]), 0x1be1fc2f84f),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022),
((.endpt 48 0), 0xb1903),
((.up 52 [56, 60, 116]), 0x1d21e438869),
((.up 52 [56, 36, 20]), 0xe21a424829),
((.up 52 [56, 36, 116]), 0x1d21c434849),
((.up 52 [60, 36, 20]), 0xf21a424829),
((.up 52 [60, 36, 116]), 0x1d21e434849),
((.up 52 [60, 20, 116]), 0x1d21e434829),
((.up 52 [36, 20, 116]), 0x1d21a424829),
((.up 54 [53, 62, 38]), 0xfa1b43584d),
((.up 54 [62, 38, 22]), 0xfa1b42682d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.up 55 [56, 63, 23]), 0xfe1c43782f),
((.up 55 [63, 39, 23]), 0xfe1bc2782f),
((.up 55 [63, 39, 119]), 0x1de1fc3784f),
((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.up 58 [60, 62, 122]), 0x1ea1f43c875),
((.up 58 [60, 26, 122]), 0x1ea1e43a835),
((.up 58 [62, 42, 26]), 0xfa1d42a835),
((.cycle [58, 60, 62, 64]), 0x1f43c875),
((.up 59 [60, 43, 27]), 0xf21dc2b837),
((.up 59 [63, 43, 27]), 0xfe1dc2b837),
((.up 59 [63, 27, 123]), 0x1ee1fc3b837),
((.up 59 [43, 27, 123]), 0x1ee1dc2b837),
((.low 60 [59, 58, 52, 44, 28, 124]), 0x2f03e03c8760e81a02c038),
((.endpt 59 11), 0xbc919),
((.endpt 59 19), 0xbc929),
((.cycle [61, 62, 63, 64]), 0x1fc3e87b),
((.low 62 [61, 58, 54, 46, 30, 126]), 0x5f03e87a0e81b02e03c),
((.endpt 61 11), 0xbe919),
((.endpt 61 37), 0xbe94d),
((.endpt 61 41), 0xbe955),
((.low 63 [61, 59, 55, 47, 31, 127]), 0x5f83f87a0ec1b82f03e),
((.endpt 62 11), 0xbf919),
((.endpt 62 41), 0xbf955),
((.endpt 62 42), 0xbf957),
((.up 64 [63, 62, 60]), 0x1fc3e879),
((.up 64 [63, 62, 56]), 0x1fc3e871),
((.up 64 [63, 62, 48]), 0x1fc3e861),
((.up 64 [63, 62, 32]), 0x1fc3e841),
((.up 64 [62, 60, 56]), 0x1f43c871),
((.up 64 [62, 56, 32]), 0x1f438841),
((.up 65 [66, 97, 1]), 0x21441803)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.up 65 [67, 97, 1]), 0x21c41803),
((.up 68 [72, 76, 100]), 0x19226448889),
((.up 68 [72, 84, 100]), 0x1922a448889),
((.low 68 [67, 66, 76, 84, 100, 4]), 0x3205409811221842008),
((.up 70 [72, 78, 102]), 0x19a2744888d),
((.up 70 [72, 86, 102]), 0x19a2b44888d),
((.up 71 [72, 87, 103]), 0x19e2bc4888f),
((.up 72 [70, 68, 8]), 0x12223444811),
((.up 72 [68, 104, 8]), 0x1a224444811),
((.up 72 [80, 104, 8]), 0x1a228448811),
((.low 72 [71, 70, 68, 80, 88, 104]), 0x680a012223846088),
((.up 74 [90, 106, 10]), 0x1aa2d44a815),
((.low 74 [73, 76, 78, 66, 90, 10]), 0x2d04e09812a24842014),
((.cycle [74, 90, 106, 122]), 0x1ea3545a895),
((.low 75 [76, 73, 79, 67, 91, 11]), 0x2d84f09812e24843016),
((.up 77 [78, 79, 13]), 0x13e2744d81b),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [79, 109, 13]), 0x1b627c4d81b),
((.up 77 [93, 109, 13]), 0x1b62ec4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a),
((.up 78 [77, 74, 94]), 0x17a2744d895),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 70, 94]), 0x17a2744d88d),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.up 79 [77, 71, 95]), 0x17e27c4d88f),
((.up 79 [77, 71, 111]), 0x1be27c4d88f),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b),
((.up 80 [78, 72, 112]), 0x2844e891),
((.up 80 [76, 72, 96]), 0x1822844c891),
((.up 80 [76, 72, 112]), 0x2844c891),
((.up 80 [72, 96, 112]), 0x30450891),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x3985b0ae14e28843026)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.low 84 [83, 88, 92, 68, 116, 20]), 0x740b815229844028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0x740b815229852028),
((.up 86 [85, 70, 118]), 0x1da2b45588d),
((.up 86 [82, 70, 118]), 0x1da2b45288d),
((.up 86 [94, 70, 118]), 0x1da2f45688d),
((.up 86 [70, 118, 22]), 0x1da2b44682d),
((.up 87 [83, 95, 119]), 0x1de2fc578a7),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x770be15e2984702e),
((.up 90 [94, 82, 122]), 0x1ea2f45a8a5),
((.cycle [90, 92, 94, 96]), 0x1822f45c8b5),
((.up 91 [92, 75, 27]), 0x1722dc4b837),
((.up 91 [95, 123, 27]), 0x1ee2fc5b837),
((.up 91 [83, 123, 27]), 0x1ee2dc53837),
((.cycle [91, 92, 95, 96]), 0x1822fc5c8b7),
((.up 92 [91, 90, 96]), 0x1822e45b8b5),
((.up 92 [91, 96, 124]), 0x1f23045c8b7),
((.up 92 [90, 96, 124]), 0x1f23045c8b5),
((.up 92 [96, 84, 124]), 0x1f23045c8a9),
((.up 92 [96, 76, 124]), 0x1f23045c899),
((.up 92 [96, 124, 28]), 0x1f23045c839),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [95, 89, 77]), 0x17e2ec5989b),
((.up 93 [95, 77, 125]), 0x1f62fc5d89b),
((.up 94 [93, 96, 90]), 0x1822f45d8b5),
((.up 94 [93, 96, 86]), 0x1822f45d8ad),
((.up 94 [96, 90, 86]), 0x1822f45a8ad),
((.up 94 [96, 90, 78]), 0x1822f45a89d),
((.up 94 [96, 90, 30]), 0x1822f45a83d),
((.up 94 [96, 86, 30]), 0x1822f45683d),
((.low 94 [93, 90, 86, 78, 126, 30]), 0x5e8ba1682b04e03c),
((.up 95 [96, 93, 87]), 0x1822fc5d8af),
((.up 95 [96, 93, 31]), 0x1822fc5d83f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.up 95 [96, 91, 87]), 0x1822fc5b8af),
((.up 95 [96, 91, 79]), 0x1822fc5b89f),
((.up 95 [96, 87, 79]), 0x1822fc5789f),
((.up 95 [96, 87, 31]), 0x1822fc5783f),
((.low 95 [93, 91, 87, 79, 127, 31]), 0x5f8ba16c2b84f03e),
((.low 96 [94, 92, 88, 80, 128, 32]), 0x800c11782e050040),
((.low 96 [95, 92, 88, 80, 128, 32]), 0x800c117c2e050040),
((.low 96 [95, 94, 88, 80, 128, 32]), 0x800c117c2f050040),
((.up 97 [98, 113, 65]), 0x38c62883),
((.up 97 [99, 113, 65]), 0x38c63883),
((.up 97 [101, 113, 65]), 0x38c65883),
((.up 97 [105, 113, 65]), 0x38c69883),
((.up 97 [113, 65, 33]), 0x38c41843),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0d019231862088),
((.low 102 [101, 104, 98, 118, 70, 38]), 0x3b0680cd1943104604c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0x370680cd1943104604c),
((.up 103 [111, 119, 71]), 0x1de37c6788f),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.up 104 [103, 112, 72]), 0x34467891),
((.up 104 [103, 120, 72]), 0x1e234467891),
((.up 104 [102, 112, 72]), 0x34466891),
((.up 104 [102, 120, 72]), 0x1e234466891),
((.up 104 [100, 112, 72]), 0x34464891),
((.up 104 [100, 120, 72]), 0x1e234464891),
((.up 104 [112, 120, 72]), 0x3c468891),
((.up 106 [108, 122, 74]), 0x1ea3646a895),
((.low 106 [105, 108, 98, 122, 74, 42]), 0x3d06c0d51a43104a054)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.low 106 [105, 108, 110, 98, 74, 42]), 0x3706c0d51a43104a054),
((.low 106 [105, 108, 110, 98, 122, 42]), 0x3d06e0d81aa34862054),
((.low 107 [105, 111, 99, 123, 75, 43]), 0x3d86f0d71a43184b056),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.cycle [107, 108, 111, 112]), 0x37c6c8d7),
((.cycle [107, 108, 123, 124]), 0x1f23dc6c8d7),
((.up 108 [107, 106, 112]), 0x3646b8d5),
((.up 108 [107, 106, 100]), 0x1b235c6a8c9),
((.up 108 [107, 106, 124]), 0x1f23646b8d5),
((.up 108 [107, 112, 124]), 0x3e46c8d7),
((.up 108 [107, 124, 44]), 0x1f23646b859),
((.up 108 [106, 112, 100]), 0x3646a8c9),
((.up 108 [106, 112, 124]), 0x3e46c8d5),
((.up 108 [106, 112, 76]), 0x3646a899),
((.up 108 [112, 100, 124]), 0x3e46c8c9),
((.up 108 [112, 124, 76]), 0x3e46c899),
((.up 108 [100, 124, 44]), 0x1f236464859),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.low 109 [110, 111, 105, 101, 125, 45]), 0x3e86f0dc1b63486505a),
((.up 110 [109, 112, 106]), 0x3746d8d5),
((.up 110 [109, 112, 102]), 0x3746d8cd),
((.up 110 [112, 106, 102]), 0x3746a8cd),
((.up 110 [112, 106, 78]), 0x3746a89d),
((.up 110 [112, 106, 46]), 0x3746a85d),
((.up 110 [112, 102, 46]), 0x3746685d),
((.low 110 [109, 106, 102, 126, 78, 46]), 0x6e8da1a83304e05c),
((.up 111 [112, 109, 107]), 0x37c6d8d7),
((.up 111 [112, 109, 103]), 0x37c6d8cf),
((.up 111 [112, 109, 47]), 0x37c6d85f),
((.up 111 [112, 107, 103]), 0x37c6b8cf)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 111 [112, 107, 79]), 0x37c6b89f),
((.up 111 [112, 107, 47]), 0x37c6b85f),
((.up 111 [112, 103, 79]), 0x37c6789f),
((.up 111 [112, 103, 47]), 0x37c6785f),
((.up 111 [112, 79, 47]), 0x37c4f85f),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x800dc1b034050060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x800de1b034050060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x800de1b834050060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x800de1b836050060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x800de1b836068060),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 116 [120, 124, 100]), 0x1f23c4748c9),
((.up 116 [120, 124, 84]), 0x1f23c4748a9),
((.up 116 [120, 124, 52]), 0x1f23c474869),
((.up 116 [120, 100, 84]), 0x1e23a4648a9),
((.up 116 [120, 100, 52]), 0x1e23a464869),
((.up 116 [120, 84, 52]), 0x1e23a454869),
((.up 116 [124, 100, 84]), 0x1f23a4648a9),
((.up 116 [124, 100, 52]), 0x1f23a464869),
((.up 118 [120, 102, 86]), 0x1e23b4668ad),
((.up 118 [120, 102, 54]), 0x1e23b46686d),
((.low 118 [117, 114, 126, 102, 86, 54]), 0x768ea1c83305606c),
((.up 119 [120, 103, 87]), 0x1e23bc678af),
((.up 119 [120, 103, 55]), 0x1e23bc6786f),
((.up 119 [120, 87, 55]), 0x1e23bc5786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0x778ea1cc3385706e),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x800f11d83a068070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x800f11dc3a068070),
((.up 122 [124, 106, 90]), 0x1f23d46a8b5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.up 122 [124, 106, 58]), 0x1f23d46a875),
((.low 122 [121, 124, 126, 114, 90, 58]), 0x7c0f51e43905a074),
((.low 123 [121, 127, 115, 107, 91, 59]), 0x7b8f21cc3585b076),
((.up 124 [123, 122, 92]), 0x1f23dc7a8b9),
((.up 124 [122, 128, 60]), 0x2023e47a879),
((.up 124 [122, 116, 92]), 0x1f23d4748b9),
((.up 124 [116, 108, 92]), 0x1f23a46c8b9),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x4007c8f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x4007c8f61d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x4007c8f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x4007c8f61e83a05c078),
((.low 125 [126, 127, 121, 117, 93, 61]), 0xfb1e43a85d07a),
((.low 125 [126, 127, 121, 117, 109, 61]), 0xfb1e43a86d07a),
((.up 128 [124, 120, 112]), 0x4047c8f1),
((.up 128 [124, 120, 64]), 0x4047c8f1),
((.up 128 [124, 112, 96]), 0x4047c8c1),
((.up 128 [124, 112, 64]), 0x808f9),
((.up 128 [120, 112, 96]), 0x404788c1),
((.up 128 [120, 112, 64]), 0x808f1),
((.extra 38 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.dbl 9 1), 0xca894),
((.dbl 10 0), 0xcb816),
((.dbl 11 1), 0xcc898),
((.dbl 17 1), 0xd28a4),
((.dbl 18 1), 0xd38a6),
((.dbl 19 1), 0xd48a8),
((.dbl 20 1), 0xd58aa),
((.dbl 21 0), 0xd682c),
((.dbl 22 1), 0xd78ae),
((.dbl 24 1), 0xd98b2),
((.dbl 25 1), 0xda8b4),
((.dbl 26 1), 0xdb8b6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.dbl 27 0), 0xdc838),
((.dbl 29 1), 0xde8bc),
((.dbl 30 0), 0xdf83e),
((.dbl 31 0), 0xe0840),
((.dbl 33 1), 0xe28c4),
((.dbl 34 1), 0xe38c6),
((.dbl 35 1), 0xe48c8),
((.dbl 36 1), 0xe58ca),
((.dbl 37 1), 0xe68cc),
((.dbl 40 1), 0xe98d2),
((.dbl 41 0), 0xea854),
((.dbl 42 1), 0xeb8d6),
((.dbl 43 0), 0xec858),
((.dbl 45 0), 0xee85c),
((.dbl 46 0), 0xef85e),
((.dbl 47 0), 0xf0860),
((.dbl 51 1), 0xf48e8),
((.dbl 53 0), 0xf686c),
((.dbl 54 0), 0xf786e),
((.dbl 55 0), 0xf8870),
((.dbl 57 0), 0xfa874),
((.dbl 58 1), 0xfb8f6),
((.dbl 59 0), 0xfc878),
((.dbl 60 1), 0xfd8fa),
((.dbl 61 1), 0x1fd),
((.dbl 62 1), 0x1ff),
((.dbl 63 1), 0x100900),
((.nth 35 42 55), 0x788d71921c42b849),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b),
((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.pair 11 0 32 1), 0x4c018),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 19 0 35 0), 0x1902a024028),
((.pair 19 0 59 0), 0x1f02a03c028),
((.pair 21 0 25 0), 0x1682b01a02c),
((.pair 21 0 32 1), 0x5602c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 26 0 32 1), 0x5b036),
((.pair 31 0 32 1), 0x60040),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 41 0), 0x6a054),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 55 0), 0x78070),
((.pair 32 1 59 0), 0x7c078),
((.pair 32 1 61 0), 0x7c),
((.pair 32 1 62 0), 0x7e),
((.pair 35 0 42 0), 0x1ac3202b048),
((.pair 35 0 59 0), 0x1f03203c048),
((.pair 37 0 41 0), 0x1a83302a04c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows : List C6Projection.Row := (((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12))) (C6Projection.checkJoin cut (rows0 ++ (rows1 ++ rows2)) (rows3 ++ (rows4 ++ rows5)) (C6Projection.checkJoin cut rows0 (rows1 ++ rows2) rows0OK (C6Projection.checkJoin cut rows1 rows2 rows1OK rows2OK)) (C6Projection.checkJoin cut rows3 (rows4 ++ rows5) rows3OK (C6Projection.checkJoin cut rows4 rows5 rows4OK rows5OK))) (C6Projection.checkJoin cut (rows6 ++ (rows7 ++ rows8)) ((rows9 ++ rows10) ++ (rows11 ++ rows12)) (C6Projection.checkJoin cut rows6 (rows7 ++ rows8) rows6OK (C6Projection.checkJoin cut rows7 rows8 rows7OK rows8OK)) (C6Projection.checkJoin cut (rows9 ++ rows10) (rows11 ++ rows12) (C6Projection.checkJoin cut rows9 rows10 rows9OK rows10OK) (C6Projection.checkJoin cut rows11 rows12 rows11OK rows12OK))))
private def store : Replay.Store := C6Projection.mkStore 9 (rows.map Prod.snd)
private def prog : ReplayFast.Prog := (.seq (ReplayFast.packedGroup 6 0x7e40fa82ff05f605e403381a30342067c0d28165012e02441598307057a056415f82ad05c20b340a3831d01ea03c415481ff048e091417682e7064609f413d8281050e0bcc16e816104e607a413a810104e20ba417581b105720c4402b815105ca0b8c16181cf01120ac40c281870316001c0bd82c5056a0abc15b82ef05760a9a033c177063e016410d8027053e0934009813f00020034117831b016e0c9c118822b046600cc19080d303b600d40fc81f505fe0bec0bc81a3033e06940b2830701e20c8c13d810104e200bc0e781b103120584124816d0652054408a8147017e026406180cb014a008401e402f86420bfc17d816f01f605841948311037e04540738051017e031c0384027864e003c19181350651003618f8059043600cc190801301a6076c0e881a90402080c0ad802f02e20c9c03382a1049600340a781ef001e074c18e809101ca009c19180d5013a03c4079810d027a0c5a086c307064207dc00481a3030206d408c8199050903561908035019202fc08a832880cf0a24125800f02760c8a02cc329064a04cc1934053835a06ac0de404d84e6052a018c307031e05d2009c1db00660c8401a831f035606a418c81ef0432058c0ef814302820c1c03b8157064609740568327064a044c06a8111023a047c01e803f004a0134017805b00b20434029801300ce00c2088c1110235055e18c831f0432058c0ee832504ba0c9c0ab832882f3072c0bc81cc83bb04ec19341db863e06ac0d48019002e0c640f7821903bd05fe18c81ab0352098c0f881dc80670c7c0d581a90066006400b8319042207bc0ef4057862200040fb830500ae05fa0a5c1ad03560c740ea814a80630c0c00182f905fa00c2077c32501de02b4191410d86260c9418f81f5001207440d481ff021a0a0a056c26504ce02b20b1c1ab0352058c18c414b829607aa0ebc26f02020c6a0bcc2ff05f605e40a641bd83da0c720b2c31f03a206a40d081a5051607fc0b2815882c7076c0a781e082bb06b40d4831b03ae079a0a6c16f02c102c60a681e6806700cc1938137065100ce058832702ee0c5c09c8328806300c40198010816302c4193832902af04d419140fb85fe0bec07bc1bd038a0582058c15702c60c1c18f820f04260bfc17d81d10352003c19480f7064a0a6c126824b047e090c11c8241046208bc18e8161016a07ec18b818f045206840d280fb02ea017405880a302b207fc145828702ba034c01a8091007a027400f82f7032a02ba0acc13f05fe00bc0ac40fb862e0c6c18e8329064e003c0fc81f503ee03ec07881af04f6065413c8101037a095c13841fb865204e41934195820e09f207bc0f7064d064e0d08312831f0c5c0328063061e0c440d8822682eb0c5c114830700b2016c0288311037a073c0d88193061e013c189415782ea0c9407b832682170c9c192831f03ea00240e881a90406056c085402f82ae00bc189415d83a206ac103819502b905d618c81ef035206ac18f820f03c209741918329026a0c9a02ac055031e0c420b1c175064a094418f820f05fe0bec18b81a302ee0a7c11481cb02c608c41158161064e09041948209026a0c8a0b1c31f041e0bfc17d81d103520804006816303f50946193813906510036129800d04a105d607b832682e304fc17f817102ea0562104c1770546003c126415d80020bfc0e881ab0412081c1208037806e0572109c31f00f201d403d807700e60c1c189832504fe0c5c109829f064e0a3c12f8329026a0c8a148c0b7052507f612f829b04f506d614a81fd052106be00782a304f903e60d781b502c103de0998328815b02b418480f7061502b607c80fb0659026e07f809b015a0292198c09101390a4e046809a84b7068413f8292845307340bc81ca808f011c114406b80d600ea036c04f00d201b402c406b80d601a20bec23b02c1001e0b7817d000e058212cc25f0301095e0d881ce84ab08e40b0405f809e017a113c1bd039d056e100815b0405089614d825f04f9042e085828283f708e4120816083cb05d4125414984be098402d400b82920792004c00b04b600220fcc00b04b200220fbc00b04ae00220fac00b04aa0022003c227000d07ce1128006801f07ec00741f183f2003a0f7c1f7001d07660fa800e83af07cc00741d583e2003a0e9c1ef001d000e00581d90005074600581d7000506b600581d5000506ae00581d3000506a600581d1000505f60d6800682f706ac00341798352001a0bbc17d001d05d60bd800e82e705e4007417182ee003a0b7c175000d05b60b9800682d705c4003416982de001a0b3c16d000d05960b5800682c705a4003416182ce001a002c00702ca00120afc00702c600120aac00702c200120a9c00702be00120a8c155001d003600781530019053e007815100190536007814f0019052e0a6800e8293052c00741458292003a0a1c145001d05060a1800e8003000c0a08000827f000c09f800081d703ac00440db81b6001205bc0b7001902d605a800c80cb0194006406380c60032026c04d0019012e025800c808f00140238006808b001402280068087010c0024027801a009c0074025801a00940074023801a008c0074021801a0084007401f801a007c007401d803a003200dc01b001900660068019001d005e00b800c802b0054006401380260002008c0110001) ((.seq (ReplayFast.packedGroup 6 0x45401a80bf02620324095808300520652008c329064e04e418b8177026a0c8c0078137002e0a840d38043011e0734114821f0436014c0458319003e0044018c0b5016e0c74009804d00ae006c0e4401f802e0ca409c8317026e05dc09a8323034e010c10f8319042a0c84045800f0066048402e83010056070c0e2816b01c6024418a8311004a00e408a800d801a04aa008c01706520c9c09c8317026e05dc09a8323034e010c10f8319011e014c10d82a1039a003c090805d0602000c00f80dd011a0124189801b062a01dc183825f044a00c400840498646003c00b8033064e0174180800300fa043c0398307025207f4013c1d70245006e194832702720c5c00b8061026e05dc09a832300860854190821f054208a40e6808f001e00cc00a82ff05f601d407c801b0052026200fc327065204e418b8017034e023c0298177054208a40e68137026a0c8c021800f03f20024090808900ba0c0417f82fb0636002c02680f9008e08b40248059000e018418a8077060e08940188258800f005c10a8321043e0c6418e809106520c9c09a8323006604e418b8137002a0c4404c8007005202cc00f4017864a0ca40998326802b01741808017002a009c18c406784ba00f2017c32103a206ac017404b8096000a019c05d0602000c04380d7006501960018313021e0174180802d060e01fc032806c80330c64189800f00ba0c0400c800305fe0bec02680670522025c190404d835a06a418d800b037605a40a281e6803b0c6402e83010006023414880bd00e5006e18c831703660c3c0bb82ff05f6018402681c30622006c05a80b7063a0c6c116805880370c6400d822d049e016418e808301220414059801c80370c64001831b011a006c04d401180ba0c0403c8077060e060c0c88295051e0834008409986220c9c19182a302ee003c0fc81f503ee09f413d809504f2075c02c822d04e1025e050805a80ff01fc0408192808f06b40e8822d047a011a038c07b042a0c82017c2050416081a012c1ad035600bc082802480bb0ca402e831702720c9a015c16f0055017602e8329026a0c9a02ec09706460a8c0b9805d065201c4193405d865208841928133064d015e00182ff05f6037402b831b02ba093c0a2805c8117022c0e38310812f0694192832902660c9a036c31300da0c1a021c2a30085002e18d81ad035209b4005407f80a601fc0e5408380060bfc17d8291003e0574190816704a901c609b813900870bfc17d80708053010c014832280a7020c0db8052810f034406c8223042e0caa03dc177053e0932011c087022a01ec0114069809e0204034405580ca015202fc21500bd02560848103020a0c8c18e81d504f900de18a80370601024e13681d904f501c60078070811f0a7c0bb81ca809b01340ce80f90386073202cc1d300b101c6126824b03e601c2044c299000a0a5a042c021014901ee0968121025501860bb829f033e018203ac1b3009901ce016810f0175015e06f805680e3072c0e6822902d20532033c24d0496090411c816902c101860e081cc80bf074c11f824c800f0414003405d848a05f2020c03f0495007600e804080b700b4067802280b308ec127402380e600d4011405781c208d419740558102017a029c08503720c32020c0e3015d00fe115823101ed008e01f8023008101360e5819b039d009e013830680970a4418c4049863606b40d4814f016100a601480ee80870984056403d8632087c0b14027843e009a014c0f304d60c62001c003065204cc193400380060c54192803d062e067c194831f043605dc014403d865204e41934029864e00a4152831f027204dc01e8029063e003c10d824a8033006400b801502fe0c1a019c31904ba058a014c323064e04d41944003863e000c180821d0052000c019810b06020a741938043026e0ca2022c25d003d010e00781e4806700cc192832702660ca2019c00300520c7c0198327062e0a741808173034a00f618b81cb02d208ac0bc8329026e0822019c32702720ca2018c18d00ad00be13b8109062100ae0b5805280530c9c19181350651000e0018327026e0ca2013c1ab0352050c13481ef03c500960f5831c803f0cc418c4013809a0c72008c32103ee002408c81970509000e0198321063e07dc00480590436000c03c807500f601cc18b831302ee0a7c12d81cd0232065c142400d826202fa001c32700060c5c09c83288007000c19381390651001e00e80ae800705dc18f80590436009c14f824d001a08c4115801303b600cc0038003034605e2001c29f02ee08bc18d80b7064e08c411582330642034c01a82ff05f60c1c00181790342067c0d28313005e073c008816102da0ca41228321022a0c1c01a831d01ca02fc06180cd018a00f400f8025015e016c082810700a9004604183070062063c0d88061061e006c07f805e80070a7c0bb832105fe0bec04a809301220c7412382450652058408a8045063602dc19080d3006a0c0c00182f905fa05e401881a1034a017405580c5062600fc01e80c1005600a4010804b002203b4024804301b602e405480a7011e03f40754007858e05dc18f80590436009c14f824d05ea04fc000800d045e0c6c168832705e208cc16d823104560b0401983210026034c16c82df03b600d415582d705aa06b416781d105a606ac16581a90592) (ReplayFast.packedGroup 5 0xca400b8327026a04e41918317001e004400080030012002c05b80670631000e0008329064e04e418b8177026a0c8c0078137002e0a84021808f039a08a4003821f0436014c0458031063100060088329064e04e418b8177002e04d41918033024204dc00a82a100ba0c04001800102a6057c00381a1033e00241898315005a043c006816f048a09040e7831d0642014c02d8005014200a4022400d864e000c191800f001603740bb8017054201ec127821b051a024c11b4007865204e418b8177026a0c8c00780170066048409b82a100ba0c0402181cd042a087c045802b038607140b5832106320c541888025022a00d40718091001900060088329064e04e418b8177002e04d41918033024204dc150805d0602000c00381a1033e0c4c18a802d021e002400081cf00a606c4002802904ba0a3400c4005864e000c191800f0016037400b8033002a0a8402e830104f600f404981d7011a048c0928127010a00ea000c329064e04d4191800f02720c5c008800900160bfc02e8001002e067c01b831503420c4c09b80050026007400d80e301d201c200ec00301ba005c0d0831302ee003c019801505420bfc17d802904ba0a34020801c80370ca409a8323002604e418b808b00060374087805d060200b40bb800f002e00cc090813705420bfc17d803d032a023400d8321005e085408b824b025600fc09780ba80370ca402e83010006045402d812d02550016194832702720c5c0458003026a0c8c00780110012002c06e801703460c1c0cf831502ee04dc15081f903ee0c440e4805100c60554002801f035e024c04a801b04f2091c03d824f043608da00fc01700660054014825d0292028c025401b862201741808003065204e418b801703420c4c016819f062a05dc09a8323006604dc15081f903ee06bc04a82790046017c19040098006005c0d08313021e0174180802d03460c1c0bb8323001e00cc00a82a1061e02040348065009e01bc014806b04f600840eb8054800f0ca41938139062e05dc00b8135064600cc0908137002a0a8402e83010006010c04781cd0452085410f821b00a6022c1908319000e037404680090626006c18a81c9022a00d400980e3012202fc064809e8013000c18c808d064e0374191800f002e00cc00a82a100ba0c04087801d00e600a4094802704f5001e00b821f063208541908327065204e418b805302ee04d4191800f006607e40048121011204dc00a82a100ba0c0417f82fb0636002c02680f9008e08b41278059063a001c0488061062a))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert :
    (ReplayFast.runProg 5 (ReplayFast.evenMask 5) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem close {p : Wedge.Path} {w d : List Nat} (hs : Wedge.Sheet p 6 w d) (hc : Higher.crossings p = 6)
    (sub : C6Projection.root ⊆ d) (hf : ∀ k, cut.testBit k = true → Higher.Six.model p d w (k/2) ≠ (k%2 == 0)) : False := by
  have r := C6Projection.rowsSound hs hc sub cut rows rowsOK hf
  have claims : Replay.Claims (Higher.Six.model p d w) store :=
    C6Projection.mkClaims 9 (rows.map Prod.snd) (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 5 5 good prog cert
  simp at hi
end Case1

end C6R7Projected
open C6R7Projected
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem exactProjectedH3 : ∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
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

 f 64 → f 112 → (¬f 42 → ¬f 66 → ¬f 67 → ¬f 81 → f 91 → f 97 → False) ∧ (¬f 88 → f 97 → ¬f 126 → ¬f 127 → False) := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h64 h112
  constructor
  · intro h42 h66 h67 h81 h91 h97
    have m64 : Higher.Six.model (C6Projection.ofZ z) d' w' 64 = true := (C6Projection.modelSeenZ z d' w' 64 (by decide)).mpr h64
    have m112 : Higher.Six.model (C6Projection.ofZ z) d' w' 112 = true := (C6Projection.modelSeenZ z d' w' 112 (by decide)).mpr h112
    have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = false := Bool.eq_false_iff.mpr (fun e => h42 ((C6Projection.modelSeenZ z d' w' 42 (by decide)).mp e))
    have m66 : Higher.Six.model (C6Projection.ofZ z) d' w' 66 = false := Bool.eq_false_iff.mpr (fun e => h66 ((C6Projection.modelSeenZ z d' w' 66 (by decide)).mp e))
    have m67 : Higher.Six.model (C6Projection.ofZ z) d' w' 67 = false := Bool.eq_false_iff.mpr (fun e => h67 ((C6Projection.modelSeenZ z d' w' 67 (by decide)).mp e))
    have m81 : Higher.Six.model (C6Projection.ofZ z) d' w' 81 = false := Bool.eq_false_iff.mpr (fun e => h81 ((C6Projection.modelSeenZ z d' w' 81 (by decide)).mp e))
    have m91 : Higher.Six.model (C6Projection.ofZ z) d' w' 91 = true := (C6Projection.modelSeenZ z d' w' 91 (by decide)).mpr h91
    have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
    apply Case0.close hs hc sub
    intro k hk
    change (0x200000008008000040000005200000000001000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x200000008008000040000005200000000001000000000000000000000 : Nat) = (2^129) ||| ((2^225) ||| ((2^84) ||| ((2^132) ||| ((2^134) ||| ((2^162) ||| ((2^183) ||| ((2^195)))))))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [m64,m112,m42,m66,m67,m81,m91,m97]
  · intro h88 h97 h126 h127
    have m64 : Higher.Six.model (C6Projection.ofZ z) d' w' 64 = true := (C6Projection.modelSeenZ z d' w' 64 (by decide)).mpr h64
    have m112 : Higher.Six.model (C6Projection.ofZ z) d' w' 112 = true := (C6Projection.modelSeenZ z d' w' 112 (by decide)).mpr h112
    have m88 : Higher.Six.model (C6Projection.ofZ z) d' w' 88 = false := Bool.eq_false_iff.mpr (fun e => h88 ((C6Projection.modelSeenZ z d' w' 88 (by decide)).mp e))
    have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
    have m126 : Higher.Six.model (C6Projection.ofZ z) d' w' 126 = false := Bool.eq_false_iff.mpr (fun e => h126 ((C6Projection.modelSeenZ z d' w' 126 (by decide)).mp e))
    have m127 : Higher.Six.model (C6Projection.ofZ z) d' w' 127 = false := Bool.eq_false_iff.mpr (fun e => h127 ((C6Projection.modelSeenZ z d' w' 127 (by decide)).mp e))
    apply Case1.close hs hc sub
    intro k hk
    change (0x5000000200000008000100000000000200000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x5000000200000008000100000000000200000000000000000000000000000000 : Nat) = (2^129) ||| ((2^225) ||| ((2^176) ||| ((2^195) ||| ((2^252) ||| ((2^254)))))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [m64,m112,m88,m97,m126,m127]

#print axioms exactProjectedH3
