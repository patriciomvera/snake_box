import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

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


end Wedge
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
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
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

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
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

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


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (257+2*k) = true) (b : assign p (258+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨s,i,hs,hi,dx⟩ := a
  obtain ⟨u,j,hu,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : s = u ∧ i = j := by
    cases bx : (endCol p s).testBit i <;> cases byy : (endCol p u).testBit j <;>
      simp only [bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> omega
  rw [eq.1,eq.2] at dx
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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
          apply (h.ord.2 i j).mp
          unfold CertH5.near at edge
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

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467))) (.fork (leaf 37934560485379) (.fork (leaf 90718904295555) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40133852274697)))) (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 8247209713667)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))))) (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893927177464438922) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 114908697059469)) (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 18143619768329) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 14698111115))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 1351717) (leaf 88255274414891845003001860))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))))) (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 100617059360903) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 89464347826477860678582308))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447385737) (leaf 128104984289417))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128105521160329) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898317) (leaf 59927477723179)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 103915460059301) (.fork (leaf 103915460059277) (leaf 103915460010125))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 34637770743823) (.fork (leaf 61026049810447) (leaf 61027123585039)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783081)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 99517816152213)))))) (.fork (.fork (.fork (.fork (leaf 103915996881045) (leaf 134702859460757)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 65425170161715) (leaf 65424633258007)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65425170161687)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 100617327796375)) (.fork (leaf 135802505322663) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129)))))) (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566992417901101244610)))) (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 44535120437257))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259970569) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107132035271) (leaf 128107132035209))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59929625468997) (.fork (leaf 130306155323589) (leaf 114912724033677))) (.fork (leaf 130306155323533) (.fork (leaf 121509793800333) (leaf 130305886822541)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843418185) (leaf 62127843418129))) (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 140244250453817950360633488)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327135158341) (leaf 64327135043605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 65426781003847)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 122609976631495))) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804653068487)))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804653068439)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 66526426882121) (.fork (leaf 66526426882073) (leaf 66526426865737))) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 123709622493385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 105181121531399715726983244) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 139103053717661) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 123710025179297))))) (.fork (.fork (.fork (leaf 123709890961569) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007331) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))))) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 139104127393965)))) (.fork (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311710749391465442033838) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 62129856946257) (.fork (leaf 62129856946225) (leaf 62129722695761))) (.fork (leaf 62129722499121) (.fork (leaf 111225898279995991730552880) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440295513) (leaf 66528440295481)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8523833459) (leaf 8255332459))) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227361) (leaf 4292897)))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4358455) (leaf 4211007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103)))))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4260199))))) (.fork (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4440469) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))) (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))))) (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4538845))))) (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4489727))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))) (.fork (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1335435) (leaf 11677319179)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 548875) (leaf 1597451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 9663832080) (leaf 9866182672)))))) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13825064979) (leaf 13825630286)))))) (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476))) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 14698315828)))))) (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))))) (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))))) (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 876611))))) (.fork (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d3d0f35855ac16d61d73047982bcc3a160c2b0f1585cac2bd617eb0b45873cc2f263e891af882e242f1237890b64826a415e21f5504c087f4c150a17b104b14c0a654923d8914f889f225f931d150be18cf224f9309171f644ef2618c60a6305384cf2616f21f4b0465875cc2ee617eb04b589bc253930b9105e44c72617c60ab290e4c75cc3e953ec98bdb820042c923e891af882e242f122b490eb9854ac3cd6161b0e9e8ed2410360c1b0479853cc14560cab12244ed26177a179295a4c200414a60c2b0af585fac5a1217930a8a82bc43eaa0981054287f4c2f621f4304b14e9263c361f529524c322c2d1622498eb9823cc2fd6156b137849126761216c91424c7bc415e2098105a0823d42c1937898400826c43b6209810b5a878842c193d8998448b62614a61d0b0445875cc15e6161b050d8d2227d1316490fb482da42d91268985298322c3d161d73057985fac3a36348985c985e4c3bc6288985e987d4a61131d0b19588222c15e60bbd050d85e4a761316490529820a43eaa1d151e704b42610021d0b0615878ac2e5617eb05c985e4c781208f30595855ac3a7a087d187885832781308010b248294c2d16091b0b6487da42f12082904d8876c43eaa09810e8a878843ea6160d0bd185ad26be308010ed082984130129f18ab9873cc3ae60af30bf582dac4de317931d78c2ef43a792af18bd187d4a65e31f550b85823cc14552cf18eb9823cc3cd6161b0b758a04261e31e210556823d27ee31ddd0abe8c5c26ee308010b5085e8413012b718a7482d343cc20b8904868d5c63e1614f306554e5c63a7a0c630bc94c5c616fa153290b8c21042e4214f89738c26e4167136718b88826024ce31e990b4c8305254e31ddd0a9c87ff418713c7185a6879847e622d3104864e1c62bf217f90b2b4c1c6169a39b09038c79ac3a793fb1859c873e25f631ddd043a82a64149a0c7d0a9c4cec62d4a0ca50f7b827dc11320b59061c4e6c664c23d611070886c63fe6160b0eb982bcc3cd6161b04f58a04265631d3d1158c75cc3cd53cb18e8a87d4a59631fe30e9e4d2c63f4617929258c53a43cc23f31119885e224163168d06264fcc629d21e6105a687f424e6309f706098583a5663176f060985afa466335310b854f4c629e61e4a9698c22ac6a6308f30605494c67c621fea9c98c2d3429ad29318eb985faa626317eb1098c75cc3b953e318bb9876aa5c6316030f1c4d8c63d8615329318c2d6c4ea2159b04ce888c63b8e15dc9e18c7a6c2fb60bc89a18c7a6c3db524318490874c2706316530eed820ec11360b9b0afd87b1c14ce1fd50aee82774133a2e509ee8c792412d236510fea826743ff615dd05cd82f1a7da31d730f358db462e861d3c9368c888417913ad18f248594c2fb60bfb0ae38219c70a20bc904ee825a412ba1fd504998574a5ea31e9b05fd87f524ea31e490b298256c16b6089b0acd8776c2f4e1dc705e48574c12ba09dc90a8c7a6c3ab53e518b4a8574a5ca315b30ae94d9463c92165304ae825a42ba61fd50bd38226c2bf534518f4d8571a48a3095d0ae94e1462b8e08671828cd8042bb920518eee8209c2b4e15bd13c8c7e4c17fa0c5295c8c3334127d33918600877743c3216e70b1b8763c2e9e0af70b0282f844b820c390f4d87aea4d2308010b24826042d920a210bb487f4259231615045282f12492317610b7082102512308010b24828442c220bd09788c200410621fd106088593c46213311905087d4a46230bbf11088a8442f6e20e09288c55ac722308f3048d4a4462f4e3111844d87b1a42230c010f638cc84113608e104f089b8254230a5306218f58244230a5306218c98258231ddd063e825f418a538118e8a855e2502320a11d704c0463a7a08f51790825aa5fc30c091bf0c7a542ad127e184008d0042c912be1847987dca67c31ff30b05875cc15e61e6b0b0d827ac41420bbf177048786100209a115104bb862c9e3ae09b70c2a6c138d26e18f8d8210275c30a5316708290c51c23ce185a187d4a59c30a530b918310c71c31fb30fa94a38614a60a4315d048386100216491b30826043aa209a10fe88e68411d216c89eb0c294c2ae61f730e79875cc11e60af30e758246c16d63fa09b30c592410c231a11cd085b2264c30a53064585a2c3d161d73047982bcc39d6156b0e8d8fe8641421f530fd982d0c2e462ba185e1874f267431e490f74877a417912da18b88820c26b43164912508294a7343176905a887f42634308e90588820c27d430adb0f6d8226c3d3617a70ae38ca866c0209dc9150c5d8c2b793ca18eee82e0c130615bc9250c2d4c2d9138a18b248294c19921f529050c5ecc2f8617229790c5dcc3a5537218624829242c122b218eb88210266431ddd0f638571c11361e9b0f8d85f1c3db61ebb0ade8292413062821049c4988610c20cb504864a88610c209809910c75cc17552221844d8776a7843098105b582bcc39e524218eb985fac1725282186008777439b21ffd042082b042a7127c18a948577277831583049c4af0611361e9b0f8d87b6c1082160906244970610ce36011e604a70618021edb0f5d89b0414920ac1061c49b061802169b0f6d8210414120c489e60c756c2fb615c70598874c43c9209dd0aee879a416520bc89ba0c79242bca0b1912c087a6c2fb60bbb0fdd82fec10ce17391b0082ee43faa1d91044a82f226c83089b0f8d499063cfa0c389d20c7a942d060bd89920c2b943e4a1f549e20c30042d361edb062482924141230418ab88210240831e49055d826ec1136159b0eed8276c1792080906244f6062bf2097896c0c74542f86177892c0c30043bba169b0f5d879ec3af60827061c854e43ffa15bd053e875143c8a15710e828920611b208409c40c30043c921ddd044c832642b7a17c704138309c11361e9b05cd8256c2fb61d9b0e988e406179208d104204c4062c2a1d95048287a125c031df90f5c4d806600216529300c30042d361e7b0ebd821043a0a15710b224d006130216c90fb9823cc2d1530018539879cc2ba5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33909a9ac2b6c11360b7a9c9ac30043bba1e190b1b85a3c3a9e174f057b8581417c208650bf68810418712c35852f87edc2d7e0c0f049f85fb42c0a0be10b2988de445aa3bd584ce8574a57ab3ea106244cf5610022fb905bc4f75618c60a2c96eaca9c42b7935d5850d82bcc111539d58f4e82f2253ab08270ade4c7563a16178890eac54e454e217830ade4db56644217ea936ac566c3b8d3ad58ace898c255ab08d9064c830e245ab0c010bd38219c11361e9b04ad85a6c166220d58ac8821027eab32950a748ba54122e23549daac5774522215d299aac560c2b7923559f448322c2d161e8b0eb9823cc15e6172b0555873ac2fd6156b0e8d82e4c2f260bbd04008294c18860bd30fa98778c41421d3d061a828d42c1a1fff166249e56113617a69dcac2dec2ef61f7b044d82a6c3d36097b0fd38e1443a8a36010f4e82b5475a12e9584008306414321ce705808dae2652b08011c4a8780416020c3d0f1e8c292712b3d1504008592414a60c43148a858443c2216010a8089d144e7230a49e8ac200412021701041e858f45849291584008f624171217891df2826c44e8a3c6505e18d564130216210f1089de43bc630150eb98df92602b0a530bf585e4c17a624c49bf2c294c4fcb161b151c4ef9649ca1f43065c8f79247cb0a850bc94f7962c920a531b128bd943ae60c8b0fa5879ac163616c90e9e8a3842a2a1ea90ad48330c2ef21f530f7e82aca49cb23651b128bd943ae637a505a18b1925ecb0a53061585fac3eaa17930e8a8a22246cb08010529830cc58ca1d730af585fac2f260a8505de8258c460a17b11e328d5645672226584108260278cb2da51b624b1962c920a5306458586c6f4a16c90fa982f743d522fc89bd2c592419161f4b0f3585b2451c2151512344b69610020a53058085c04188608010e9e8f6243cd6096b05c4875cc2ee616210af8827c4104217eb046582fac5b0222789852c593c584920a58ff687ad46d092f2584bd855ec11360a9b0eed85e9c3bf633a11f5c4b4962a6615d29a92c294c6c4a1f530e8a85f0c3eaa157910e4830aa6c4b16490b0d8746c3ae60af3061587a2c45892c2584008592414a62ec50640858443c2216970aa4874f47b122fc90f35855ac2f121d7304798782c2fd6091b0bc987d4c3f46086305384bb1618be36c584008294c13020c4314f84cb162dca1f549162c5b242a2a1f549662c2b0c2e9934c590508a8e2498b1d0b0af585e243b6215b104b14fd162d721f5497a2c20045422098093a2c2f742fba1fdd041e830f4540a308914f882e242f1222451bc282ef42f2617eb040d875cc11e6161b05158ec22448b08010b24826042c221e1117e482ef414a617930bf5875cc6609378584008540415e22f0495c2c7c6c2d36089b0f4d87b1c10ce32a092c2cf9a43ea53985852987d4c14261e1b0bb982faa5d0b158306464da16790a33a11c2887a6c2f0e0a4718424f2163bb617db044d87a6c108e17871842c7734165920858579827aa7e0b1fff04df4bc162c922a490b6449c163c1617eb1de485e4a660b161b1e7048c1614a617c314708d4164a221f529282c7d2c3cd628e105bc4c4163ae61cea9082c5fac14361d7305798322c11162ff89502c20042c920a810b9887cc419921d770fbb8ee62500b1d7306458fa22400b268916c48bfe67d1217889bfcc5fac3ae627189dfcc200416821d410bc488cc410612df98b248294c56e23c71048687aa42e5608ab0655875cc11e614f30fe58302c145616eb060d820c42e460b93059985ae43eaa09650f62879e42e29277985c9857f42fd61d730bb548de6180238510f4d85a6c1082159105988256c16b6089b0acd85e9c3b8e30509d3cc7a6c148d2a798fc28749264f3169b0420489e614260b929e3cc200416ea1e210e9e82e2450f31e6b183cc75cc3a1520798bd882ec412c52fb98610855e26f730bf30fa5879ac3a7a28e105bc855e418b217509adccfa243ea925b98b7285b22737308630fa94a6e62d1a084c98dcc5bc42d9121b98f4d85a6a7d7336010fea4bae62c9e34b89b5cc5e5416d23e89054585dcc2fe608cb0ba88f602697308010b248d1a4647216110f0887b9c2b2e3029139cc2f0c62722b39852982e4c2f261efd0ef1875e4119617730f0d8a22262730a530bf5875cc3e96161b05bc8e8e63a2a2a39866187d4a647308010b248294c3ffe3c590ed08b96470d235591af885cc43e620cb105a4878dc7b120bc30ac485e5461b217eb040d875cc11e60bf30fa582eac14d6161b058d85bac2e4617510bfa85de43dfa09ad06618317415661f52986cc2e4c2f261efd0ef18294c17a61f530f0d85dcc2fe608cb0ba885de26ab30a530ab987dcc3ae608f30bf58246c69112e5985298228c3eee17931af885fac44b31d730ab94f16614a63199102c8e1a411461f7715cc85e4a40b308010b24828f44b3217311dcccf6243b112b998bf58286c3ae60af306458222c5331259993448b62453333e8905c44c666100216490f988ffa470d20bdd138c875cc3a161e2b0b9585fac172617930b7e89a242c1a3e890bc482d043f9a16b4938cc294c2ae60c8b0b0d82c6c7d122ce916c485e2469121649052987fac10360c1b0bb9823cc29e6092b0515832ac6f1216c904d4856a43eaa0c33180cc7d4c3bc60ab29ff4c200414a608a30fee828f42f2617eb0ff58306c14361d730bb9853cc15e615730645854ac12560cab04458fa242f12378914248d68279d309a90faa4b3a6100216490e7e853f417261feb060d8286c2ee614f30579824ac1956088b0b0685e241682378912b4c260415e216c894b4c53f4172531698fa985fac7cd31d730b0d4b9a614a61ceb0b75875cc11e6161b040d87d4c3bc60b929a34c310c14a524698f5482de270d330290f73878dc61520bbd0bc985fac18360a1b0eb9853cc15e615730645854ac1956088b1af88fa24171217890400859242f7a160d0f10823d4455309810f78826c42d9134a985c982ccc3ea538a98fa982bcc3a3530a984008592414a6) (ReplayFast.packedGroup 6 0x89b0f4d8566c2f8e17a70ae38769c47f928c38b78878542b8920c385a682e7a7e870c8b0b45875cc11e6164b0ab589bf417b1234384008592463421fc904c0827c43d11294384188224477b9214385cd8309c79412e43855d87aec1376089b0f4d8566c2f4e15c71c288769c5e0524438ff98282c3ae614f30b0d858ac703a1f549bc1c75cc3e8620709dc1c2004730608310f88826045b071cf3057982dac6da139839f6887fca53073d3105ec4c60e3bba1d9b1b8182e6c3b061e830613856f255070ba104c04ca0e178209809141c2004130215611a41c55cc3ae616f29c41c322c2d91288385298328c2d461dc49f81c54a417912f039336827726e071f1b0b4d8ae1411361e9b0f538219c4cda38509a81c200413e216f104c089f842ae61f6913fe4b80e3f3209809b01c200412d61d6b05b585dcc29e60af305e587b2c39e609810f02827c42b8920038af8827c411dd2ffd8f358ebf44ffb1d730ed88c75257fb1551044885b2247fb1ddd050e8577413ba266d1cfec7a0c3b0615bc98fec2d343bbd21fd85c485e243de22dec9b7ec7d0c3a7926fd8b818827275fb16490f35855ac3ae608f30e8585a2c6cf924fd857982dac3a7928fd8529879ac2ad61d730479873ac123634c49dbec22d412192b7d8bd8822d467d9237d966e824343c1a17bd1e6e495f63faa15fb0bfd8226c2b3625ad05ad82cc26cfb16c91f4487bc417112a7d8f258f7b41711227d8ffc830ba78fb08010fff87c443a821541064e858b260fb080104868783455ba08b50eba8f082777b08010b24853a46e7a1d730ff98782c3a16172b0e758fcc41062090d0f06828843a82098113f0873cc3d520af304c482e2416d60a710aaa8ab743e6a17230e7e8c0426e7b16490ab98322c3cd6161b0b648e074547a0c0b0b05823cc15e6313d8455827ac7c7b090d0f0685c8c4c7b17bd0e7e874f2547b08010b248fcc4106215510f54826043a82154104868d5c413113fdd8af8826025fbb08b504c04df7611ce17d71e2e4ef763fa208311cd0875442e2227e096eec592414a622110b648e6843fe6160b0eb982bcc1986161b04f58cc4255bb090d0f0687cd479bb15750e9e4b37611060b030e9e4937610021e6b05b5875cc15e61ff30e7987f4410621d511b384ad762aa216c899aec21dc3a2e1e2f1cd88735a6abb1e6105308768418ae0b570bcb82d9c5e8a16569b2ec5a343c99265d8600877743c320919061c489767cd2172a9e2ece6c458bb08830581874f43cd6156b05b5875cc11e60af30ff985a2c39e620e095cec574c673b1d9d174e48e7657c2091a9ecec75cc3fe608309acecc4141915259d8f9487a447139299d8ae9856f410ce1e9b04134ba763aba16dc9b4ec594c3e36169b044d87a6c2cce086716924b2763d3a175d124ec573414d9389d8b1187ca410a21ecc904ec320c3a793f1d857882e225e3b31b5049f4dc761586080e938ec7a6c10cd3b1d8b298e1442bba1e9b0f638814411360b631c8ec5e9c2ba5291d8fb982602623b1f4b0b0d8b6043ea52e1d846d82dec16121e249d0ec79242ca60bc90f3482574126215d304ce87942703b0a530bd98e382603b1d73058d480761272089b055d4bfb614a6095b055d8e7b277db0af104c04afb63b62178899f6c24346ae217889ef6c53cc3e152ded8af885ec44fc125ed85ac853e273db1d31049c825446f5921ed84d9875727ddb0bc91776c73443a6136ed8e8a82f8c172617eb040d875cc11e60c8b05158d6e249db2a3905294e3b63aba1edc9476c2e44189930ed92e085c347edb1e9b05834bdb66ab236c49bb6cae343a61276d8630856846d8a355904c048db62ca61ddb041d8226c173615fb0f638299c3faa09dd05f28d9b62cba15d29336c594c18a608530b19889b62d6615d29e36c58a42d912c6d8b29874c42ad20b5b04ae8566c2ba617fb05f287f526f5b159916c08a8e2775b08f315d6c206c172533ad852488eb6686225c09ed6c7afc5b5b176f04398bab24b5b0c010f2487c6c3bb621ad842087a4417912ead85d285efc2c3e34ac9d56c30041936157b0420823043e8216449a56ce53414122d2d0edf876bc2c0a08d905988c3343ab608d10f4d8c7343db61e710fc44b4b63b7e0c010f248b0b417aa36010bd38226c12b60adb0e9887e243a4208d10f148c7343b5d2c2d8f24876bc2c0a08d9186682344639a1e290594874a43f120adb0f6d8226c3d3608c705fd8571c3faa1edd064a87572639b1e490eee82f243bb60bdb044d82a6c15b60abb0bbd87e24187209390fc28e20417fa1d249866c77743a62095b0ead8226c3d361f9b0b0387aec194209390bfe87bd26a9b14e30b61854ca729b1ddf0541899343b5d214d8fea832542ba52e4d8631874f26c9b1d9d0ae9499362c0a3e750f4d8796c3ab617db05fd85d1c2b8e152704338259c3a620b310edf8d8046b1a162f15c6c792439a21f1505e48b6363bca1fd49ac6c7ee46e82164f05df8317c143e0abf0fa18d1a43c920a530b2987ffc5bea0ba30fd188c14641a15d30e99832543ea61fd50f0d8246c3bca1773047982f242a1617ab0b3587dac2ad608a9052e874f42f6e16bf0ff1855d42bfa15ad062c85fc2641b0c010f24877742c460be50fea8225417920b910f4882ca4108215330f8d8270c11360c99063e82aec2a712df594fa82f943faa08950f684a7d618021e490b298574c192a1fd50ef282f2410121e690b5f87b742f3a1591042087c6c1936089b054d82b6c2ef61f890bc2878942a4a15990af18264c2fd61d730f3585dac3a7a28e10aba857f27ceb0c010eee8588c2d361edb0f5d875ec3c4e0841044c855c42a722a71061c87e243f060c25053e855126f6b1e490b29854743a3a0b5f0a7787ebc15ba0ba51a288f102736b161d060e82f7a636b1d4d0a6b486d62c9208e90bb485b226d6b0bd3052949ad6556a1dbf119a4aad63c9216530a8e82c74112e097705af8783c167e14ef0abf87ebc109a15a50bf682f843d0e1e9b1e2048cd62a2e17bf161a4b4d610ca))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b5b8afd8d90466b72491060048d6e2ca60bfb04338cbac3fa9255b8b248565439ca216b0b64875cc2de21d0b0bf588f942b112a5b8f42856c42d91225b8ae987a543fa92c5b9368857ea68b70a53064587a2c3ae60af30e7585fac3a3634a90b9149e6e45d60a529dcdc5be429f20c03061148e6e2c9224c505c4826a42d91259b8f248e0c417920a951ee88b98a7d373c9b06004ba6e7d12168906458e4ac3d092a9b852987d2c2c36222a9e4dc74c4166214d1106a4926e2c36389b988285c8a51371e7d184dc2ff42b79209b9faa87c3a7e371ddd0fea8bc942bf60bfb044d87a6c2cf617c70f5d830e454e2153905ac856f43a0a3e1b853e879125c3716490bf5884143ae615b11c414c86e14a61f530b0d8786c68371d730bb9830ac105617150faa4806e3bba1ebb0413887526fd714d1042049fae152a1cd10fea8a98c3a6123eb85298322c3d161d73057985fac3a36179305c987e8c75d52eeb8faa82e4c3e6617149d75c2f8c3ea52aeb8bb982c2a65d71fe50ae948bae2fd60bd30bc94b3ae180209e104708210271d7151516154a3ae10ce30eb9b268e14241d71649050a8b0ac779616c893b5c79243e36169b044d87a6c2bf638511ab5c5ca43fa9256b8bc982e4c52d70b3314444c5ae14761f2890b5c294c3b96161b0ee2899ae2fc61f529d35c79242ca61729040a8f1ae6cda16dc9635c7ce41829346b8f58879c4191e16a513554c1ae180216530bf68cc8c1082167105248928c15b63ea10ece8226c2cba391c92d5c79243ab617db1f764c6ae3faa0be50ae94faae10c6292b195585e4a4d5716631d55c5e4c3b0a32ab8ff585dcc2b953cab860085c842a421ef89255c294c2f26081b1855c23cc18660a2b0faa4bcae18021e490e9882cc429a21cd110d648cae18021d310598854843e8208409c95c75cc1395292b8b528218c15ca09849f15c294c15161e8b0bb982bcc11961d1b1115c7d4c785717c31c084b0ae14a60b5104bc87d2c11961d730bb9873ac3c3634c49be5c2d6c4daa15dc9de5c294c19161e8b0eb982bcc39d61d1b1a624972e18020c49052487fc4608121cb8f248594c18d21e95062482b6c3db6089b0f4d85e9c2b8e34cb8ae985a742db938cb8b248294c19861f530b0d8746c3ae60af305a587a2c2d9208910b7287ae25a9716490e7582bac3ae61773064585d2c2d92089117004d92e15b60abb0afd87e24187208450fea4f12e145a09930f9a8b2c248972b8b0b91882846b1617eb0eb9879ac2c363ae093c5c598c29ca158495c5c5bac561608f305f18aeb25b1714fd0e9e4d62e14a60b930bc982ccc29fa218b9b5a82ef44e152e8b840085fac10360c1b0eb9823cc29e622929e45c200439d616eb04f5875cc11e60af30ab98322c1156160b124949c2e3ea625110e9e4ac2e14a61ceb0b75875cc11e6161b040d8d2c43ea5290b8e7585bac3ae608f30ab9822ac7be5260b8ab9873cc3ae60af30b9582dac141a340b8bde874f2481715c104204e02e65c60b930bc987f8c18c61d3d1bf9c79ac16d61d73057985cac39e63df390f08c1f25be725f30efc8f3ca4be716530e7387b3c442615d3179285e9c10ce089b0f4d82b6c3e4e1e7b1cf14f3ce10020a5314b98228c194615970fbb8775c2c7e1f7f04c982d342fd60c1b0eb9853cc2ae60cab04c0887843aea1e0c94b9c594c7e2615d3179285e9c3f4e0867044d82a6c3d360adb055d87c9c2ef616a70f3d8e78c2a0a32531a3489ecc122e3d3293d9c20042c9217310f98822c43a0209370bcb829dc2b6e08770e9b85a942cc60b4d06098eb8c2fd61feb040d8306c3ae617730479853cc18961dcb0f358572c2dd60cab0be2876142e46237d0aec82bf412b13d338b248294c73a617ef0fab856bc2fbe0bdf0eb785a942cc63ae30bf587fac10361d730bb9823cc1916161b0ae5824ac3b560a2b0b64886d418e21ce50faa82e14122a1f530f8e858b43f7a08c3055a4e74e100216490fff8f94c2aae1e570e6b82b5c12ae16a50b318304c75c617eb0ff5875cc2ee6157306458772c17560a6b0ae5826042d920bf10eba831c439ca15ad05c28546414ba09150fe28566418713e5385a68914c175e17af06578cb8c75c532538eee820242a4a1e250b0187c4a48a716a51cc987efc77263ae305c987dbc2bc608090a924ee4e2fd60c1b0eb9853cc2ae61e6b06558878446f9399384008598c2f2617eb040d8306c65c61d730479853cc2a3e22938ab98322c18160cab1249c260443c221b50f06828843fa13f138eee8594c13461da30ecb823dc17fe08ff0f1f825fc17ae0b4d19718eb8c3dde08090a9282dec11360adb0fc4855c46dc6166e9109c20042c9208190b0c820dc3d1e0c8f04a785a942cc617930bf587fac3ae6177306458572c2d920c710ec24d78e2fd62cf1040d4e78e2ae21f890404874144c02322304a24db8e2d4a16630bc94eb8e194a0c1305c94cb8e2fd60c1b0eb9853cc2ae61e6b06558878455b930e38600874c412b6089b0f8d878ec10821ff10ab44cd8e13c6205091b1c7d5c11da0ad696b1c73b466b935638f248eb443d361edb0624829a418d22e6384ee87f544cc70bc705cd87fea54c717fb0acd82d6a44c70c1304d64f18e3bba0a8d12d1831f42b7938638fff828342e5608ab0eb9823cc12160bab053585bac41420a5d0f5685ab4182617f092d1c77742e1a17fd05464c68e17be176d0bef4fa8e6ab229f09751c79243e36169b044d87a6c15b61ec70bed829247e0615dc9251c2924686238509451c30042c3a0a490624827742d821709043685c3256470b4d1bee4cc8e3c9216530b4d8ae143d36165d0bed8219c70a2364d05e44f88e4eda08009711c598417422f6d1d11c20042cc22a829911c7a6415c5222385418e6c278471649052987994484708730faa4e08e3be20c1305c48d75417253fc3840087a843f42098093e1cf2844cd93bc3856d87b6c2bb6089b0f4d82e6c2f8e17a70ae382e9c47f931c38400859242ae60c8b1b61cad74130126c38a8382c1c2e0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f991b6285854522a17a10faa859042b120b43065c85bc43ea6175117e4480be100216490529858443c22150117b3825645f9216151faa87d4c64820ae50b4482e12639f08010b2485cc4116236e69b67c20042c920a530efc8aadc409e17310f98822c43aee364f049b856943a6e0b991ca7856242f2a2d4f0eb985fac172617e310c54b53e3b963eb70bf182f12729f1d0b0445875cc15e63eb7050d8bd6a6c9f0a5304318a85c3d0a0a550ac48742c11161d730579879ac2c360a1b13634813e4fee346904008ac3c4e1e248f1cc78fa242d163f43047985f0418c2291c9cc7c20045d1e17c10b108a9f417b12e8f9547875cc2c963e231d204aa3e100215730625826043ab20c611c4a4923e10021efd1aac85e6417260981060d831845305270f8af38569413cd2b0f84008218c14c62de71d2085f0418c2210f1aac8245c1301210f84008592414a61d3d04b5855ac16d61773047982bcc1496091b0e79875643ea609811182874542c221e1119e449fde3b320b991a348b7dc10c62a171e2b4b7de100216491bbb85e5414aa1f6905b48f3dc3ae6164b1d20831844fc20a110f088bdda79ef0ccb0ee58fadc3c0a17e305c982f1418360a8914c14bdde16961eb89bbbc20042c920a531e3b858042a922a7705c9827142fc616c51f5b875cc3a160c2b0ac487d544e0a1fd313854a9de2fd61d730f358ebc278ef080117db82e4c2fd60c1b0eb9853cc2ae61e4b135b4bede10020a5304e285f8c2d8a3eb70eb98742c18560b890faa831843fa6098111ce87d4a7d6f0a530f358586c44f526b784c08318474812ab79feb8bd9c462e26e7125b85e9418dd24b7939b8fa2419161d730bf582e4c3dfa37378bf18f9ea4e6f0801189b87bf4138a29371ec487e64712a36c50b2085622526f0bbd144b4c4de14a60b930bf58206c3ae608f306458332c3b96161b051587814706e091514444e0de2c921f5505e285bc44b713fd785298218c14c63469150b8f15c49ae26d70f7e82e4c2fd6081b128b875cc11e6161b05158bb5e3ea61d151b9d49b5e10021d3d04b585dcc14961e590aac85f045b4924d7840085e5414aa325714ab875cc2fd60b930f7e874f412d6156b0bb9823cc1496168b0aac854047d11295784008592419160c4b1f44858443c22150112828596264af08011ccb8592278af08010b248294c6b8e1f53048a85f8c172617eb0ff58206c3ae6177304798322c2e960a2b0a7287d54632e39978b98822c43d0931978400859247d2f3e890508878443d7126978faa82a142b112a97840085fac14361d7305798312c1116261704ac4a25e10021efd04e2874f43cd6096b0eb985dcc3a160a4b168b48c5e3b4a17a506574b45e12b217c105c44945e100217eb050d875cc15e60c4b0445859644c2f17c10b1082e22542f0a5304e58572c3ae617730f358586c3fd626c6940bc20042c923ae70b40822c43aee2ee71373876943a6e273b1ae38e2825bcf0a530b258792c3ae614f30f358586c183626c69773cfaac4dcd36e79d5589b9e2f4a09369d73c20042c9223470640828442c221fe70b4b858042a0217491b638dd9c5ecf17a504f34dd9e658e2ac71ae38949c7d560863057285e4c2fd61feb040d8306c14361d730bb9823cc29e60af30ee5854ac3cd615cb04958302c145616eb0af9832ac11160b850f5887ec43a2e36a705ca88e9c102621fa91d3c7f143be20c8905a1874f42a4608c3059189de42d6a090d0bba4da9e16861d3d04098b49c3eaa1f4505c48230c2d6a1617054e8dc9c12461cfd0be8828342ac137278b9189de4129a17f5060b88294115a17749693c5e5411121fc49293c294c3ffe1f530bf182454172617eb0ff58206c3ae6177304798772c14d61e6b058d8572c14561fc50ef889f1c14aa088919e382e124f8f373b0a9187ffc5b8d33c78531874f43b862dc7862e82aca6b8f161b048d875cc11e617eb0ab585e4c53b60b929b63c76942bcd26c7975d87d4a758f31110eed4ab1e17f21dd89963c294c2c961e4b0eb9853cc2c360c1b1463c5e4c56f60b929063ca5ec10013f478bc982e4c6d6a1f530ef18ebc2568f156f0ad287aba468f0a5304ec876942f4a397b0adf8c11c195e1eaf0f028332c2d961ecb0eb9823cc29e617eb048d875ac2f260b93040985f8c44f530478b248f3ec7d1221870f8285c1439ca17930b6485fac14361d7305798332c111609050b7885622430f38871d4385f8c122a337b05c94ea1e2ade0905066587b2c3ae614f30bf5875ac5d75388785298cc1c120a0ccb0b65875cc11e617eb048d8e6e42f25330784008592414a636fb0eb98772c3cd6161b0fa98218c2f261feb040d8306c143617730479853cc15e615cb0515857cc1956088b05c2856c4176216c90f0a85bc464821fc505c485fe4102621fb061a828d42e02156105918283243f70b430e9e4fbee2bda0bed05ef4dbee3a1617eb0bc982e4c190a0cc50ac44f3ee14a60c8b0b4587a2c3ae608f3057985fac2d961d1b0bc982e4c120a2b7b8431899aa66f7081b0479828ac3bf21f549abdccc8c3cba2b849cbdc77e478f5297b84d8858a4148217889f3dc294c2d161e8b047982bcc2ad61d1b113dcabc43a793c7b8b248294c68d2333b0f2989cec2ade0caf155d875cc19161e6b1f448baec3fd6081b0bb9823cc2b960a2b0a7287a143eaa15b1058a85b225d77179305c98298c3bc61d3c955dc294c185617eb0bc982e4c14c61f330ef1874f42ad608f30b458fa246e7714e50faa49cee122a17e31210885aa66770a531c9d875cc2c361f531f55876ba72770a530e858272c185615eb0bf585e4c17260bd30b248294c3ea61e1b048d8746c2ee608f3057982f2c2d96156b0f458fa2441b616c912ed832bc51b61ce50ad88c4043ea925db99628585443b529db85318204c3a7921db8b248836c2d9228db04098936c3eaa1ec50ac4876c42b6234db85de8258a49b7255b0f578ebc251b7321b0e72832ba41b728c30bb74fd6e3b3a153297adc5f8c1725375b9f158fa246a49) (ReplayFast.packedGroup 6 0x6ca10fe8820c42f121e0d0ed4828843f9227e0a8d0d1a84121a1e0d0bde873f478f254a11dc1875cc3c5616b4a350c5cac11560cab0eb9823cc29e615731b9e8302c3e16234304185b2863fe60c2b1fa2820c2a94308010ab9879ac13021d3d04f885ef456e170a19dfc824342e5608ab0eb9823cc6e7a0c0b18d05dc8614a62e8b1e4585e4c2e460bd305de893fa964309a50652827daa643091b0479855ac6da17d218600877742ca6162304208f2ac2e4215210f21853e416721fe50ae9826cc8c41612186008223c10e626c1042082f3c2c126620ab10c588c8c416621a110824ba8c437c210b6e5e8863c921ddd0b11825743cd2235b059c8ee6a84433b931d715f086153a1eccae10c329417256c218b7c873e43a420ad0aa10c7774c84315bd04cc8a9c2f0430c010eee85cb4165a0b7d2fe087ca419821d8d053a57f062ca61e330ef285b8aef831d3d0ee185c8acf831721042051f063c9279c105e48776c1076089b05cd87b1c14ce15dd04ee9fd042ca54dc18b0487572eb831e490f53987044da145c18a6c856f2f3830c010b4d87b6c18920a490ff88ac82c3831e490ad382e9c3d360b9b0ae38576c13ba0a69062451b0618023ad10f4d87d6c3db61ebb04138292429e20ac12a60573063f260853053e8278ae98308c30fa95530679421538b260c9f04149144c18f24878a416520a490aee8d1443db550c18b298234c3b3a38ecbfa0c5a742a5a15d30b5987e4aee83232b062455d0610d20bc8b3a0c79243c52273ebda0c594ce5023e51202052d063c92165304ad82d6c1136159b0eed85e9c2ff6225b05e4555061136095b11955150677aa1edcbca0c7924675a0c49049488caca283165305ad89d442b36093311185b9063e361ddb1c805d90618021ddd04ad8756c11361e9b0f8d85f1c3d7609390a9c87c642e325c418ade8736410814c418f76823b42c1d54418ff18fadac883154d049f5110615861f9f045f85cfc56160cc30fa19810649fe1722a020c9fac3faa257d0bfd853442b363f3eabc0c2ce410f61d271dcd5ee063d8e364124005ae06198e538139c0c2a6c1935538184638331c11360a9b04ad82f6c5e554d818aee89f0c13b9558184f187e4acb031e9b0f5d89972f3031ff70ff68283ad303165f0ff682e7ae30346810bc982e4c14c62cb0bf40daa042fbd5e818bf185bc43b261589064282f12cd032ebb2340c7c0c3a061d3cad40cadbc2fad6a819f7d87fb43f7d72818bd38219c14ce089b0f4d82e6c12b6169b041d8bcaaa90316630ec9592062c920a530faa982043ea60915058a8241454b5608184318a4ac3b2608c504825bc061576265ca780c330ca60177018600877743c6a09350bcf8797c3fda30eca580c5e4417220c14a980ceffcfa016301847985a2c7d117d018fff8303c2f6e09173d00875cc2ae60c8b11df8fa2410360a1b047982bcc2dd6088b27008d7c46bfe21bea700c2004420a0b89170d82ec477d97a018fff8742c18561ceb0bf585e4c14c624ff0b9182b0c2e9a30a90a728d5644d1235f11f4488e6c3ea96801854d8799a90031ec70ee38226c2b361ddb05ad8bcaa5fff1eb5054e821324fff1ec70aee4effe155616ab0eb9823cc103623be96ffc20547eb535ff8529893fc14c617930bf58206c3ae608f306458586c14563e890fa9832cc6e753cff8ead896ac17220b30927fc294c56fe1f530b0d8246c3ae608f30bf5855ac5b160b9295bfc294c3b860b330e9e8df7c1725357f86658572c145616491f4487d542c2a1515048285b242b621584953fc7c642b79327f9b5f87ffc460a307f11df875cc15561ceb10df4c1fe14a617eb040d875cc11e60c8b0b0d828ac7d122ed691dfc294c3cd6161b13634d6fe3ffe081b047985aac2dd621bf966285c8a7d7f17931955856126d7f0a530fff8298c2f2617eb040d875cc11e6161b0b5585bac3ea620a10ba185d327e7f0b5b0e984bcfe3cd62cb1109f49cfe2a5237cb05984acfe103608f30fc5828ac57bd2d3f8600854e4127208c112404a4fe3bba16231c1f484fe3bba16230f3585dac3a7a28e1047e855d42bfa1599061c824e43cfa383f8ade87e0c2f8e089b0b134ff7e2d4a0b9297efcc47414a537df9498879aa4fbf17ed060e8b6b257bf1649052987ffc12ca1d490fa4873a4784539df8b248294c2aca090490efc59243ffe0a5d0b5485ea43ea93adf86008777412323934916fc592419523ce8966fc200414a62817120f85f9c156e1f5f0b80858f460be0a550eaa853a47d120c8b054585a2c3d161d730bb9823cc15e617eb052585b2c3a36179305c98d17c2fc61f53043185e943d5d345f95a387564120a2e9b11aa4c17e7f3e1da50ab74fe7e623e319f0bc985fac10361d7304798312c145609d904ac85e942c2a373b0f574c67e13b22a9e90cfcfa6c2ab62631054d856741722316a954fc5e943d5e0863118f85854413e0b93040d823cc1456373a904fc294c2fc609c50fa98586c3ae61d0b061589a5a463f0a5304ac8aa5c14960b930bb985f8c7491311f8529857e417f20959154b8292c2f4a179305c985dcc3d5e17e30f0d8e6e2483f36cf0bc985fac3fd6081b050d875cc2ee608f30579855cc17e60c8b06258332c14d61e6b0b0d82c6c2b16174b0ae5828ac1116346917378b5bc56de09051a778db1c71dd34ef8afc82fe44a2d38ef84008edbc462e25171d5582ec4522a276f8be08260276df248f1cc74adbe100216490b9887cc42b112d6f852a8c5bc64ae1d370ad2824da62df09051f44826144e1d2e6f840085924639e232f057e87bf414b239af1237829547d2d246f840085924575e09811457859042b120ac50b78896e43ea92baf85298bd9c6b5e1f53048a8dcea6b5f32410ba28faaa735f1d5505ca83154122e08010b248294c130228af0b20856242de216c910638e2bc10661f529c57cbcbc156528af8b2488414171209b118dc4bcbe10021fff0b20856242de21df1062e48cbe3a7a392f0afc82fe43aaa2a969c97c200414a609d910178fa24552e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89b0be352526153a1eb50aee87b1c138e089b054d8221c2d0e29b8bb24c53a42fa15649860087ad43ae2170d0f9082102d4931ddd0f5d8209c2b4e54491e50856f42a260852b624c20943b2a17c4ba24c226c15b554498eee953047942177d0629561263cc214e904c452126114a15c4b824cd1442db950498eca85e54b5014049a3848794ccaa15f898f248594cf5121d6505b285d943b1e0bef054f85a7c3b3e1fd50afd82fec11361e9b05bd85f1c3d7673510eee82694194a16a52f44877dc12de16af0ade8f9d429b20a090f1257a26134a0ca50b52877dc12de16af156a8f9d2f5130917052f96c22d51308010ab982dcc3ee61cf31305875cc2ee608f3057987f042fd61d2b048d82dac96221d3cb444c750cd96258b13f585422614a615730fb99ef443ae608f30a7e8770c2fd6091b2b4851c26c2a25950bd84c246c3ea55b098adf8200414a663d104398750ca36246f10b0d8786c1236151b0eb985dcc11e614f30ef98212c1696172b0ad5873ac2bd617eb0bd587dcc3d56156b0ea585c8c6be23a2310f0960243a7a61510bde82ef4194a0a0d04c987f04efa20b3304c092e442c823c4b055f5602610020c0105298594c17ba7af10e7e853f417860a0d05c98264c3a6a0941065282f4c12c617cd04c087464d7a215c105e096ec4135a1d110b4885f2429ae3adf15c882cc44d6a095b0ead8534c39a608d3044d87a6c4ea21f1b0f5d89f7c108233b10b7b51bc6b5e25670bd78c5a9486a15af1bbb88200414a62a1105e19dd442e461ceb0eb9829ac2ed60b1b066187d4c3bc61d150559983c4141a15fd04a089dbac1e316490fff827f42aea2fdf05d483172eee30a5323089dd44f7a217230e7582bac2dd61d730bb9823cc1296176b0ba58206c3a725171040087f042dfa098105c9829043c8208550f5c545c610020a53050682504130217c10afe9d9c63bc62a38ab38de9c42e4637830e755e9c6157e1f430400874f43cd6096b0ab582dac3ae61773047982bcc1696172b0ad582e2c2f56168b0aa5873cc6be221e139d882fd43f8209810520859043c825bb133d8c294c17a608330b1656ec649fe2305042a9b442e76308010529828343a6a0941059a826042b821dc105e08330c3ea60b330459856b429ae2b912118546c6eba26cb12c5882afafd630a533d589dd442e461e0d057585bac2dfa60d0bd58c294c39fa14fd0ee1878343ea60cab05e9853cc18360992b658c586c123674b18eb9823cc2e561ceb0ab58f8f2b1630a533b98878342e560cab3ba8875cc29e61e6b060d9ff443a797731840092cc416ea1cfd3ba89ef445fba090ca598c20043a7a1e6b04b5855ac16d61d730bb9823cc15e61ff30b95873ac2fd60b8b0b45873cc121a307d0b91874d4166a08b504c0857043c420a2128188ae44946224ff04d2908c294630a530f2989e6c194a5f90a118c592414a624ff0fa9825543b2a0ca50b52874cc11661fa90b6485f2475be26b4a818cd62c12aa1fd10a6b5ff463b8614fd0fa987e8c132577d1865682732afa31649061487f242c597bd18ab99ab443ee56bd1846182cd4141a48513ba858f46179a53e125a898b4410e659d13ae8c2d0c2f7a0bbd048690e44eea159d18e9e879ac2ad61d730479873ac2bd617eb048d85c8c19860a530fa9893fc166616a504b18264ad5a31d730479873ac12366b50b168c294c17ba64d10ee1873f43c1a172b2a68c75cc4fc964d185299dd443c1a16fd043985c8c15d616eb3068c5dcc11e61deb040d8264c7fbe6b10bba8c5cac11561d7304798586c2dd66b519c0e85c8a96a37e5139a8c21ccbaa20bdd21a8c330cfaa32e6930205754614a661512ca88794c3e8665518e9e893fc71361e6aaca8c294c3ea6279b0eb9879ac43f561518b0d8892412357e518aaa82154134a16a50f5291942aca33cc11a18831228ca3080105299fe44128217bd268885cac3e5608ab0eb985dcc11e61e6b0b0d824ac2dd61d3d0b5a85c8c11866ce0a428c294c39fa1dc30506889743ea57f91b1c89d242bf230a5325c8874f412d6156b0bb9823cc17d6091b050995a4297230b4305de8e614132563918fa19e64287230a530b95832ac3ae614f30b0d8306c3ea60b3304c95e64614a66691050685cac19561d730a79879ac2c360c1b0e9e853f43b86569194448264acd2308010e7e874f43cd6156b0eb9823cc1696172b34088552c14821e41147e9b442e9230801052985c8c39d60aeb0b75875cc2ee608f30a95879ac2c361deb04558206c9a220a0d050092c443a7a16fd04c99ac4617a60962a588c294c17ba0b4305de823d43ea60be304c95b4463a721eb8a688c20042d4a1ea53408875cc2ae61e6b0b0d826043f820a0d2b0885c8c15d61773049585ef4158616b4ab08c294c681646118ee18a8e2f4230c010eee8292415b616db0f6d8226c15361e9b0f8d85f1c2f3614fb05fd821042b7a1fd5133882702d0230801052985bcc3c561ceb0af585fac12c217230fe0828342f7a16b504618258c13260b330a7e94c843ea553e18529821cce6c209552b708218443c23c8b0fb9873cc2e4608f3057987d0c1986091b05b597382c3c3090d131e87832fdc3080104869bd843a823d9d0f3555b8614a678e11e4585c8c15861f430661933842e561d730f358586cb9c31d3d3670c770c3ea54ce18486878342d6a1cfd1958878aaf1c31711041887fcc18161d730479879ac11566f60bfb0c579416323f1ab7b0c2004121a1e0d1310875043a7a08310e7e9ad862c1620850b915cd86ee42086136b0875cc191621b532b05b5862e561ceb13cd89884c08165618529879acacc2090d0455832ac11e614f30b758306c2e460b930bc982ccc29fa3eb6ab30c20042f7a1d410e9e820c41816160b047982bcc115609eb0f06873f42e456c6184008592414a614e90f309c2847916172328d09f6843ae615730fe5879ac2c36373d04c082524a74217bd1e3c874f43c1a1dc3045587d4c2e2a30aaa9d0c200478e2082115b85f686100216490ff98742c2e56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4079385c8558c3b3a7c79333487e4af8f35eb91608854cc6d3a16670f338259c11360a9b0f4d8776c154e16db3cd4906e4149140798f248594c11a67e690f5985acc3faa0bfb0ffd87a6c17361edb05e3829242a5216dcb1dcc7aec104e61b8bedcc7f54bb7315fb05fd8226c3d3617c728dc596e63e361d9b044d82e6c157649b98613994e2e37356a904ca546e63d7661b98ad3994e283730c492c948324abd730c010f5382e9c11360b9b0f8d82a9c2bb6084106248582414120c92a95cc7a0c10a609030f538226c144d6cb98eee8594c2ba670b90bd38219c167a089b0f4d87c9c66c570b986008594c2ba617a70fd38219c11360a9b0f4d82b6c2d4e169b13609d52418927d4906495cce614925339856d8276c2bb6089b0acd82e6c2f8e09bb05d3994e63bba3ca12a248214c127216030ade5c4e619821e74a89cc558c3b060c52a09cc280c11197e39b0ec829242db61edb054d87a6c14761e6705fd9c8e43fa96a398561822fa94730ac3040f5c8e62c9e1fff04df90864129a1df90400960e4186a0a3504f787d7c15be5038ac1cc2efc143e17b72a549cc62a0734039056187e7a80731f4d0ace82e7c3e5258a9050682e343ba62dff3ba882e8c87216bd990f09878297b31f4d049f5cf6614a61e6b0b0d82c6c60321d3caeecc218c14c66918a6ecc5e4c17260a632dd4597662fd6081b0eb9823cc19160a2b10da87d52a3b315b50420587663c921eb10b38879c42a5209710f148fc14100277592fac85a9468d24cd93dac830d42c6a165f3e6cc598c2f26253105165336614a61fff045182a8c12a61e7f0bc987fac2ee61dab0635828b4185a098d064e57d6614de0c6f0f579ed62eeb30801040c8586468d6094ebdacd8964b232465921ac877e42f6e6359afc48777a86b31df532ac877e42f6e5ba9048b9cc64e531655985ee8294c3ffe17bd23848794c3b5e0a630bc987fac2ee60abf0ed5831ac2c5a1743064e59966152217d0a32cc592414a61e650ab28787c155e16631f5f589661802094d220c8ba8c2bba385133a087f5410821ec704e387a6c8432089b054d8281c160e0827136083124110e16870b0487c84eb321ddd178e85a34b332164d0abe856f411fa1d3d0f35875cc2fd62b3128745d6663bba1dbd0ade8ba142cea599990588bc72d33317df05a682b5ae3331d5b0fdd82fec3c620bb90fbc87f52dd33172328348961439d556998f24824a42fca0a49059c82b6c11361dbab94cc592414a66be9220c904643faa17eb040d8285484321d7304798292419161e6b0b0d85bac3ce2097133a085b243a7a17230ed782afc29ae17690ee18598c2d4a24ab0fa952c666ac653e8b98cc777c3e9a63198561824fa863308c3348c5f4662f063354ae8cc32942d4a7ca91e20856baaa3316530ae38219c48a216dcac8cc5a943b5d6919bea89cd2292330c01050485c8415f20994a08cc792488326be90fea9086414920c490f38854a42bba38510f6387a6c11361ddb38d4943a284331653056d87b6c7d42089b0f4d856cc2f4e30eaa20cc792417f61ffb0f4d82e6c3db60bc732605806618026be91d689d7043d361f5b0f6d9f3a414927fa90ac091f0429e16be98f24824a42e5224a2a9f4c79242ca60bc91d689d7043bb638310f4d87e4c11361edb0ea387b1c149215dd0b19854b42f3961e98f2492ba43d3658a90a9487a74149216db0aed82a6c173608a705d39560295d31edb06538569c149245a90fc95f3a618021ddd0b2985a6c3db60ca70ad39d52410820a490fc982cf43c666728a874cff7cb8420caea074c7924f6d21e9b0f6d8312418d20a690fea8998c2db97b698f2482fec2b8e1fd504b485b72a6d31e491b28945a43d361edb3ce08312418d21fd50efd87fec15360b9b05a382f1c2f3a16dca8b4c594c17f60867112d5f9a63c9275492e9487a6c149215292c54599a63c921ea70ad382e9c11361e9b05cd87c6c3bb608c70ae38576c14920c490a94951a6b2522e9cb234c5c8ceea27bd11e459a1a643c23b7ca434c30042e421708a834c5c8c1566301d0e755fea63c920a49062287e4c3d4e089b0f8d8776c4b960bc8add4d5f2483516ba98f248312415b6089b0eed82e1c2c8e0bc90ae6879743cd975a98f2e879b43c5a16dca2d4c25c413c579a985249c6a4189169a992e5879c4179171a98f249e4a44d8161a9b3e0824e283530a533b3891aa414a56ea98ae985e9c11366f00ab54c31246a6a1d24a354c74f43cd61d730e7585c8c166624eca954c7a6c17f6086710a65f2a6bf121d6eae54c594c11a6339ca654cc44413b974a9854c82102a9531df52fc4592a63d36169b11955e2a679420938ac54c594c17f615c7043387f545ca216dca054c256cec825f29844d85f1c79414f2985249dca6b2520c48ab94c260c10a567298eb8855c413c57b29860087924179217090b388536ce7020840a194c8784fdc17d298f14878c2ba531ddd056d8576c11360b9b0be382e9c8a917929840496b22b2530c010f24858248d9171298600879242ca673c90fa69f0a410821ff10b0482f242a5209290b6e87f54d45315b30eae528a62bb6702905cd87a0c174e0852be14c79242ca60a490624875c42ce20bc90634829a43faa16dd2414c24cc2f3970298eee82b6c2bb6089b05cd85f1c174e15bd0ec18214aaf93161b048d875cc11e61ceb0ab58b62c2e4573c98f248ef0cba9163c98eee87c6c3b36089b05cd87a9c184e39fd042959726159a25c0a2e4c569cea921e8304295a72618021e490bd38219c14ce089b0f4d82e6c15b6169b041d82924189246c9842083024b593167105e45ab2618021ea70ed382e9c1136159b05cd87c6c2f8e09bb0aed82104a9820ac105245e3262c920ae519208798c118a1e150ac2831c42d917f498f2487c6c2d36089b0f4d82b6c2fb60a490624825c418120bc8a5a4c5c443d717349a0248294aa6931fe305f191c2286930a9104185f5262c120840aea4c292470a215291d685d5263bba08270ad3915262b7a0853053e87e4ad293) (ReplayFast.packedGroup 6 0x7b450b388292415b61edb04ed8226c3d36159b0f9d82e1c2c8e58a904dd8b27429ea150d0f6c824e285ab0a530fa988c1449356cd58f248594c92aa08d30b4a9ed142ce20a49056d87b6c11361e9b052d8756cbaaa42192c548253416521e9d0ace97314918a42c53c0a857e4b40a52c525628b58c158615deaeaac7ffc13fe15ff064b855dc3e9e171f0baf820fcafca1d2ea4aac594c3ffe15d32fb2859c4149216db0f6d8276c15361e9b0acd828ec188e1e670ac3826ecf8aa083f2df2873b418fd7c55a10c876744b396c558b298588c18920adb0b6d87b6c13b6089b054d87a6c2b361f1b0fcd8296c3b76087b0b3d85bec110e0b870b2382a9c14760c070b438311c114e1e6705fd8561c2b8e09bb0b8387f54142a3f05210c825349e2a6e950ae997d943b3a16710f94821443d227a950f665ba562ca608d30ad9962a43cda1e9d0ae65ea5618021ddd0b298574cbeca1d9d0ac0859c415a21f29066087e4411820b39378a825b4838a088d0ae6856f43e5a1ffd0efe8738c15f2150538dc5bc562a1a1538a78ac30043bba16530b118578c3d6615d30ee9876742dba1f9d05d687eb4b22a16710f94821443d220cc10f6682234838a309aac8ac3004108245e50f2487774efca5cc5246290b14d02a1e2930728777414a61623059e8fdc48e8a08930f6687c54f02a15f9220a85f0c57220bc30fa98317c2c9e5320a20adba6414a578158f17873b4185d68158eee87ca49fca0b3d044987c54144a0ca1061885b429fcb60e50eee5df9612e27820abf2c57e460e21ed70f4896812b7cb0c010eee8594c2ba65f6505ce87ca4e94a08c116ea5b7962f4e69c9044d85824cbcb0adb0624517963b3a4ce528f2831242db668013f725479618021609063698fe2fdcb0c010eee82b6c2db609db210c8226c1536159b0fa687c6c180e17070420873d4838a15bd0f3a82ff411194ce58eee825c4149216db04ed82a6c2b360c470f33826ece94a60e58ade82ff42c060938afb2c30042ca67125062482b6c2db61edb04ed8226c15361e9b0acd87c6c3f360a5b0edd821ec2cf616fb04438591c118e1d270bd3828ec1676157b060385a1c188e1e670ead8561c1376170704208574c3ba63469062f82efc2c9e1ddd0fff941942e3e1d9d210c9ae943bea1cf520e287d34b30a15bd040f82f3411fa09ed1f68821aaa0cb1ddd0fff96294d74a083f0e76831fc12e20b9d3a52856f42dea155d0ab65ae9618021ddd0b1187674843259a50f94825c4b30a16f50590856f43c623f7123a287b32b34b0c010f24877742c461e29325282ce4c54a59850b7a82c84114215bd061182be4132a56a90a828538c2a661d7d0ea258a96e94a54210e7187cb42a661f8d053a5d2967ee208e30f96592962c460c510ec887b32b14b1fff0efa873d4b30a156d05e6825c4173a1f9d04f687ca410d61d730b0d8294c3ea645250f8a934943bba44c120e282b342b7a16d10b6c832829a4b1fff0e9785f0c3e8673d8a292c26543bba155d20e291f142b7971258600879243bba16530fff858243c12084134e487c6c1936169b3fa48574c11360a9b0f4d8256c15b60abb04038541c150e1ec70f938599c3df60c870524826543ce215290f149171418fe1ced041f91f142b7a17830a9c875f42efa1532a3e2c7d6477817bc585299d7142b2617eb040d875cc11e6161b2fa285bac3ea608b30b915d71614a617e32be487d4a8b8b16dd1c28821b4998a1f4d3b625c71614a608a306518564a838b1ddd1fb88223414fa0c7d16ff5db168d8a3f710bc1822328d8b1ddd0ade879d42b06088ca562c597c39da0b9ea962c253c39da1f8ea162c79fc39da163eae62c787c39da17eea662d93143dc61d4316ff593167ee2474528629521411f21e30a462c30fc39da0a7ea862c77743a862dff0bbe830e2be8b0a530f358586c3a7a1f530ee19cf628e8b16c31b2e5ed162ca61eb329a25ad16180215fb15e082feaa68b0c010b299e11418920adb0f6d8226c3d361f1b05c38591c3ab60bfb0ac38571c10821fd50b4a856cc3cda156d0ae682c8439ea46450f4e85b728c8b1fff0b11827fc2bfe0c970abb87d3c2e3e175f0e97820fc2bf230710f6b878c43a620b910b665e11618021e490fff8582410821f1b3fa48226c8f0a0adb0f63821b4149215290b6e826fa8f0b0c010b299661411360adb0afd831243faa16090ad9821041936099b3fa482a6c2b361e470fc389272b30b0c010f8d82e1c2c8e08410ae68582412d97e858eee8244cbd7252850ade5da162f8e082706138226c3d360b9b056d85f6c3b364f28a942c558cf8f21f92a142c300410826ac932dc5b2163c2a0bc4a642c2a2ce90b17730bf955216180216230f668261c3b0e089b0acd87c6c118e1dc70420937042db95f05bf1c9bc167e0a0c013c02856042ce20a49056d85b6c3db615db044d82a6c3d360b9b052d8231c2f8e17a7051d8799c3ab60bfb0ac38571c174e1fd5210c928143c9216530469901e42c2616952c54928a41652159d3502968163da21e30b502c588c3d994a058eee8594c2ba61d9d0f94896b4980a54050ade530162ac62c110a9955016b952091325148e272f00b16533d3c9ffe411a640790b09987a43ce27338bffcdd5e4e9f2165335fc89b043c121e9b05638571c10ce2b9cb5fcd1be4bdf21d9d2efc54fe64f221ddcb1fcc21042dba7df9988887c6abbf359f90b0488444130643790b6e8566c2d8e1d5cacfcc3004108249f98f8d8766c11360b9b055d87a9c93715ef98b299b2e42ba609710bd39d124149146f98b29879c414920adb0b6d8226c1536167b0bd3855ec3a0a15d305b182512e9f30c010b298312415b61edb0aed8226c3d360b9b0f8d82e1c2c8e08c70bd38571c174e08410ae9876742dba1d5d048994de43f261d630ae654de6122616f504b650de61802099b04dd8210439b20938babcc77742b7a70b90be387f1c104e0c270ece8226c15361e9b05cd82b6c3d8e0cc70bed8766c149254690624519e6426209cabd3cc7774167a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20411e2085cac115677510f4d875cc11e615c30bed8586c2dd60bc9044a968b4698a082eb60ec5edca9514c1d8f2482abc3cde3c410f4d85f6c17f60bc9044a87f5417ca5519054e928e2ffdb0a53049e8228c19461d5305a98565c3eee0a3d0aa9858fc132617eb040d875cc11e615730645823ac181616eb22f69a7b43bad45ed8bfc883843f861722b4f6d45b4d47149ed84008294c2f6e40ed049e854f411460ca3055182d4c2b2e163f0f3f90b14132617eb0ff58306c3ae617730a79855cc3b560cab28768775ca2da08bf059a828b4141a090d0fe085904130150ed8bfc9a1a45d1540edbed68593c3bf27b6cb7b6c294c2f260b9338c08218c8edb0be31a825edb610020a53050f9b9b4f56a6359061a828d43ebe0b9f04af828342e560cab0eb9853cc2c360c1b0bc982e4c17a63aeaa8b6c333475a2565119d6898c4c9516e6d8400830043c92506d044d82b6c14920c490f58830242c120bc90bed87a6c2d3608410ab89a1b4186a163505cf8597c3d5e1ced3e6c5a1b6c6b21ddf3836c73b4157d506d8f248776c3c7668ad05e457eb618021e4906048582417921ddb0bed8226c3d360adb0b4d8292410821eb10ab891962fb5b1e550b52832942c9e0a1f040087924b95a0c35051a858d43ebe170105cf8597c3d5e156f0e768f10440820a0d0f4d9dd442fb6153b0ae182f24d15a08a9044a8257cb45a38630417572b63c92532d0f4d85f6c2a760bc934569ead4f5121ddeb456c30043bba0c090f2e83124d7520adb044d8581c170e16470553857342cda0a03259682c8413e94b2d8ab48bf84c519532d860085a6c3db60a4906249e4b4f56a16090f04821042ae20caebc96dea24ba31592d8efa9b0b2d25b1e49056699724675a56510f4d85a6c3db6232b3ca08256c6ac626d0b316c29dc916a534905c9568b616b20c3914e087a6c17760a7b05fd873e45ce21fd4b616dcc6475a21e9b0b4d87d6c39b61edb05038241c160e0a4906249bf34a799402d8b918c414e7b15fcd8bb68ae2adf9b0c010f24875c4f382084105e487c843bb6170d044d824b44ffd53cd8600879248b9a71cd0420853c43fe20bc91c1882114403545cdb8e6830043bba08410f9090ad2e39b0c010ac085b044b46170d0afa830243c1259291d638a28acd9b1f530bf18564af59b16530bce8f1aad59b36d504d652b362a3e1e1f043985db48cb142cdafa68594af99b1e490b2993d34c71a748d05e48776c17b6083b044d82a6c173615fb0f638331c14ce1fd52fa6c5a54a51a34caa7a6c79243bba16530b119193414d20c69043498534d71a16dd0f638271c11360a9b0f8d876ec10f61d270a7d8972c167214f9060a85be4180608d30611585363bba16530b1187f54a6d215fb04698226c3b765780a326c30043c92162305e48776c17b61fdb044d82a6c2b360abb0afd8751c3d8e165b0a6d831ec3df60cc7059385eec1672578d0fea87c542d2a17090a90924648f8a0c22abc6c594c11aa648d353a887b42db96b8da346992344b9636410ea358e362ca60b7132c69e704831a1e9b0499873ec1829658d8f2482f243bb60bdb044d82a6c11f61ec706639ba32831b1e4905349c124f3816e8d8b2982dc4182a08d30b4e8ba728d1b1653049999234182a1f4705cd82beaa51b6a290b2958a36112a0892a146c2a54f4421fd5324685b72991b0ac30b9f5d236a6d2169d20745923690521652a246c230c14a61f53299082f7485aa162ea846c594c3c6609330b965fc3686f215bcaf86c79243d9217c904399fdd2ae1b1e49049485ca43a520a490b6d87b6c15361e9b051d8571c74d61f28ae86c7d34ec1a17c70fe38209c184e089b054d87a6c17360adb0afd8751c3d8e0cc70bed8766c1492712906245d836b7ea0adb0b6d87b6c13b615db25148226c15361e9b0acd82e6c118e17a7051d8301c17f615c70b8382e9ce01a1fd53e7a859c4bfe9700d8f248594c2e520815113685b72bfeb1e490b29854a4125216dd2c5485accfd0a5ca8adfac79243bba0a490624859c42a52097104949e9e42b7a1e8324fa8226c100e15070f53879d482720852a4fac30042ca61f1b0eed8231cb25208410b9087c84b5ea16dd0eae826cc2d6652b8ad7ac271c2b8e0a9b0f4d8301c160e1e7504465f3d618021ddd0b29823543d6615d3289c856f4a7f20a030f418758c2c66088d389c87ca281eb0b630ae95fdd63c9216533b5a82354125217290ef282054ad320a49056d85b6c3db609db0aed8226c15361e9b0acd82e6c14b6087b05c385f1c2f4e0a3b06038311c114e15c704dd82e9c2ba61d33233a877d47e0a731935f4599d6119a0b30a33ac7ffc94ea3a6b04df5a9d6d8420c00a53ac77347e0a165335f485b74129a16b304d9986d4a36a7ab50efc820042c920c5f3fda87c0411020ac90acb9ea24182d7fb5bcda8287ca76a0ccd2dda8593c2f6e5b090eef5eed62d4a4dd8addac54f43cfe0a6f0b5291102a76b0c01361082efc2c9e34690bdb96c24185e0bdf0ad785a94489579b58aa785f7c2a3e1f7f053b952a2a36b5cc10eee586d6ca7277e4a0dac3004199a1e31053a856043da176b5af829bc14816a72b51f825ead6956a17df0e7687efa956b08ed18d15cad6d96a0a4904b8942d2856b0c8d0b86859f43ce96cb5856d87b6c11361e9b04638571cb95258a90f4e942d2916b08770bb6829daa16b0abf0bb685afa816b08ad3b429b794d8aa16090f049f0d4946a1fd5050a8fc142ca666350b38829242db61edb054d87a6c14760c470ae39b8d4926a1d9d0f4e8574c3d667834a49ac30043e5216dd0660831b42f5a0b2d3c1a5b8d62ca66cd53e2a87acc2ba566358b299ed14beca15d30ece94792946b0bfb35a287a6c2ce21edb05245f0d6130e1587044d87a6c3e361ddb0f6d964a414917835983587d34d3aa16530b118574cbeca1d9d0b388292415b616db0f6d8276c11360a9b0f4d8566c2cf60a3b04938229c3cce15c70b83874143e5216dd0fc88eab410da41c504e187b8c2a6569d58b298234c2d2a) (ReplayFast.packedGroup 6 0xb38bde1c5d5c159a179eb5e1c594cbb721fd5040a8574c2f4e424304335770ef3861fd50f248594c102a17291daa5170e522215dcbce1c594c2bf61ffb044d82e6c2f4e0bc70ae9876742bb95ec39e5093b0add870ac1042053b0e858654c12b61d16f4127166c38eaa8fa246b3a1722ad61c73cc6be16ac3860087644e3321e310b8c8dfaa85871ea72f949330ab9871ebb3c215b30e3f620a2ca661c30043bba16530f538769c1136159b0b7d85f1c2f4e09bb0ae9824e42a7208150fea82654ee8717590fac926f2ce871fb105769ed0e145a17891575876aa96870aed055f5cd0e41860b56a9a1ca3ac2ca563438b82878128687674119d65f50e3c9217db053d82f24152a1cd10b7c5950e3d4e0ba7044d82e6c3e361ddb0aed93ca2a2876de51b005850e13e20958a0a1d02a413221e30af21dda0c152a235aa721c5d0cd70576438b2985f6c10761e9b05cd8814414ce40f4a521c581429ad7243844885f42a4871ddb0bed9090e11361e9b32215710e3e9a4802b621c74dc2ade39b10eb75510eb0860a48b221c2aec3d4e78438413994e2b08769a90f245a10ee0861e48a421c5db4d2317043bce0825c4179160438b058e60c15e61dc304f585c8a9f071ff90b028595aaf070801060c8286455357b83a99c9f20c18916b83864585a2c3ae608f30e75855acef817d838400820c42fa21dc10fa85d60e3ff2162eaac1c53a43d116583848a82f128b071e9b0b4d8b3aab3071f150f125a60e2cc61592a4c1c79242d3a16dd0f2e82f2412e2570d3a525ba0e3db60b072b015da0e3c9216530bed8571c10ce0bc91b2685b7295071e4915ea8e1443cba1d9d05e45f20e3c9208091e189a922990709b505465d20e165a17ad04245920e18021ddd0b4d87aec160e08270ade8968c2b060c8d057a8780c10821ec10f1c5dc0e2fae7b03358191c0e2aaa73fcbd81c262412aa1d88b581c742c2e161f0b0eb9823cc29e61e6b0b75832ac7c794d038f249fbf42ca555038b0297c34a2d94503860087924945245c931e487a6c18920a490bed825c43ae26e0385e487fc410817603857a82102ac077dfd05248312412e26fccad01df3f418a56a038f248594c2fb615c704338e14413ba169d0f4e9bbf298077dfd24015d00e14a61fff04d687ab42e660a5cac01c7f8c2aea09aca401c7924778626c326fe8292418921e9b0bed8571c70a209dd0a94829a417917bfd8a7a873d42b7a17b504205cff62eaa381d0b0d8c1e4b5017dfd8600853842bc20840a6fec209c2b4e7afcaafec79242ca617c704138226c3d361ec70bed8219c70a209dd3f7ec5674133a6efd922882f229dfb1f610f7082102adfb2bed10fe59bf62d921db110825ebf63bba7cfd22e48314c191a0a8d050182df42b797cfd9cfe87772b9fb0b930bc987f8c5c9974fd8a8a87ea2a9fb15bd0ab18574a89fb16490bf7856dc182e16c8a47ec200410e61d030f8192c8498fa537d051a858d417ee165f04af87abc2ade16630ef88304cd59a1d92a9bec2004ccfa497d3d3e8586439ee154f064782a3c2cc61df106098764cd2fb31313624525f62a1e0c6f05bf82bbc29d216630fd8877c418261d931aea85622ccfb094f053f9e9f63a7a1e6b04b582dac3ae6177305798742c2fd60bcb0e799e1f298fb647d0507853b43f7d647d8bb685bb42c1d787d840085924ff7a67bd0f98822c43a6e50490ae25fef63a2e0b1704f38579c2cc657bd86098764acf7b4bbd050787dbc3f7e1df12ade52ef610024dbd0a748ddc4ab7a178910019b6f62f620980a6dec9cc4a9021ef6aadec53a46ee20b88a2dec30043bba14d9046c926f6e95215bcb8dec777411320c993f86506f615e61cf31bb857af63c9275c11d6887a6c2d361edb0524831248f82633d300c98af44b9646c0b15ec79242ca60bc90eed82f6c11360a9b0f638331c13ba0c6d0b5987572d17b592d3b1e8253475a21e9b0b4d87b6c14920c49399e8792411aa0c69369e82f24169a1d4d1c188577ae67b1e493e9e98cf63faa3563162d5f4f6f28239310eef5b4f63c9208d5063482f243bb63831044d8256c4656493d8fab8553411ad513d8b24873ac15d61d730bb98322c2b163c6cbb1ec21cc93da6c3d251e87a3c2fde5c3d0a8f528f62c9e569d211e877e4e7b9423d85cf823b412bd5c3d847695a72d87b0c010f248594ced0a6de53fa49da7415b61edb044d87a6c3bb61e3b0b238559c2b0e15c71d6882f2418121e5d10e585b742ad2169d3a2e8574ae7bb0c010f249a57417921ddb05ed85f6c3fb6083b044d82a6c3d36159b05cd8256c15b60abb0afd8261c3d8e14db063d87bec198e169b0bdd8299c14920c493b4e875c4dd3a7e9d13608210490d21521306e945b4153a23630b6e85774a51a1fd53e908777c11da0b17053b99d72c1bb1ddf047682c5c14ee1d3f2aae91d74c71a1fd4b3aec888c125d475d8b298588caaba1fd53cae87f943c6215d30f6688d8c13ba222304d987be4125d555da166826543a66448cbcaec7f543b720c38b4aec30042ca679c10f4d854ec2b0e15c704338759c75a24f9d3a4682354bf3a76853fa4830243cba769d0ab485b7415b6169d044d8574c2c8e745db42e9588411a20c310420875c4c0b9685d8eee82c4c3b6608030ab6581763bba15bd063a9e842bf3b1ddf37cec23b42d7d4f9d8600877742ca60a9d2e8e9063481d255190b6e831243fca1e330f2e82b6c2db609db044d82a6c2b360b870be382cec188e09bb0ee6874b4a11a16c10fda99082fd3b163f047687dfadd3b0c3f047682dfaed3b3721060055a76ffda4d1d324e51a7610020a53061a828d413de1f5f05cf82834eea2172b0655875cc29e6161b060d895aac93b080105298777cb63a0c35051a827bc3ebe0a0d0b95832ac3ae614f30b0d8306c2f260b930efc8a5aceea15b1d850f92c72d63b528d0fea52c763bf26c1cb98ec586c6b8e1d73047785facded95d1daa8c82f9481d14d1d8f2a85a94194a4c1d0eef820043c920a53360e830d4146a1f5f0f57855bc141a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8912e39826029ae708010b248a3f4442221b52739875cc3b16161b140882bac2dd6177304798562c13e67272a739c20042c9216f304c5873ac50221e1b0bb982e2ce4e74c730be885c4411221d612e39c5b24178274fca639c59242ba20b510ea885b2490e616e50438858a290e7080104c08d20c3ac16073bfd98294a80e74bb32fd95fece97662a38afd9c294ca9a21ff2a7d9c209c8aa577b3843d831ec11360a9b0f6382f6c3f4e4722a5d9c5c8c3b8636fca9d9c246c3a3608f3057987dcc3d1649b2a6d9c55ac16d608f3057985a2c39e649b2acd9c20c43fa249b3840085924112217111b61506ce100216490ab582dac11e60af30b45873cc2d9231a104c056ace3bee1d0f057b8203c3e9a48b2b159c79ac2ad60b6b0eb9823cc15e61d0b0b45873cc802544b3841887f441122171118e1522ceb1a67bd2b859c30043bba1edb065d87aec104e15a72e619d524189215bd062987fe42efa1e390b90858943db153338fff9c4cc3fd2098f0fa78233c3d9e0c4f0e7b82a0c3f1e1f4d0b0e8204410ca4a32b899dc8cc8d021fff0bc7877bc2ebe08df0b6f87e7c17ee0a83043282e7c3e9a08112519d50ccf7a572338fff91a04d866175ea119c5a6c2a8e2ceb048e5b0ce17ee0a8326c95d0ce2baa543385ea8d8042f4e08672c19c226c3d36150736c95c0ce3bba16530bb18758c53397fd38583937f2bfa70a9d0f5a85774151a3f6d0ae359f4e2cba1e5d3e915ef4e3e9a55fd29299a34c3d360b0734a958f4e3bba165305c38591c2f8e17a70ae6856f4ca461e6d0ab18d9b2b3a7165306298214c3ac6226ca8e9c79242ca6165d0f2e8574c17921d6316ff5db4e59ba08010b24879ac2ad61d73047987fccb9a6168b041887f4457fa0980ae69c7fccb8456cd3854e9170c98c574d3854e87ad43a5964d38b29859cc18e615d2ac69d794cd1a7169b15c287a6c2fb6086726818e142fea70a530e7585bac3ae608f30b0d8206ccd9947538f5a8f18c92915b538fd29510ad6a71ceb057585bac3dd61d730bb9823cc29e60c8b0ae58206c2c5678c90ac95154e3bba5e533e8c9a54e18021ddd054683234136a15b53f29dd80c2b795e53bac983002dca70c8b1a2d875cc4f35565384d287bb45bf14653befe87d342d361e9b29295294e3c9217db25d15494e2fb615c704339ec8c70a15c53860087924cf260b9f2bc99a48c94c65db9292187a6c18920a490ead85d1c2b8e7c29214287fc42a427d2905e455e4e15067b92b3c9c2b348686692cbdc9d828cf3455b9384d282a0c8d394b938b298571c10ce34cab1c9c970487271e9b3ec9c2c1cdb255d93a77e83002db2759a3100d5364e2c3a0b9ebac9c73843bc20840b2c9c75cc3fe64348bcc9d4d0c75a1599385f48c60c980549938f638571c11361e9b0eed9fa4e3db65212af49c20042c921fd1041887c44192236c2a349c2b3429ad7a938f8d85a6c3b36089b0f4d82e6c3d4e086706139f3f4c7920c5338919948cabc564938eed85f6c1076089b0f4d82e6c3d4e082705339318a81270adb041d9484abe27172b0455832ac3ae608f30a79879ac2dd60c1b0e9e8a5a42e457313938e8d802a627178b06158af7a862717f90f309dc0aba270c1d056e87b1c2b8e1dc73289c226c3d36159b0f8d87b6c16b6774105245444e18021e490598874c411a2152105e4878a43f11561386009dd0c3bb9461385fe82492f4271743218c5684e2c4614f90b7c87d6418455213860e9c28ac427279504ad5084e3d761e270fc1828e2d8270b35048685cac19561d730a79855cc19161f0b3af15204e3c9216530eb282d943fa9401385c496f8c2f115fe386008792418920a493e149548acfc71e3110a898ee2f7c70b592cc156f8e100216490ad882ec44ad153e38b4e8758c3e5943e384138f284b4455de3b491927e4a4864362baf1db38c171155e38f2485f6c17760a7b05fd85d1c158e15c70b9395b8cddc67ee385e482a54f4416ee38f2487b242fca6b1cab71c594cbc8616dd046985a54af86179ca571c5a6c4e3a6962a971c20042c9215f111545f38e2b0e1ecd35015b38e100216490bc4876c456fa2568a271c20042ff2726310f09bd8ca8c67e630486878342e6a5f63851082602dec717551c0e8586c3a361d73057987fcc2e561e8b04188783419221f11134850d8ebb721e9b0ba38571c18021e4916759298cbe1a0c493e149b80ad2c71f1b0ecd8226c17361ea706139318afcc7466310da8322ce962168abb31c2a843fa156638f538309ce7454663a75187f42f4c71e490b2982a74dc454a638f0e94ce2e4c708c3052987dcc5b067bd104798770cf6114c63840e8f2849a455463852985caceea21d730f358586c90c71743046197382a0c75f0d345e5818e18021e4931d185a543faa17e505e487344f44215690f189050c2b722170a5d1d5464179173a39e509748aa74715610bc458e8e3c9216530ae988d6c3fca0a95356182f22ab47165d0b4a8784c3b6579a3af869d8f2b3471ddd324185e0c3efa0a8ca8d1c7a6c75a21ec9341194d0abd4708c3302187d4a9d471ff306058582c3ae608f30579879ac62796aa3bd589dd442e461e0d0b7585bf477597ca3852982694c9461d3d0a7e8770cb64564a3852982f74177a1fc305998564a914760a304735c28ed0860a48a851c2994900560a3af86964b281471e9b0b4d92c8abe470c0104339ca043d361ee10fb08c9e28e4715dd3d91d340c13b95b238fa982f4c2b254b23860082d8415c20840b191c5c8c3e8628e0be91d4d0c17915d2384299948c18a54d2384299c48c18a5552384b89b80aca471ddd0b298784c122654fcb491c5a6c59d663b8b891c77742ca617630eb1856f42c2615d2b711c5b743cba165d05e48574c74d61d631b185688e3bba08270ad38214c18a6091311505088e2be26dbcbe11cd5ec66b55c238a748b682d84716490f35855ac3ae608f3061585a2c7d1222c4b411c79244d864dfd0f4d82fec158e15c71c28827742e52165d358e55f0e2fca1fd4b3e1da9d42fca) (ReplayFast.packedGroup 6 0x48db3d5a9dc6c2fd60c1b0eb9853cc2ae61e6b065592b6c6c0272db3d099736a95b772810b175cb6e2c5e52dbb7cd920047d367f6b28a05736e2bbe0bb70517874fc55ba72811af88d804101e08653cd15236e3bea6f5b3fad8d804eab6093ebfadd7c8cc1d6092eb7adc5d0c118648430b5f55d6e2ca60c4915ea82b6c3db6165d044d87a6c2ba61ddb254150d6e10ca7b92beadc30043bba0a8d3dfe83232eab71e8d22ad87cdcaf35455bad2d9a56c2cca579ab4addf96c82b64eab35b5886d49fd5415b8eab95e6afcb7579b0b02879242ca61d6505b2877dc10ca2f5136c95696eba16725b0b0f9a34ae4b7579b0b329416c123e16ed384d9b94c6bc63e890fe79154cde361ff90be38755c1136095b1f4d5416e153a15dd0f638226c2f8e4752b7cdcfa6c433e6741131855e6e3bf2659b0eea82f543daa1ff90b029742cba56172f0aeb87a5c16ee08cf064f8237c2ffe469ab2cddf86c193e17ff2ccdd4a6c3baa0bd50f6a87fe42c0a5d0b2e9585cbc2bae1e9705bb8233c11be469b9508886c4442221b514a19ca6e6ee24eaaa94dc76fcfc35629b9508886c44422489aae4dc2e442b223900a64dc30042d361ebb0583824e4191a0a8d0450947629137377138355c26e2dda771aa84dc27742bba159d05e482a54ead56f1b8b7691c6cee3717932b8dc7e8c18c66918a38dc5fac1036711b0eb9823cc2f621db10ab98302c638637710fe85b46ea6920b930bf58286ce2361d730579855cc111652e32ade5c46e2fd62105308dc75cc2ae63770bf0dc79242ca6721b0a8e87474b4365d0b056e85754ef555a1b8bea82754ef561cdcb90dd086c13aa532b19d05086ef1d61ddcbe0dc2fa410ca0c48b60dc2cfc197e1f3f051787fe410ca54333dc95606e3b1e174f05678573c149e0af7044796eac10ca1ff932c053fae3bba7ceb0b4f8767c183e1df70fe7821943ff25aeb062482924d3d61f1b0ecd8226c17360abb0a838309c8f8a15bd0bc19320ad3d77eeb0e8f983ac123e1d7135d595922fdd70c013b4e878242c12091f04b7821042ae26a6b0b5756bae15b609db044d8566c3e3617c70b839154af9d74ceb0f7f935ac3c1d4ceb8eee943ac3a1e170f04079e3aeb75669ab0f4d8560c2f0629d4a875c5efc9ad560ebafe685db4aad57f6b8ace85772bed716490b649f60c162257d10bde82ad28ed71e4904ee829a45d456b6b864585a2c3d161d73047982bcc39d6156b0e8d981ca9ad71dbf24b55d5ae3cd216f8aab5d4d24172617eb3cb5c75cc3cd6161b3039525aebcd60b3f0517821943ff27e6baa199828abcd71e490b2982194ba56151d0e8e854bc15ba1ff93bd55a9ae2cc6526b35a99fd4aa4d70a530b918330c3e867bc53ae2832cc62d26982aa35c7a6cb755646ba25994ecc9b661d730e75981ca90d71f4d2bd55c1ae2c921fd11cd0875442d9241b318d091a045e8977aba1c98571aaf5768d32dd587a6c160e4fb2add5c219ce1556bab8600877742a0e17070f838226c2b360b9b0f8d85f1c13b615bb0420831242e427d19049c5a6aef7a668d31b0085e9c10ce089b0f4d8541c104e6952a755c7ce4ed570c010eee9bdcc154242f32855878d4126a081704db82fbc16be1cdf04ef8217c2fee1f4d05f4992ae2e1a150705838226c3d3617a73855cd804a4a550abaf15886d4865609d50eea82fa43fae1e0f0efb8743c2e1e0af704078539c67421f4d2995c776cb06617daa195c7edc2a2e6d2aae95da34ca1e56d2b843998d2c2baa0bd50f39829ccbc56512b271585a0c7ac23fc2a895c7fcc43621d730f3591a02bc57168b25b9888429c574bd90400859243bba1dbf27a59a32c2fa20b510ea885b2490e616e50620879042c8275cb147e98c8c39d62d4b289e875cc18f20a790b3c85c742ed60cc30fa18df943a7a402d047e8778c2bfa1f9d04ba82b743d8e15c7044d87a6c2f8e0b07064685c342cfa17bf0ade5d72e18020a530a8187c0c8d021e6b04b5855ac3ae6177304798262c16960c2b0b8d8246c2c520cc30f5c85c74460a1f53053c87d543d260ab30fce82b743d8e15c7044d87a6c3e361ebb058382104191a08a1049c5a32e100216490ae885c44112248730b6485f042a2a474aa7a5c594c3b1e174f0ae79baa28e975b4b055c8e3aab697468104b585dcc11961e230bbc58d2e9a1615030b4191a043cd6096b0ab582dac3ae61773047982bcc3fe6098b05a5830ac171608cb0b458246c39e65d0b25ec9192c3b7e738aa325c59243bba0a530b29826f413a60cbf0b879522cbfa608650be8825fc16a21d51263985b2490e6171d0f8e828a4188215dd0fa987b1c2b8e1d15044d87a6c3eaa1f1b0eed87b6c4d8216a5065296d4c195d738bad59830043bba798b0f0c824643b1e0a4f2929821943d361ebb0f1c5e62e100216492a4585f4416a21d510b64921cc2dca0c410f208590496921629053c85c743eaa15dd0b92832943d8e15c7044d87a6c3e3617c7058389b04d2a60b6eaa45c20041802164924d985c441122537304c085b243f3a15c10be08545413ba09790f638571c1172089b0f4d87d543e361edb058385c9410820a490b6082a32ba171e4930858594a9a171e490b298a3f47ac2221110d88ff0cc6461ceb0eb99c82cc217151d0e8e85d3c15fe1eff059f85b743e9a1ec70ae38226c3d361f1b0be397dcae41708010bb58586c50220aeb0bb98562c18d6680b24d985c44130217c106618bf7ad01708010b248777414a616530fff85f4416a21d5125ec85b2490e617c90b72831043c82164116a58330c2c520c790b3c829e43ea61d430fa185c74113a402d0b99874f42bba0bcd0afe87b1c138e15c704ba8226c15361e9b04438216c180e1687058382944191a170d0b3e879d42c9a09430b4650bce108609970bbb8333c153e14df0e7f82ffc2a1e173f05f487d34d1a608652879d50cca4a655fd0f4d97dce160e4552b7b9cd1a49ee7477314a1893748d0221b0a3b9c23a4436a2ddd35b9c5a2c96e708f30ab591a02a6e708010b2485f442e22))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x164906318c2a46ab220051344896649c2f17b13b0bc76c44ad156178f248594c3e36169b34698226c3d36080705438251c3d8e16670bed8321c10ce091d217385674133a0bc90ae9822a43a6615bf2cf38755497ce17930bf58286c16461d7305798245c2ae60c8b044596a04ebc54be78b248294c3f460c630fa98586c3a361d7305798742c498a1e8b2d408245c2d9159e7852996b9c2f260b930fd18318c3ea609170bdb8586c61521d730b7e880142e561fcd0b0656b9e2c9217eb0eb98245c2f6e0c8b337e50b9e3c9216530f6e879742cba168d05e48574c51da08151fb8859d2d1cf6c2728739c39e134a0c0ea873d259c127a153d0f918565c3eee09cf0b7f85ffc3cfe71c505878cd6c2fd60a1b108285a6c3ae60af30f4d855cc1916088b04338fa241712360129719a80c2bda1f7ea4b3c200414a6164f3533830d4146a083d0b0687cac195617730a79877ac18366b110bc95a99e181e1ddd0b299de9cb54e16bd0b218790c1286154305bb859fc66b60ac30f8d85a6c3e7e089b0f4d82a74150e164d05c8877e4fa863f550b975de9e3c9216530a8e874743e2e1e770ba7873fc2b92087f0fd78cd6c158617a50f8d8326c11360a9b0f638536c2ef60add0f6e857b439aa157f05849589cbd4d7ea7a97182e22bd4f0b931d719889c2bc614ef0afc82c9416b2152ead53c56fc1586652731538245cde4d62a78400859242e621f31061b823dc10ee7b0319ad8742c111668d30eb982bcc2bda0a1b053b85e4c17260be32a205bc9e3bf217bf33938793c66b56727b46991c9eb64e62273a9356c9e2fd60a1b1082875cc15e6157306458222c7d120b8929719d49e157e15ed0b5f5949e2a7e0bb70527832fc2c2e335b0b4d87a6c10ce36013501857b43a7e1df931139589e2fd60a1b1082875cc15e6157306458222ca5c62998b113c5e4c17261fe305de8c2a2d84f16a533e382b0c3bf273c6b213c294ca68e62b30bc98baec10c61f5311df8246c3a361d73047982bcc3a161f730f459004acf8f093d0a9e8565c3eee71c529a382c3ae78f164f1a349cb1c66b61f1b044d87b1cd38e080f05db87e7c2c2e6b4729a392b1ad38f51c70eaf8237cf18d51c78f248594c3b7e78c70a8e874743e2e1e77043f8783c15ba53470af69bdb42afd4ac7aeec85e4ae58f0ae7061b85e3c15ee53470bc98298c615235591002896644d125be2bc63c5a6c3d3617bf2dd58317c122e0c0f055f857b42d7e17b739a353d1e3ada1eed26208743c2e1e1e0f057b9f08ad68f55470ff09be1ae68f6f6d29a3c5fac14362e1b0eb982bcc16d21573044593802aa8f154d22a35951e3fc2084ea2a3c7f843bbd794785298d71c518e1649052985fac10360a1b0eb9823cc15e60c8b06658772c1456088b1f448230c3ea609150bf187d5439ca16c90b7885624c6860bc4a623c30049f0e1ddcaa23c2edc2a9a15b6a223cc9fc10c60ae50bc985fac3fd6081b0eb985dcc11e60c8b1abf5be1ec88215dea7c3c24645a69778784008fa243f622cdf2700856243c823282a5c3c2d343a9a15dea9c3c5394cbb2091512765f61e8436417b178e5b61e14a6161b1e589cf62ab0f7e7b33c95961e122e4687285a9dc6c2fd60c1b385d875cc29e61573065585edc7e0a2b9125ec8777ca1da14d6a343c7ffc137e5a87840085924f6f60aa12f7d93c1c3e620cb10e80922d4cc5a0a770bf58306cbf9a53490eb9853cc2e46152b05d5879ac195609ad11be873f43ee94f07aa039701cee366e530bf58206c18360a1b385d875cc11e614f30579879ac2dd60cab044585c8cc3c24607270385f843b6e0a170bcf8213c2bbe1fef0fef828fc3c7e68d325915381e3fc217df0ffb9981e7d1256fca303d67ec3f2e0bd70bab8295c3aae16d70aeb87d5cb1a608d6ae03dead42eda647d0bf082b5aa80f78073d5a82044c8f978078b248294cee36571b372985fac3fd6081b060d8d78ce17621b50eb985dcc11e614f30ab982fcc12561dab06358302c14560cab0fe8820c4a1da5f6b04a4876a463861f5506198f1f2b3f717170bb385db470166e53050b9b46cfdf708110a7357bee3ad217e90bea82fa498fa771b372985fac10360c1b050d875cc11e614f30579879ac2dd60cab044585c8cb50261e1375d91dece1f61767238d8539ae1f755bb0f4d85a6c9ef61757052b9794c3ead4f7ba38d85fdc15ee5e530ffb51deed6f61676bdbdc545c3f6e737ab5bdc7e5cda361fd6b9bdd59ec6bc6709b3b8d998b4f56a176d0e76991f43a9e155f0bbf855fc11fe1d1f05f4905ec15ae617b856193aaa82f71605245d5f9ee2baa360119d683124aa8217a6ab3dc297c3c9e4c7b253d85db43ff2092ea53dddc6c2fd6081b0eb9823cc3cd6161b0b75981ca98f756bb0eb485fa42faa09d505f4931f4ee366e530bf58206c18360a1b0eb9823cc29e60af30ab9879ac2dd60cab044585c8cb5026ebb2add87a6cdb7671bb2d1d9a0eccfb56dbb847f82f5cda36170eaaddc79242ca617db0ae38ce842a3a1d1d0e6e5c6ee8376471b3f5d82b5a83771d0f3ec95faeeda3615d73ec95baee3a3e1d57368d877daad77161f0bdf9976cd9761e770b6b855fc2eda380b37299e84c3fbe6d1b3e755b2eee7b66d3b259d9e2ec176e70bb33165e2eeae7616ed323e922ee10ca7e6ab85dc294c2fd6081b0eb9823cc3cd6161b0b759218c2e45573bb7299e84c11ae1d3f368d9b06c101d4b3bbd5a9dc6cf42608d705db874fc772615deb69dd6eacd1a66b6b0f4d87b6c84367ab53b8d85fac10360c1b0eb9823cc29e615730f3585bac195617230ae19ef6c2f6e4a3b2d1dc5f7cd7b20ad6a51dda0eccfb6435b0e6a85b542baa1e7305398d8043f4e0a67054d82e6c18f6083b281d5a0eeda361f571af88ab72a0770c01052483124f3523cab3d948210411520c4116f959f6e3fee380b042b5ef6e185e1e370b2b8e02c125d73db85bb8575c2efe176d37298e02cda360a3f0e879e84ca1d565dbbced876fcb3b579dbb075855fab3b725c10f4d85a6c160e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f2ebc57c55cc39e61d73057985fac16d6179333408e6e2fe5f1ebf050f950bc176615d505ea829cc3ce6792f05508587c8a5e632f052f90cbac65f1dbf2b1750cbe3c9217a7053388b5411360b9b04ad820ecacad452f856793d2af25f17b73497564be12e21f28b497c587ca25d492f864c8f86c2a71512f852f978bc159e6e2f27a5578be9c5e6e2f85f09ed3a9c5f1dbf3517958be2f7e3600b317c3004189279a92d17c5c843db16a2f8bd38299c45aa4adb044d82e6c7eaa095b056d820eca2260c0eaa17db33c15426acf37e787cdc3b1e0bef0b02821cc7d4635f10efb82194e69d6fcf852f876fc18021ddd2ae787864123215cf045e82af4b7561e9b0f5d8789c2c461605132e858e418ca1f82aae7c5efcd1a65bab2afe87a6c3d76160506009c55ca5b67ccf0ace856444c6208410e9887484e9ae0873175c9953c181d6acfa59b95fda959f4b2327945cb3e2c0a0c650fea8ed6c9ead7ccf85988eb54e2ad6ccf8549821ccd69e161f3c678297c919d78cfa59b8743c2c0a624ea467c793c2c0a7b4f37a785774153a17b723a75bd3e3d8e1dc7044d8566c16b67bd6a3a7de95c181d7b4f8b7085d84ff2d6b4f8f848587cfa9d734fa409857ec17f665130bfd5f53e3b7e160529278297cb49e0be132a7c30043bba16231e6087a6c2d361edb0f5d8789cd49e173d065e87e0c10ca7c1b049c854e41492172137615693e2b9e4c46b527dc55c10ca159d28b65493ec632624f8f2785efc181e0a5f0400877743c3a0c1d0bf682afc17c208651f5185afc2f6e091736db85fac18361d730a79879ac1956498f06208564413020b310eba8256c2ab61d5b0b068226c15361e9b0f9a8221c2f8e16870f5d874f42d1a08fd17d8856f2931f5b0f268782d74133a5f0f0e9882cc4e7ae178d044d82b6c157608fb0afd98a3cb4ae3e9b0b1787d0c5e7d628f86008792439a208d10b34821a410821fd50fc48326c96020845054d82c146c9647b7045d87b64168a3dacaf87c792412b64b41044d823543bb673d7187182f22b61f0b9105988256c2ab6089b054d8221c180e16870b4697fda9a1f0c010f248594c841e73d7044d8256c11f615fb0f6382cc43dba1e6905e482f6c2fb60a9b0f4d8331c2d361d5d29468210411a61fd50e90854846c964b00a107c30043c921d312d1b8256c2ab61d5b044d82a6c3d361f1b0eed85d6c3db6084105e4853c43fe21f88affbc77742b3a0b913fab8a3b2afef0aa1048b96fdc3c3a0c0eadfbd7cdc10e653f70edf95bdaa7ef08010b2485cc43e620cb105a485f5c183a17ed043b829dcd5ee17eb0ff5875cc2ee60bab0535879ac3b5658033a01874f417ea3dd4ab7bc793c2f7e0a5f0b0f87edc85ed6af7852985e4c17265cfd0fd191db285ef1ebf0b0298c64e9ee0c1d06075d3de157e0c0f0bf685afc47d61f43213b858bc95b67b811e7f87a6c3db657771d11873cc6ab224fcabbbc592414a66db7043285fac3fd6081b2a54875cc2ee608f30bfa87fd418960bab0535879ac2ed6161b0ed5828ac3a7a1fe3353b8794c3ba61fa33da08239443be15ad0e7888b7c3f1216c90f5887c742c596a7784008294c3ea624ff3ddb92eda84ef2e233adb9b6dc10ca17eb1af1875cc2fea1e6b0bb58586c5e7e1d3d147082aec3d761fe30afe8330c11361e9b043c85e9c2b8e4bb6a3dbc219454e17bb7848a857f42f821658a5dbc294c2ca624ff0fa99cf643f3a1d3322a05b6de75c66f6d16d65d6de2c920a532c5b85fac3fd6081b1af1875cc2ee608f30ffa8322c18961f4b0f358586c16361dab0515874f451c25cb70a8a874542c2a16c90fa98b6b418e267b0ae5bc59246f7225050abc8cf5415520859236b87d52b16f0a5305c985e4c2cc61fa31ed68204c2fc6270aaf9bc57dca6260c1d0bf6875cc10e61e1f0a8f879ac567e5cfca59bc287c2c9e15bf048b82efcf46d7d378bd8822d4145a7b431402856aaaa6f08010b24821cce38a2e590bf58286c420a1d730579855cc1916088b1f4482e24a5c61f7f0af69385c3cfd7a37b1eb8777ab46f1e490e988256c16b6089b0acd8776c3c7608c70bd385fec3b8e1edd2c1b82f24a51a2d8cac1bc792412d20a6916365c0de18021e490b2987c6c3bb61e3b0bd39cf5c10820bc90ae9824246fc17bd78e9882cc4d7af159105c89cf5e18026e410f2458f5efdae1da1053085edc18be080104c09575e2ae61f730e79875cc11e60af30bf58246c16d6381d1aac89bc2fdaf0ac30bdb8317c10e67717043991c9acdaf0a1b1cb851b5e2c920a530491830cc19720b790fa98f0ac17520ab32e6bc7bf42ab16cd785ac9335e3e2a0924ba6bc3194f15154d785ea8d804c4261530bc6bc2284191958d79faa822bad1af1ceb0b75875cc11e60c8b0b859981afeaf16750abe85932deaf775717ff53d5e18ca7db8bbabc5a1caeaf36e10aee59d5e2f6221052eab98d5ab6af0a9d0ff687ad4165a3a791c2858d5e2f260c631002874f2baaf1e6b0ab5875cc11e61d0b0b458bfe28aaf0b07282d5e55e7eaa0c2eacabcfbec6af6335b296d5c55e3c9215dd11bc87b1c3b8e089b0acd8776c16b656578e9882cc411a229c8bd2bddc5c157d5a578f2487c6c2d36089b0f4d82a1c2fb60c8705e4856742d1a28ecba2bc5a6c3d7608272a608f284ac260938b42bc55cc3ee61d7304798742c2d166606bfcbc2a4c9e8e68e705e69ce5c3e2e1e7705a78757c39fe16ff3acb8783ae72f6597042187a5c16ee08cf046f85ffc3a1e7597856182694de2d6597b8738317c2c9e0801254b8565c3eee71c5058785fac143621050eb982bcc2f621db10ab98322c111635a1348b82602952f0a5306079e25ca92e0a430b4b875dc2e7e154d33619b04aa92f0ac305db8585cde2d78978f4699c5c66b6169b0f4d8219c9e2e1d97047b82ffcde2f1df93b8b53c5e6c025616bb8bc2004e62e1648b38bc20042c920ae7061b8333c3bf27317a48b85e4c2fd60a1b1082875cc15e617b10ed8855cc1916088b04c085b24d22f3e891f8e5245e1002) (ReplayFast.packedGroup 6 0x9510f7c8570c2e4677513de890ca479158101b5ff8dc73fc039e015f00c7a6c2d3657fecf00c2fec2b8e385104eea38063c9216533cc98eb442b66356af300d1ffc3fee0b4d1b8e8ac8cabfa77b32dd585bdc3d3615a729ff9b34c79421ff905508283c18a608532331991a412a215c35a0087bdc3e4a09f70f8a82d643df1b4018eee87d8c2b7a16030b0987be4763a08d50ace8966bb00308010b2482d34fcc6307127519ac0c777a083104a48c6843f9258490410826043ea2748505b953ffe177e346933ff55ffebca67d92b3ffd57fc181d47ff98c19794ca7fd5bff8ea097d8ad7ff55fd2df7922cae7ff21b52f4954ffeebfe1e9b3fe998ee43fee1ff9183885bdaebff5bab1b8e557feb5fe14d72aeb8ddc2f3ff381d1f51567fe3d360b0704139fbfcc9065bef0bda82a32fdff0c010b4d87aec160e08272cd182104b7de78d70f1c56bfe3bf24afeb57fc204c729d4aff84008300414a67edf3edf828041882527f0bab821cc7eaa3ea333ab8f6242cae1cd7350187a6c2d361f7b04209f5fc7d120c8b0b4587a2c3ae608f30579857ac2fd6156b0e8d85e4c6d6a1f5333408d36afaff64270bc482e243cae09b10e78985fc19161d730af585fac2f2636b505de881e2c2ff16490f2494b8c2d920ad7045485bc412ae1f15056c82c942e264f8311b69770c1791527f8a749b1fac4ff16490b6482c443ea21dd0b63fc20042c9208731faa8f6242f120b890aa0826c4d77e1d73064585b243d521dd104058302c2ee608f30ef58206c2f2636b50fa1881e2d77f16490ff9877443d521f51264285b22fb7f080122df85d5c29d271bf04398fd54957d45bfad9f853a4e37e0873194a9aafae37f08010f35855ac16d65d570eb9823cc15e61ff30e8585a2c39e60b89315f82602d57f0801255fcfa8c13023d892e5f58afe2c920af1276f85b22b97f178905c482bc413e2642736ef9c2fc3ae61ff30f0593b7c14e170bf8b248294c19161fcb0b64820a49dbe0c0b0505823cc29e6081b0b158bbaab67f08010529821cc7eaa3ea30b2b826042b823d89289f8fa241916168b0f45875cc11e60af30bf5855ac3a363f46a89fc3004c84e178905c48795c3d621cf10af882bc413e20ad704ab8d5ec3e2a08410b2493e0c11320b59201f879ac2ad61d73047985fac2d16179305c985b24174615e30ed882c94772a1cd6a01fc7774dbbe1cd7350187a6c3d761f7b0413828e4164a5bef05fe8578c3eae293f05c982b0c3b7a37f90e9e5b77ecbbe088b16c482bcccdad65df8b2485e2417121db1057885b2419161d7313829077e4d121d3cbf6fdbb7c29ad5edfadd58bc72ddbf14e93d6f53b7e100216490fe4826c444ca1dd0bd6fd697c14be62df18389a67ceabe1ddeb16fda67ceabe31fd22af875cc2ae60c8b0f358586c703a6d5f206f97d7c8026170b286fc23cc181644b2a06fdb184d60675e2afafc77742b5e15df2afe96eac79421e9b0ad38214c18a66cd30fb182f7c2b7a09130bef9a35cc0e56d5f852997a8cbd25755f8f249794ca3467d92a2afc20042c921ff30e85820c43fa2178905c487f242a8208210f5489f829cbf1d0b0b85875cc11e60c8b060597a4ab4bf779f3e2f9d60a94bf1ceb04f5875cc15e6160b22595f17e18021ddd18389817c3c6a09350bcf87f64161a719f0583875343d365bab042f5817ebf3e68d33fcfd794c3bbd5f9fb4cf9794c970e719ebbcfdd60c60e2639f38cf87534970e085f1361937f43d36799eb1cfd6eac3d360b0722cf9b67e18021ddd0f1a824d42e1a179ea2cfd37f43bbd799fadd58bc74e33d699f8ecd8850c6e05719f90d88a50aa33f09d127b78793c8d3d7e9f8bf58286c3ae60af30ee58222c8bde4848a34fc59249e3e0cc90b5b875dc3eee15b705669b27c2fae17e120bd5b27e3e124703324f85c94bedd649f8b0287f84bede65c90f4d85a6c3d760b0704138b37cb7de1519340f832329e3f0c010eee82efcac3e1e35049a96c7ef786179f0b0287f8461d9531f8f2485f842e1a30ed0a838741c160e17070f6a8281411360a9b0f4d8566c3bb617a7042d8756c2b8e385104ed82774149215291d0e5587e89de17250f6a9afbc159a4a1eb50fc769413ed4a1f8ff0830043bba65c90f4d85a6c3d760b07041396fbca83f0a8d06469a07c3d821f7d3f295a07e18026fef0b1c822841081601f9d718304cd2f97fef84008790445056fef8eee96fbc151a0c8d0b1c85ed43c0615bcadf7df4643bb96bef8bf7830fc10e659ef0432876942f4a1ff70eb7856bcf3de74ef0efc9e51a8bdf08850ac45e7be2bf24446acf7c2a8483de0c2f0afc82f847eaa1ff6a0f7c21943b4a17a50ffb875bc2b5e642729a3875547d12179337b69e51cdca616630bef8577c129a5956ae77c7dcc7222666ea677dfdbc2fdd74ef86178577c100a676ea277dfdbc3bbd78ef8b4d87a6cf3263ad10b4a89daaa1df6a030f4d85a6cdd057f6f856697dbe2c0a1fe131c953dbe3bea0bbf3db755dbe199a5baab3b7c3334d1a652dabdb7c56fcfcde3f04b5b7d4d1cacde17931f4482ef44d1230a8beb7daa8ceba27348b6b7c7a6c9adf169b3ab7c7aec104e616eb2b7c566c18cd456fb26987f52f2df1e490af485ba41791496f8ead85f6c10ce63a2b0b7c24e4ac261538bf37c5fa49cde0ccd318c539be8cde6318bb37c7c544bd9566f9af89909accdf78af0529519be3d1a6caf0b9287edc2c3e706eb937c77743e360c9b0ecd8226c15360b9b055d825ec2ef60c272437856f429b24613049c521be925e1ddcb837c76fc2f7e6eaf05ea825cc14e61e73052f830043c9216533ad78574c10ce1e9b0b4d90ebc122215112a6b50ebe9b5e0be119ad8269415ed4dafa29790cbaeb5f1e490b29854743a3a08970ba7826942d4a0ca50f0782f84ba2637b50bf68f6b2dd5f1ebf387387c242a2e0a930b528329414be0be10f279540c17c227deb157d51ac788142af8b618b7faf95f0c010a90890c2d95f09170a8b87edc895d54af853282122c95f0c65329c512be3bf2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb161f0b08203c3e9a4552f0b0f3e049175a161842787fdcdbca79a92da99484c3ade15af05ef87c94cb0d8e61e3d088783ecc344e339319c2ec6ee24f4b052f8303c18020a4906249610d14c2201b2df782b04c3518a61bdda856bbe4c3519f496087c24177e89c1052f8793d98c18261b2c0a7803f8c3084f275582044b0359c61842f8204558c31f4d325573187874215bf0efcb8184e631d461e7c0a5186e4c6a8610baa8e0742c361d1b0eb982bcc3fe61e8b2f496a18614a6a98148c0886d3e0c308650408a4183a0c34eab61e064186bbc65062f030c535c100287a104d0821842f6e09810ab987dcc39e61d73047982bcc39d6091b05b58287c703a6072e3d0d4224d51187a18bdb8287d17424ea33f31a9a84436a646b041862e862eaa381d0b0d8246c3ae608f30fb9b46838743b9c16e5082a8468d2ada10561b9a8411adada1f0d0825542aaaa1a142d0bf28459d6a9813469820442bbd85a1dac0b46843ae61e6b0b0dbf2849d46a2a13ba8bc686f56275d10e9e746863fe6172b515078687fd42a1a196759a34c15860bb6ff50ff28410e608654150a170459d6169b1abd87a6cd40608112d4382f7bcd4368d3167569a8610020c8b054585a2c3ae61773047985cac39d61d2b0ab58783446fa17230e7e8288411e9a2a18486a6b043c1982a1b4cf8b3abf9432ceb3469928e3b94308654fe0a7c842e6e089f0aabb52843d1a4a38ea50c207cb7561e9b0f6d82c1c14920c490f58a2285a142087360509156c2fdd88a1854e9a10c758e15dce850c32942d4a1e6f1e2082abb81431e1f232c8e02c3ce25fad0a8f67c87a842b721061fbdc84af36173efb90c7a349919b7218bdb8535dd2420ac3799069c86bd7a08d512cd61c862ae61f730e79875cc11e60af30e758246c16d66072f990e4c842bbe50a3661064c86abfa5bab0f4d87b6c2e761ebb0ad38292410e6599b62909418c3ff20c2f1af19dc6c958e0bdf05b8856bb8a433ca106298214ddd8270b30fb1ad883d2431ddd04aa8555413b29621260182b0c2bbe55fd2dd58f2843d362e43385987b6c2e7615a7059e8292410a6eec15b10c584cec865b52cb10d418d14421ff9065285a94185e6c430ad793dcc78821e9b3501b8883144350ef2e95b3085530259ff7110c571c70a209dd0b8e87e74eb061fb9055f858bc43624d72e610d3aacd8358c218ad7875bcc55e15deea10cd1a4e6a217b70eeeadf04a0c688210561832942d4a08d704ab98abc3cad882198389138dc0421e9b2dd5b0f03c0431edb0524831243ff261210b52855c43b9d9fc18f2487c6c5d462b85044d829a4cbc9b7c1e9e082b0c11ae55fd2dd58f2843d362e43385987b6c2e7615a729fc82925dd82085305228b8c3a78344e31cd8a0f04bbc6c3c18ffc828bb078355fd2dd587a6c3db6173b0f5d8569c1492eec12da98776c1076089b05cd87b1c14ce4d80c2e0c21cce6c1f9c1b6589f5bb738309f91c38821953c0278ef0f4da47031383094d2f6f87a6c2d36a1c0c8e0cb3acc7725062d0e0c535c169abec0c0e0c5e7c10226d9edf60c219414be1e4f43607bb0618021ddd2e6183014794270b3042982cf42c061e390560826630d83bac13efe8777b75831ddf6d60d74ac5e399ac18400820c4b7fe1fd0e560c302c2d1659b2f960c5fac1036d2c18eb99437b25830a53642085c95a98208a305a987ddc3bae0b0f0bd2829bc10e6179333e39846c2fd5d4c18400bbd0417f217f90eaa82d54172a15570bcb8215c13ae1da50bd28255c3caeb3812e778b37cacde64273ff782f042f8215893f4f85a142f25ef41f72082534bdbe1e9b0b4d82c1c104e0c0f0400859242b7ed3410b9887cc419920c370b5b85e5d460215b70ea69154c176dd341cca08555c2eae0a570439ad5043b4a17a504ab8795c7d46794735b78235c8aa61f56daa0c2a843b4a17a504ab8795c7d4679471af88235c84361f56cca0c53a43a9a0b4d5f2082a846ee26d9f0fb9823cc123679ff60a0c563c2fde4553040f6f906143e08734f20cfa8d1881ee419a34ab9074c8217370aab857dc29d2d641d840830acc236f480d320f1105f8821757052b8215c10e63ea337298fa243b4a17a504ab8795d6f0279472b3782a8411aea4410fab7f106181e14e96a20ad1048abe1d730ab9a3106c84eb781118b6d1067d463770ea20ef6046ee2239d1c0e691063e9a421ae220c20042c9217310f9885e5c2fae47035420c53a58601c841f580825351f0217b71a348287c177e14d70bfca7e04181dff81852987d54122a74c0cfc0cddc43cc2726367c0d2f643bbd8f818efcb0e03ef0336410afd6de061002164959c085e24171209f10b7882604136216c90645875cc2fd60b930bc98204c6e6db381844582bcc14360b93357f85e4b870317b71a3482efd3b01bd819c0e8f9a48abd9d81cf40825542aaa0c0f05528287df301b5818ab9873cc3ae60af30b95873ac16d63e3cfcc0c535db002e980ecc0c213c3e9a0a4ef4c0f06043bbda98185299c98d7d021d730ff997a4d23031e8b27218230c7151c181a5ec9c98ccb26be8186458586cdabd9e81d7408535bdd031ff96e406ba06181e14e9754087d34143e455f0eb9855cc19161e6b0b0daaa04703a2811206f8777bd5030a1f49406aa062dd609eb047982bcc2e16160b5c4064a068abe1d730ab98322c2c36381d36af824fbb9031ea70ed38226c2b3617c704dd985bbe9030c2b0515858ac3ae608f30a79855cc2e160a0b5c40c2e25e6021788cc40d157c3ae61e6b0b0d8e07494be6072d840c592414a609651e11782063bba1653380685accb1521d5d0a998244c175a158d0ade874b42f8eb701844d8211bae031653054e8758caa3216dd2c549294c2ba609b3046a99f0bd6031e4f050fb8c03960308270ad39680be6030801041887f442a822264f180c5eddfa01a30185a690c4b860309a51ec485623fa034fff0f2a825542aaa09a5042b82c3c2a1e17f7730092c8502021ff705a68dc74564677b30b7b87c543ff20b592d8482a848cc6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6318561a7f443a7dfa318b4e85d74a2d208d50ab47a8c77ca22cdd0f35855ac16d61d73047982bcc3fe6168b0e79af0c304631e8d054ebdf43786321e139ff770c6fcde15d6ce18c594d1862b43104c7abf43186316530ef7abf43686394310b0fb224328631e490b2982a85bfa216650fb287cdc153e159f0e8f82a0c11dab0313f378755b606339b121109f98c3f9e096f04a89d9bc59d67381063d77f479fa21652cfe8c2a0c11daff10d7e8f22459fa315d347e8d160c10cdf7d1d0e88540dcfa20a83756879f462a2e1dbf052f82a0d4ba29bd12e8587f7b37a3bed1060b87fbc173e15b70b1f830fc2fde1f8f5ba887d5c10ca53330f35855ac3ae608f30ff985a2c436a95d167c08e145eea2af50cae8c2a8523a1e5d1bf7185b734ba3084f6cc082044bfa5f9d18f35855ac16d61d73047982bcc3fe6168b0e79886d443c291d18fe8936cc1061a1d1848b87afc2a2e161f4b686fb463e9a15dd0f638571c11361e9b0f8d85f1c160e7dfd23a965b4618021ddd4fa8a8345d5a292d10f1a824d538c2179ef568c77742ca61ea30ad1878fce9a61f4d76a864b47f9a2c2d104e7b734385a3dcd15868858fbf9a31fe9546887e3bb9a30c010eeeb4344186e158f0bc78760417020abd0427b66043d6a38510f4d8241dd1a20a570afa94c7bd1a309d17e306a3463e9a46531c2887a6c8aadb0d1a329a9103a1a308650eef87d34a1dda0d18eee8594c2c860943051f87d34dead9f518edf8593d1ea1af51b4698b3ac49458f51862faed43eea31e9b44506dd46199a576f75a887a6ce2ae1edb0f6aa22841491bb518bdfa6d43b6a3b70105bd66d46df3aff10f5a8c333496467df90aee62d462fded4610fab6cd4673aa16dce9a8c79242ca608d30b4e92e4c3cba0bc9040a964bbbaa31eed3db767546fe92769cf6a8d5d5c188dad518f2487c6c2d36089b0f4d8256c2fb61d31780882cc38aa31f1b188891dabf2a31ff90a976e546736a7980eca8c7ffc107e0c7f0ef6875fb92a31e490b2987ffc2a3a1d1d0a7f85b5c3fbe0acd056e605463bba162366706f94728c2726310f067946169a8e510432b39463dda0c0ec728c7bb429ae64412a818303b2ca3168b10dab2b034ca3a89164489ead30ca31e490bed82eec14f60bfb0ba38571c2e4e428d05e47c9463e5e33e11788749463beaa850c928c25342f6ed460d128c30043bba169b0f6d8281c120e0b070413b2c048b920a4906249f3f508a208410f908223416fa1e74c228c30043bba15810b6082234140615f4d428c77e55b22e051210da814410ca5f6f178e781461586eb90d028c79251f221e9b0bed8571c10ce3601350182774cfa64c7cc7c8c30043bba169b05838209cb7de7d5b064682a3498fa1db505da9f94b3723377179607ae471722f3912bcd822fb1723579b040f7ce46af36173f05dba8e44a536093ed1c8c7b54ba565f6f0ffc8235c145e8721394d93dcb5b23094d056687d35d522a991251c82b0c11ae173f05db822fc3ff20c056a30a7e04ed560a2ed4c8c2efc2b7e469325ec85edc143e946174488ddc5e0c20c0ec0c8ccf54b9ae1578df48d5b0c2a71de918f5d8209c40365bef2b6173a463c9217db05fd8571c10ce1fd51d358239417921f550454879742e2a1d3325c97aa462baa0bd51b0085e9c3f4e086705338226c15361e9b05cd82b6c157608bb0b4d8209c107615bf251c82efda922093eda48d3aac145dd491f44891a4c2f6ed4612df78ddc5f123616f049c8303d3bc20a48f448c287ce4c5a8918aea9450b912315d51b0085e9c10ce0a67044d87a6c17364092e048c5a6ce6269fc0ff88fc98417661cd50b6a8575417aa360104b9829cc3ce62f250bd387e9c10ce0a67044d82a6c3d360b9b056d82aec2a0e1f27045d85dec2d360827041db0044129ac81104e885fe4169a1d4d65089b67c2f6e15bf0f27b1444194a16a504d2950cd18421ff6e288c2efd62220a1f1f518ddc5b5821ff736f29e6a4a4265b534f086c44782823d891f51ad8443e126de53cd49484cb6a67d874f08da6643ade0bdf0ad79abdce63a5386db08c7775b5821ff73cab853a56f020b893ab7875bc39e20b5905928a26c1871ca118550a88443c9e7f9ed908c2004ceae098138df9b77b44230c010eee878d4126a15350b5b857bc29be1edf0f9e85e7d0382085f058685fdc2fb209a50a748f624c84e178904d787ac4b6ae0ae30ea27204793c2dee158087c0463c525740d808e404466b614d6c808d50cc29ae4f6f0eef7004614a6ede104518328c3aa60b530fbb8273c3dbe0a3d0aa98264c2fd6081b0eb9823cc2ae60c8b04758302c2dd68be10eeb93dbcfede163ec5f0c5fe4436a45ed7960858fc15423771058796fbc1492616f049ca77865042662ef6f0c5eddb3c1ade1dac08269429d256534cf0b46842f7a17230eb997c4c3cd661e0fcf0c5c643e327f0cecf0cd1a553c199e184d28ddc55501a9e18efcbc78393c30c0150f087773e3c30c010eeeae38549c2bee150f0c78d4126a175727b796c7b7dc3aee16f70c295c9ede654727a56bb878dc20aa12f29a9b84f6dee6e116758215bcdc309a57ce069b8666b61f56e370f4b843e126de52da99484d95c24f6f5970a858395c31e570e6b85a94cb0db2e185669561ba5c382e1042b93dbc3fee0acd2a1960b86134a3ea356708d7c4eba2688939a46b38719c21ddee670c77f418458ce1a349950cbe9c30acd100d96fbc127256130b2b693862b1e15ef0aab93dbc99ddb8e184e8bfd842b1e15ef5870857dc29d209a56b206c38659d60a4936f296d4ca426d0a10f5892b33fec39d614a30bed8414be976165b0b51856ec2fc61057b6dd86bca62ceb0ffb65d8629d209a51f519157d5502796afdb0c297d7ac2265d55b0877d562c1ab61d0b0b2d869d467e635ac0a9a84436ad1a15150875cceea21e6b0b0dbc6837ac314e904d2a62033ac30aa17b308297d92c237710ab982dcc3ee61cf33de88a8443ae61773047982bcc2fd614eb048d82dacf945c961c730a85844cba) (ReplayFast.packedGroup 6 0x41b4eb24c784c2cba1f930b6ead8c43c5a75a905368242413e99a498b118775c2ff21e610a74bc9443ff2c2490f0987b35ae021f92e124c79242ca615d353189c0cc9726099d0fc987975c1020bc8fa24c294c2ca6085306298244c3c261d1305d1b0e25bf120aa30b518567c3baefaf159f89c0cc2ba617f90587879fc16c61e610a7482bb5c5e20a6eefc4f3e25f5e2b3f173c48303b9f130a9f0eab9204c2ff21ff91e2e87f3bcf13165338198574c16c6a3890adf8b3742ad60b6b047982bcc2d161cf31f448d7c55c1217f93b6968e269686ff10e1c4c30042ca616052409bebc4e74615d319ad85f1c16c61e330ab1858cc11361fd53db4874ec15760995049c854e4c0c608f904cc823043c6189898b4d87b6c3d7608270ad3877e410021ddd4b048540cb446085306298244c3a260ba30ade87d8d65120c350b1a87adc3bde0b9f0b2f855bc3d5e1f2549f8acfc416ae0bf70f30853a4ce85b2898529a5224154616a305a98565c29ee159f0b1f879fc14de93f159f88775c161e1e610a7482bb5c5e194898529afc242ea616970bbb82a7c187e0a7f0577831bc3e4a93f159f88275c2a1e1e610a7482bb43f62178922afb4b042e15bf0986008792556120ab10b5887d9c116e1db7063b82cdc2a6e54af166e87c943fae0b6b057687ec415e65ac32eab6ac262c920a530eef8b3743cd6156b0eb582dac3ae608f30a7982bcc3fe609cb0ad585a2c13561cf304e6a64242cca1e650ab28787c3cde0aaf59f887c942bee1fb10ac266427c2120aa1060682035621235f14c046c42613ce1d173661a6023c21381091448a4fc416cd8109ef04a602459d60c0eef04cfa2527e2d6095704c255c3cae1cd7045282bb4c565d609ec788fcc32c1309175ff882a8564121fef05cf858fc187e17ef0edba4fc5bb621f574fc087fdb6413dc090f5b827bc3bde0adf49f8b1ec5bb62355d05fb770276812d4090a7b8567dfe2243e36ed8b5fc36813177773f875027081208b73257a80253f024a42c204f60243cc293f10a6b76027201298099e50a4fc58f62085304899c2cc10ae37dd0b7b640262ccaddb10afb6802618021e490558829243fadbff18fdb8317dcfe29bf10acf858fdfe2243e359f8b5fc63cfe0aed058779fc6153e0c3f7f8890f8d67e20a7f05768543b37e3cbf10b0fa2fc5fe21cbf1c9f8a2d4317e3d3f10607acfc659d6ddb0e9f8c2bb547e193f199ad85814ca71a3f1a1f182afb87e32ceb0b4d8d5ec3d3608671b009a80cf569adf1f858a9945fe218df1a2e0824e3ebe3a8517f886d7c62ae6341b05b9657c62f8e082706138226c3d360b9b04ad85f6c3b362f2af4f8c200429d255bd211185e23e3e317f90a74ae203a3e3c1f1052497f8d08e255e2e0f8c2b6d06e209daff78c5fa4feddbef18ef88898bbde30c01049087423dde31ddb0bed820ec11361e9b05cd87a9c104e0a672e9169bc7a4a2ff10e378c79ac6836096afd78c7c6c3b36089b05cd9598bd5e30a836ea86abc63cd60b6b0eb982bcc39e6d1a0e978c21cc1506ade0f178c2a943f62455f3e9b85e2449621d7305858c70c2ee61ce50ae585613e9e31ef10fd46d3c694be6073203987f44a7660830e278c73e412a215c335b08fcc3b1e349b30418663c63c9216532addb43c53c0188f18fe7854bcab765baae878c54742bb990f19e50b7203c1e33c5d67c0683c7f3c21ddce078f7dc48d0272631bb8aa603bee31e6b0ab582dac3ae608f3057987fcc2d161cf365b865dc63f2a16550aaa8e0744886091b0e8d823cc15e61f730f45b2dc66ee25e92c5b8c30043bba1e35049a82d7c39be085f563085e7b06e3089b0acd85f1c13768870ceb8c7c6c3b36089b05cd82aec184e8870dab8c79243bba165364b88790c2a861f3f0fa69326c3d3617db053d8571ca135c9718f248594dace214d3065f87d3499361e9b0bed82eec14f615c70b9382ce42bba09dd0ace82f24152a1e692d09759c79f02fa70cb38d1a043cd6156b2f15944ad64e1fa71aa19bf80374e3099535e1769c63ff26b730b1791a04a2561e6b0ab5ac9c63ae608f306158246d04e2fc710faa609c674720a52fe38c59242dca16c905a885ae42fa1ac7185298794c3f4657bd0b8a6d1c63c920ae904f482f23c8e30a530a728e8e43ea98471bb42a21c4157609bb044d8566c3e3609db3b94621c63bba47c5153f854e3a0e30c2b0b15875cc29e61e6b0b0d87bacc0e5bfb1864585a2c3d161d73047982bcc39d6156b0e8d91a04c0e597b19410968bbcf630bbf0f5fa1ec38f631ff93a2b61ec71b62c3b104b9a8ec5fe221ff92531927e4a4860c49052482afcb2520b6d0b5f68ec7f3a22cdce1d8c2a0dfe22a6510ffc9418bbb63edb13b428f283db636de53b429950cba458db1848bbd6c62c3e1dbf6f98b2244150689b104329264ca0c60ad564d8a08c58c62a9b185618313b936316055358626c614ca49935f586c6c62ae69650e8d8c2b6c2bb6089b05cd85f1c2f4e0ba726916fac695c664933f4987a6c17f617470433b82c4ed3a82312ff185815a161a6b18ffc9b794ed0a9d513fa482b6c2db61edb044d82a6c3d361f9b052d8776c14760c0706238229c3cce15873501a98c418021e490eee8594c153a16dd0f2e85974179216d10ae9825c4efca389d24c185eb43b5a08410ade87364194188b1854eadd43e16308650b029418ba163649373189fa4bc1630adb0aed8226c173617c705d39318bbe6391315798a3f446c01af318432becc54e618f31a591b54c41936169b1abd859759261a731967582f85cc62169afd98c2a7459d61f1b0b4d8226c3d361ec70b6e879742cba1e490b2985f6c2c760867292982f242ba6097169a88763459d61f1b044d82b6c108e7482ea98c594c96461f1b0b4d8d5ec11361e9b0b18830ec2fb6086769a88574b92630a9b0f4d828c412762fe15b18644c73c62087305618313d04620bd50539879cd38619e31fb1882ecc17aa0a730f39ad0c3ec63823163186d8c63c9217db0ae3acd43cc631e9b5318c588cf9c5)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7198eb687fb417da161d1ec48fa8db6321f67590c87f5bb63308010b24b4464142216110f0882b9c17ce1fe704738745c162ef219357baafa42fd6081b04ea8ce843ae608f30eed85f6c3e960c0b044d87a6c3ba20abb0b4d8209c154291e92df7985bc2bce09390f73856642c2a3d80e88cec8643bee17f7057b9e6052bd26af70bf5875cc2c36f21952f48275467421ddb0bed87f6c11361e9b0acd82aec2d36082748f49794cb7de09f70a9c9c6f4a70e1ef6f90cc77558431b2198400956f46ee2b21147749aa03843309174e0c853a42c9ea1e979f4670662c92164f62f4bfc4572a2f5e9357b88fac2fd6081b10da875cc11e6d019058d828ac44fad9e905f185f0c3a2a1f555df482acba0330a537f888587572a2f5e9357b88fac2fd6081b0eb9823cc2c360a2b12768794c3e86164915bf87fe42dee1d1536c387d5577d3085d12dc76fa66c0208670f4da47a357d39de9048bb77a5e7d308011ec48fa8dfe2255bd1bb8ac8458bd23efb477485f7bbbd3b6e90fc7677a6122e8de8f6f4c77c4cb05ade98b2994aa523d18de98b27a87a3ebd395e90b0e85fb42fbd95e98ffb82fb42c1da5e98fdba17a38bd30b4d42e0617a76dd2164f58f4bfc43b3d30a530ffb85fb4736a17df357b953442fd5b1e98eefb47a62c3a0c0ec8f4c5a6cbca6de90d0f4c2005fe223d891f51956f43fda0bed1bb8ac8443f7e8ee98af89b1fc1301b6e98b27b6ba3add316530f8d85a6c11361e9b0afd8219c6c0231aaed74c317c122e9ce905a6afec50e4217b741746cba63d2e0b776e1882d357f6287214174c86d443c2aaf15a78773a69ede1796ce74d3dbc29adece9a119a33a359d308110b0e9418b19d31ddd0b4d87b6c3d761f7b04138f9d551d2be9105048236417fa2a71153c87e2351d31ddd0b4d87aec104e3e755f48856f411b22640d074c540c1506bf690b0e8777b7ed3f36904088b3ac2b6e0c1705cf858fc187e17ef0b4d91a043d361e6b0ab582dad3c021d73047982bcc129a1ff30b45873cdb4d1f369f1b482534177e0c5f5ab478da618029e01604887a6c3db60cbb0f5d8209c9ade7c1b0524824e57d2297b0dab4e99a572d2c5690faba95a68d26fa70e2b4ffbc43bbd85698bf7bfbc42aadb96984e885fe42b7e46810f35855ac3ae608f30b7987fcc2d16fe695f3485fbcf7a64a38ff34f19a41001be69eb34856dc185e21b50561a59c4194a16a567c0a3083acd37bd3056182edd6921a669dd348777b8cd316010a80875845121ba698561ad5c3b4d30aa105f087d5c2ff221b54694629a61506706d7f886c9a61506ff110f76873b439ae0a0f05f0ab7c3f8d38db106076f1a63cba15097d1885b73d8d317b744c487a6c18b61e5b0ead85f6c2a760bbb053d873ec13f60bfb0ac385d1c158e15c70a9385c9c10ce09670eb3b07243d4e09a70ed382e9c11360a9b0acd82e6c3e3608db0f9d8581c170e16470be38289c16760c4704dd8576dea5215030fdb879242ca6b3a90b328759416ca0be77c946cea767e20a1f6d948245dd9520b9f0b1f830fddb521f570bfcb3aa3db530ccd19ada43c4a982be9138dea83c5335216dd6cd4ad8c42d3a1e9d060a945a3b35315cd54d4666a63cba165d6aa46a6a62ca6175d68d48574c3c26d9c8e8d4c30043c921653046987674126676830fea831a42cd267e30460b24a39d53162304e887b343d1ae0f10617a43c584520c010f248594c2b9aaf290ae9826742dba1e5d05e48e9ac3faa1f156f78af2a43eb25379051c85d041081bca98eee856f4c7a642aef654c2efd915217f90adf8303c3cc214e9062f8b3743cd6156b05b5875cc11e60af30ff985a2c39e6d608e454c77e468d20c5f06078b3743cd6156b0eb9823cc1856168b048d8fa24703a8f290a6b6bca7da9208232ad163ca666b690f12a60afa44e37a162f0ed785dbc29ca1615055287d53b65308010b24827e42c0a1ff9398cb74a4190216110b4b8565c11ce0b671f988b37445621ff2ee94c2efc18be14d71a348b1742c5d8d29af49b3e03ea531e490b298245dd25216650eb282d94196ef9298ef78567c3fde72cf67c47a4a63f6e1df94094724a63bba54c13c54878c43ca21f190ade8244c3c06096cc094c294d7852093d045185a8c2c7eff1159f88f284161e0aed0f3fa88a466b61605774095304f152be910f9785464e37a15990b778585414de08a50a72826148cf22882d114e98c584530a9d0b6e8750ca3a5bc29862fbfc4548520aa159f88f285dd020a1f0eefb90a46be20c0ef214ca8442c5da4299a34830043c921ddd0b298588d77928b5159f88f285a692a6313d3182a750b9216dd0f2e85974a3a60bc90ae985b0c2b1a15bd29f1874b412261f710478876b4108209990e6c828e412061ff905116ef26959e1ddf4ea48792527924b930f2e82f242c0a335b2f6164f261802165304698784c2cba16dd5b1887a743d2a70370ed9856043bba160519ad9e2a47942be9148788300c3db185c98b2982a743ac63c6aece4c79243bba7acd0ae687b24593a1e6d76a485bd410061d09064a876cb83931fb70eef8317c122ed0c90b328227c3d3efaf139d1acfc42f8e1fc70afb8226c1536080704238781c3c8ef4c90f0f82bb5fe221503166e8214c18a61e6b05b58784c3a261d730579879bd87121ff30e85873cc114a15571af8bc7c3e9930c010b29bc3242ba64b930eb185a74b3a651d30fc982e0c175a1d2d0b96856342d820a74f864c784cae52d648e864c594de89215031e5082e0c130617c70fe38309c11360a9b05cd8201c108e1e070f238766d0a92934967c4acfc5a692d6490ae99c0cc9726a6310b4e87e4c175a51d30ac6874b3a693a389060764d2613a20ccd0b028cd6c9ede48133b42b95253a934b4306077b52618021e130b2e829b43cda1f2104fa755263c92ba7105e4795263c9216530b11b85230a931e490b298588c2b3eb3f17f8882c3c15da1e7f4d24833342c0a335b70a4f59242ba6703325c985a743f261e5d28e982eb4179209c30e96925bcc94a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf77946d88b58c2cfe086561f8b9ec3eef30c010eee8588c3c3209190567822f4157a0a4f044782194b7561ff90f4d9084b96f30c010eee8219586f2a379048c82b3c6721a379c6d8a65e386f31cd7052bbd6c3faf3b2e952f46f5e6e626ece8eebcc2d358af21d6d4f3c8e4c39af30a5304b5855ac2ee608f30b8d8246c63921f52e2bcc793c3b7eff1164bca99453ca19979d934859fc39dadc30e4bcc76fdfe22d17905f088d8ba2f3357b25918535bc2f3094d048b85efc3b7e0a1f0f278297d87719e7984e89f9bbdcf3360153289028c10cd8e798f249ed044fd650c105e4659e63d7efa78f33cc2b343e9a16d7607882cfbf4f3ceb904398245da0f21d690a6a8ce842fd20be905ed87f6c1536159b063d85eec3bbe0a83623c820dc2d9e0c570e7b826943dda1e61104d82d643e720b3962789d9bb88f3e879049e87ddc3bae0b0f04d2a4ae3d0f3c8795cdc82fdb90f3346967288303c134a7350e83cc20057b7234697bdc87a042d9e1f8f0541bbee43ddadde8f7dcc73dd6dd21d6d7ad894b13ef731ddf052982a0d6772093d04518328c3eee1dd75ddce36e4132617eb040d8ba2c3ae608f30430ac6c367730c5f51dc826943dda7350d1dcc303d8773a5e90eb6bd6c514d1bdb984e8856fc2c9ed9b9054182efd2b718db98eb687bb4858a8db10587656e7d372b9b905fb82f84a0c61d6d5b746e6e63dda5b92ecdcc58fc173ee9b98eef82a0dd5e27e6f0eb6bf1a564d1d1b98afd82fec11361e9b0f8d85f1c3d76335b5f4877ae62bca7f610feabde0459d5ceb98efaa47a43d360c5b0ead85f6c2c76153b05dd87eec14f60bfb0ba382b1c2b8e086704b38ce8410e6346905dfa52e3257371c50bf5889653721c2b98f24ab2e43faaade9044a82f243b3ac0d8d65cc79242ca61de505f282f2448a2a338ca5cc59243c92165364ec8239411aa15e50ef282f9416720bc90ae9822a412ba1d334d1ca24e546720c5705ab85e5c16ce5e2b0b64abce5fcb20856d79cc26947d1246930400a63c43dba1d6d0ff682fb42e3a1cd7056b876c4c1d646810f3582dac3ae60af30e858262c39e6158910638ff7346730acd7f7887f843a6208d1059887b743fda0bed3246ab6652b32178d064d8766c11360a9b05cd82aec2a0e1e07061396fbc3e1a09390a6c857d31273164f689c8245d8c71d1398400859242d0217310f98944ad02b209a50a74afe643ada16ed0a76a63c410ee0a770fa6af1a4176e0951332c718e7f472fe5906077e8e6134a14e9062fbfe6334730801511c8206414321ce7041b87c3cecde1cd11c658315b4473efd9401ca30e558729c3904d2a50e338730b575a1c820bb58730b675a1c87b9b187317970f1bad0e6159a1fe11bb6650e7087246810ab598c058de18439f01c8595c16b21cf95fd8b41c42b863e890b9187d5439d617150eb987f2bc0730acd0ff0896ac2c5d8039ff2c8215c2dee0acd0ff08bbb3dfb383d97f2c85f5c17ee08e70b24a6f6559d216f73b37afec4bf6609510b64886d4e4859bd98b24a83a48d0216f70f359d9bd7f621d7304a885b24436a1ff3392160f6629d208010b24826956be2c6f1062f91a04122ed9d90b9887cc43c6ec3013b3797ecc3adaa85104a89d98bb3b346811bb8a8265a8c298f0e4ecc79243faaade9050a87c54112a1dd30b9c82f242f921d9d606ca6b65beb21ee70f1b87c3c105edad904d2853a581e20a2f0fa6a23c43fdab71974cc878bbb5b3d2d90b7b66b662cae0b570bcb82d9c18aea2d9042bb4b6759d215037c2ca83a345b309a54a6c8d78ce1361cd70ff6823c42bbaf5f10f9487d343bc21d0d7c2c8594329b30a530f8191a04460a096b0ab59b08c2ee608f323498292c1196171b048d87b743ea61f9d065ca06441565c0d98566bfbc43dba0bed294677d661002ed590a8196fbc122e0c2705cd8766d8eb20c19050c820dc41d5c759edac853a418be17b7402c76d6610020c010b24ab3a42fae0bf72f15944ac436a16c91cd082d442fa21d11052087ca490e6177112057b567f0b28d59062fb45631ab308010b248306414321ce7041b87804160257831f15875cc436a16c90b7987fcc73421d6104d2bf1c46eb5d159fa2caf964122e5e2b10daa05662faefe59d074ab3a37cb39c592f15944ad6cb217d7654c8587541d27b92db2cc2004180216490eee85b24e0d60b51055085f443a220a410f94921cc3ce217710ae08210415221f1b0ecd8203c11360b9b1aa682aec184e8df0ce2cc20042c920a110b08944ac2fa1f45984008592429d217b7402c828442c22512b3b247e1663c921653058c82ee42f721e2905198751412f6157b044d82a6c3e3616bb2f298b4fb00b309a57fcce59c4c535bf99cfccaa103bf332879234067e668d0228790ac46be663e9aa598e7ccc30ac14561d730479855cc2e16e7999bb8ba7c34f330915151c71e663be21615197885623773317db05fd8219d68e2456ed5ccda524f9f9cb998ffc985bb17333e890a768322c3ae617eb0bc982e4c17c61fe31f3d7f66629da37712ade9755c9dbe3afcd6ccc756c2fb60c010f24874c4b9366674caccc74c4d7ae6674d2ccc587d0b31c5998a81a9bc30b33b9990eea9f86b733399992e859086b33330bd53f0d7a6662dda46810f3582dac3ae60af30e85873cc6ee217890bd89c6fb033341bd05b57fa6610e68898df4cc7c6ce8920c490524b154417aaad50c74cc2b742faa1cdcdb4cc7b1c11361f1b2f2979a6618beea990ff4828dc131e0b8f7c4cb22648435ea99852fa2a6355331fe10bab72a66102217d6c54cc587d8531f2998400853b47b123ea32ade8ddc51dd1c2998f27a12643f6ec498de4cc20042c9267570bc49d85c1711cc99864585a2c3ae608f30bf5855ac2f260c6320ef71266122ea898c24cc7eddf13358d30bea956ed31331e9b0b4d9794b5133f5f1644cc7754e43588998b76ad1042dda3ea359086426615861e16f04cc2fa4181da0998eb6858747b123ea3578cac8642e1e14e75b8c6bc6629d221b53cc088fad2bd1) (ReplayFast.packedGroup 6 0xb0a58ef88304c592190a58ba382b1c2b8e08670e9882cc46c02c7250f64874a4a182ade8e792c7aec104e201b049c8226419325c40f392dee04d7029b24e392c7924179208950f34a8ce43fa99b25a6b787a6c3ab617db530262c96159a16050ff0b1665064993258f4d85a6d464b0c01569287773064b0c010eee87f844b821e9b0b4dab4963d760b0704139507bea4b08010ef8b0c042f621fb104c0878142f82601efc92c76dc3eae16054492664963a9af124f492c2044121da9258b789b213924b55bb35016249615269124f892c7db4d0ae4e5f73cc644977b8a0aa167e28287c100208737b1287a04171ed1050fc7bf8043e9aa9b0fb12c2efc2b7ec625062fac713cc4b0a5353cc87d538c4b1df50efc830043bba9c25041a878d4126a1fe70b5bb88955532ff85040885fdbc44b085f0fa6b9a653c0215030f4d82c1c16199c25cfe28245c100216495c1285a042e621f310bcbb2a65fc0209a52ac1b7e6524a1b825cc12b3e05fc0198258a6b8753418be94612340879ac2ad60b6b0eb9823cc15e61ff30b45873cce7fdbfc58a769fa9c2f119fc585669764c43729e00e7e2c30043bba1f810ff48786412320ae7061b8563c2f1e0ccf04e7b441410e6084f0ff08204414ae0af77fc28293db3028a994f008540c3d361ebb051c6f7179b8a178f6882a09841586d980e6e2c593de58acac574e2ac71413de1f5f056f82d5c173e08730541bb015e1620bf6f4e2c27442ff208735362b5b15638bd1050eef747162a0646810a9c879ac2ad671bd0eb9823cc2b5e0c2b048db91c35d8b629b2895978ace0d68199234075b1615be73435cdc82e7b4d8bbac539a182fdcaf260b9edd62f4414187e163f0ffbb6615abf1cac5841ab44142f3df2c58efabe5155e8aa2c50561a2dc3458b8cc54e62b731411ce679305b37731610e6acc4ce62c2d5ccf260bf6d662f5e15de8a9784c662c27442ff20873050f856fc100290c506408565c914646810a8185a0c3cd67bd30eb98585c2de61ff30ea6bf9a3218b0c5f05df82765f4e2094d6fa287ce502b1df45b0bd85bddde8be90528316bd1610e6091753a2a95a418021ddd0f1a824d58089a7458bfc853a5968a08350b5b857bc29be1edf7fc2a2dc3968ba545062fa9bc42a067bd30adf82efc8d021e6b0ab582dac3ae608f3057987fcc2d161cf30bdbbfe146ee20a2f7d3882534e0d5a54584f78227c3d3ec144fca2c7ee5dc8a1de704f7857bc113e1e9f0439a45150ad217f960a2645162bee50630a81a3613828b09a50a74a9bc5610246811158830abdc8b08010b24ae1142d0217310f98822c4119216b70ebb87ddc3a02b385043985f5daf0a09a55378bfbc42a061d03234085e5c9ade1e6b04b585fe429d21e9b0eb985dcd7f320c2b052582f2c105616ed0a7685a4c12b20877053b9b1243a6e1f1567486e11618021ddd77c2820d43c6a09350ff38537c3dbe8b710439a7e15ff0ac0458bab9ef0c61d9ff858bfc8753429d2c0f0cfc2f4e142fedef858adface14177e091773c2a91046e39d7858b41bd7c32f0bfef1042b79e178f0aa785ff788535b8f0b17f90a74bae14129a1d4d52cc824fbd70b0c5f65c26ae163d1aa598e5c2e9104127e977160786ce163e12d385d38285efc3c9e0a5f4cc29418c2a06d985040087a05a20a1f8f3de9aa6c31b0b7bd304ec935bc3d3617db05fd85d1c2b8eb9850439a83a3730b9d7168f87661613b2e904ccc2c7925790a164f4542bba151d0a08ad36f2bb1a4aeb65ebd06048235417924b190eed831b49951ee8584a6a9c84970e493cc742f1ec4a4867b8324fc9298d220a1e9b2da982a5417760a7b0e7d8571c2e4e4f5771028b1ab150b1e490f6497c342a06edb17e42bf4158f621e9b64827f21612e28304de42c7924b3265c435f82a32143d925d0cc642c79253e0a45034442829241892b0850ff882f242fb6083b0f4d82e6c104ecb0105339c48b110b0adb55ccb46c3610b0c010eb8821043e367a93044d82b6cf99a0c48df82dda14f9faedb0cf82e19443d36169b0f6d8209d44a20a4906249f3f5dde25928d382c593c2f7e8b05041a85e3ccede67930fcf82e7c2a9a5c52c582c793d460ae30533c9b4414e9dde305e882a2dc3460b1e8d052fb6413060bd1b105247f4163c921de5040a824a414920adb0b6d87b6c2bb6089b054d87a6c173617a704538571c174e700d28da7641613b290617482c21cc3e72a0e8e482c2b1d7732169529469da0ba20b1df57e026441618021e4905e4bb8142fb60b810bc087a6d8f619e05bde19dc03dc0b1e4905e48776c17b6089b054d82b6c29b617093e0d698163c920b3112d5874a51cf1ba058e6a8d80414e6d6e904338cd6cdadd8a05845282a94195db2058452bd7e4baad920585529004bc40b1e490b29820541266e5d0fe02c2a4c10e60a830b27b3013d80b1eed0efcadba3980b0a530fffbafe43e4608a3065182d4c2b2e0b970fbb853dc139e159f0f6f85bfc2ffe15ff6ffc82c3c17d2fff90eeb93dbc3ada7e9d55fc90b13fff317f905a6aeee3bff309a50f768b964e38a55370bf58206c1436ff110eb9823cc15e617e90ab98302c11161dd705a6bc7c3d7f3346945fc6afe7dcf28f3156f862fe727f21fff04df87afdabf193f98f84826943dda8df90a6b85fe4169a14e90f308245cd6065a816978637e613a2eaf0fafcc2e242f623502eafcc777dc132f9f8f2fcc32942d4a4b214b3c87bdbf3f3161f0efc8303c2a2e1fb770bc85efc122e91f90b5b857bd61f191f9ea7c85cdc2b1e0c9f477c82d342a9a1557040f9f9bc3adaf0f92e6263be709f21557737cbfc451b625cc4f37cc75b4183a17ed0f0f8547c521637f319718e02c2e463ae30b9285a942b861e6f0557ad3e5f9f21ff9319185f3bf9f3ece90f4d82eec14f663230be787c5416b2deb91fd86d3e617aabd78ea7cec3e4186e0b776c7cbdee509f309d13f37875b546f1d8f985a69511c2f2edce90eb6a65e5e1f3ee7944586c3e614bedd797ebc875b439dacb7904e8ba8c478ba))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2d50bd2bf9542d7e6af70bf58206c3ae608f3066585aadea4aead5656a983abd5ab08676f2a8319b95ab92d5596abcb5615860b6ed96ae47a468a2c0d4c96ac7ffc3d1a174cd16ae0b549e0217aec16ac59243c926af70bf5875cc3b160ccb7a92a83549e020caf48f487a6c3ab617db05fd85d1c2b8e1d310598b1c9412a20b290e9485f251eaa1fd50b6487e74142af4f0d06adde1c462dc0d5c8f487a6c3ab60bfb0ba382b1d8571ef55caf896fbd3d49cf55e88287d5b1eab17db0ae38ce843db9d7558f0785875e4a9e7558fff87c7c2d3e1d9f6caa7ed563ab617db179576d562f7ea155050f82efc2b7e087354aa877e42a2e09171f8287edd570ad9554d8a8593c18be08010b24bb6542e621f3105db9d0cd124a17254592b6955752a08650a74a81457f31d9558f9b8263c3bdef254d4aac27e4122e17b70b278317c3f6ee154c8aac2695d331e1558a8bb195342ab1fb70efc8287d1ca9fe558bed87f6dbcab1e9b0acd8209c40365bef38de63956177e164f432a8245c18be15bf0bdbb1957e4aa3f04c32ac7ffc152e1f4d484c7695618ae0b5705b385e5c3bae09d7792ac7afd64ab161f0439bb654129a1ddf056687d35c0aa17250f5282a4c134a16a50652b51548d260ac368307515748aa09f76df4b97e348ab0be948928d8042f4e086705338226c3d360b9b056d85a6c10767dfd2da99e6a4195de055c02a82fa5cf2a0c0ec02af1e55cf2a0c0f043282045124aa6f12340855ac11e6168b2349886d5b4e1e7958f84bd2558629c7958aea82f546c0217a70fd38219c14ce089b054d87a6c17360adb055d822ec2d360827041daf6543e128d94decad6fbcbca6f890cecac540df5c9ed95faca87c243bbe8d95fa4aa8c53eb2be59504ea82fa5a62a1ff6f2cac2b0dc62a15df0ffb9a34cb7561e9b0f5d8209c59d60a936afc821952d2a15032340b2e642ad60c2f047985a2c436ab695474a82f546c02656f68e263a57d38a31fd6d386da562d4a0ca5461065a563eaef92505f0858157d3223ad3f3d6ea57552aa6f164928540d2649aa95852985c9410ca6a1f0bd2a9bc4141ea0510f7b91a042cc61e6b0ab5875cc11e617eb048d8764c1186266afa4ac2efd6e2aff15524a8587d4f09a4958b9287b5413aa161f0439a2c9413aed41505509794c10721f1b0b4d8226c3d3615fb0f638219c8d2693e4ff8ac79242ca6151d0e8e85b5c2fd20acd4772a245415b9b7158a74bec5415860b3f0fa6a96656d32fee4fd8ac21cc2c3e3469758a66c5613aad314f58affe155d8a094d598a82755c629b315f18ab4c563baabe01777278c5690d6093ed18ac2695862b0a5f05df8294c2c3ef8150621a5453da2b09d519d0b34562fb61e9b0b4d8209cb7de756eca8ac79242ca6ee150a8e87475f2a291150439ac4542daec9514772a24563d8e69492df76c457ff0aaf99059f644563ad217e92d0d85b5c129a1f4d0bfc82cfd2ee2e678f70ac77e410e6f21504ea8775467421ddb0bed8226c3d360abb0b4d8209d342af4e13ec966856fb265bef0fa6935bdff0a0a2ef90aff0554882a6f10a81bfe15f5ca0b6f0ed2b9e13f82b4f836a0abfbc5124a165705d98d8054de208670a819b5bba82b1da50439bd7c5164a15037d728255bf02b0aa10ff0ba053b02b5d570ed88ebf3d02ba0150eea93e0df2a2d0150ffc82cbba02b08737fc2921ad8781a015af2987c6c2d361d9b044d87a6c173615fb0f6385f6c10ce0c272df7a4f94129a1f4d0efc856fd77ca1ebf19d06ef963d7e360144928769410e6d3e5046b82dbdf5cad460e9f2ffe1429ad93e5f772bfb94570a357b1c289a34c6c025edf4700b24942f4a1da56cf285fe43aaa0b5504eb8255c15ae1cd7263e8e08c5ffa4680ecf2fc79413ae0b7f053f85cfc29d29924f8f2c21cc98faae412340beb94baae1f6f0fd8832bbfdcb1e490b29854743a3a8e98f772c5f54ab75aee585e29850c3b898ee58ff082b342c0a8e990f638571c11361e9b0f8da8c93f5cb94e5234085a4c3cd6096b0ab5875ac3ae617730479853cc18560bcb0b458246c3d963e890b248294dcc4a16e50f72853942d921f530f0285bc4cb0594e5840085925b2ca1d6904ea877542fd233a10bed87a6c2d36a3650b0a91a043e06d6657b52879ac12d6156b0eb582dac3ae617730479853cc15e61e0b0e85830ac2b5615eb0bf582f2c2d16091b0f65826ac39e61f550f0282735a94acca504f285b242de20b890ac48590414e1a365f2b291a043cd6096b0ab582dac3ae61773047982bcc3fe61d0b0bf985a2c39e6e464f2b2c575c17ae16570fab85d5cbca6756eecb2ee1952ccaae65773291a043cd6096b0ab582dac3ae61773047982bcc3fe61d0b0bf985a2c39e69464f732c53a49f05ae658b0ab599414aa1f69361191a03accbf6a57152659968d021f030f35825ac2ad61d6b05b5875cc2ee608f30a7982bcc3fe61d0b0615856ac2bd617eb0bf982f2c2d16091b0f65826ac39e63e8904e6a51942c2a1f557b5287815d9499465a7c1b9196ab7a377104f885bc4c4fe71bedc32c20042c9246810f81879ac12d6156b0eb582dac3ae617730479853cc15e61d0b04c5830ac2b5615eb0bf582f2c2d16091b0f65826ac39e63e894ed2827c43be216f104c0827342d9209b12eab82505c74a1f557b52827941452082d665278e9614a61595048a87b14418e1f530be98764b3b4b08010b24956f417121589055085904130217c16f52856543c2a16c90ed8856c43c0a6c490609bfe059f021dbf0bdfa46953c0a1756c8d2e06947df6093f34d58777b034b7e810bef921ac3a7ddea5fb528d80b3d4b0acd0ff0ae815ce49cea58fd8853958f31f6a58b248294c8d021e6b04b5855ac3ae6177304798742c185617eb05e585a2c12361f551920873943ea65e810b6478a968d02096b0eb585dcc29e60bcb0f65878156149eca5ea5287b95994b0a530fa98258c2fc61d92ea52c20042c92b205545282f04191216f104c085b2412820a2904166a29610021589242485ec45c05) (ReplayFast.packedGroup 5 0xbcb4cabaf04d42a06468104b5855ac2ee608f304658246d02ea3f0505f6a7a94159a9d9505e78bfb411361f1b425abcb5302eb3f057f3af24d565a9be75c13887d543dca2305719a6b9d63f62278ae73ac594c3ffe1d69793a87b4c3b2e08f704cf85b7c3bfe170f6daa85fa43fda1d6d05eb825fd22aac134f93ac7ffda8ea1f170f3b82c7c3abe14ff0f07bc9542fd21fed05f6821cc134a16d7043f855fdd332f298ea3ac7ffdb6aa1d6d683a8599417ce1f370ef787c7c3bee17e90ff682695826a1d5774cc8247ba0eb08010b2487ffdaf6a16810b9887cc419921577238185f5dc26a17e9049b85e5c154abf98ebdac592414a61fff61da8799412ca1de704f785c7c2beee1350bf487fb417da0aaf0aab8787c2a3e0aa567cc8908b876b1fff675a8325c2ebe090f0439ba6d439de08a57cda821bd826a91b57b5287b5c2c2a796f668a874bbf36b1fff7f2a9e5bd336b91b50f6b7a6d63ffe91e90f4d85f6cf2de1ed704d2a46d7826ae9992340b65443cd60b6b0eb982bcd3d6b1ff30e85873cdfb31ceb58400b84d4674217e9768a87fb417da1ddb0bed8226c3d360abb0413a47a4b7de09390accbb2d5140ae2b50640821cd5969e2b5843982005c96a0a350b1aaf2d6105e095f669a855bbd96b08e77b9a6b2d7140ae4b50e8b82c5c3dce09e767528579bc96bc1354eca923f412ad84b58600877755b321e9b6792662d63c9291e968dc87a6c3ab617db48526c2d77e6a16530fff85b4c3b2e08f704cfbdcd43bfdbf358edfb3cd43e2e1e77058fbc4d39e6bdb550b0e8fc13ee6b0c0f0b0e8297de66adb550eafab4d38e6b7efb409abb4d5166acb35489a8297da3d2f254e59ac204417ed8b3584088743be66b1e490ee48539c2c3adb54f19ac592414a61f550b7287b942d921f53042eb35e3da6b08110b876b4d63dfef134e69ac58543be2bef105d585eac3f561d730bb982bcc3a160c2b056585f2c2b121f5531a1ac293926b0bd5756a8d803e26b1fff04bbb5d5429fd91358fffba493c26b1dd57f2a8ce83826b09a55f1a604d610221fd6ff1ac297de4a9be358439b44147b123ea31f82ac7143bba16535fea87af43d4609a30ad18768c13a6c2357fc28ddc429d2fe99504c832fd6f029e412c6b825fc3dde6cd76da89d34b846b0bd70ff085fa4159a16056daa82fb43fda08ff04bfa2e6599325fcd357baf2642fd6081b0eb9823cc19961e6b0b0d85aadea4a1eef0ed2bff54115e6cd70bbd87dec15361e9b064dbed53ffab1fff47ea6ff5614beb25505f687fb5efaaa0990a6b63f56598a2810fbeac79242ca609d10b0287f842fd20acd44ea82d942eca1f6504e482b4c3a3e091f45ccb3264d5eebc990bf5875cc19961e6b0b0dbd49412de1da548f487a6c3ab60a7b0b93874c412a2d9d50fe7b175451c235bee2eac2f7449da36ed065c8bf23b3ab0b590e7c8534502a2201d170e6275610e609a51ec48fa8c157ecc991f44af26415421605676a857546c02ead52780876bb9dab)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x939043382aec6c02089b0fea859ec16f608e50a829335cc9027be30af1873c43b2616850ac4670363caecf55490282a8583e98c0d8bd2be0359eaa1fed05f6b07d439ae0ad70550b6053f01bd00d0eef6e03610025d5705c4aff142fbe3efb0ed885ec477da44fce806c7f8583e9900d8f248294c2ca61d6505b285d9417de1fef73aa8755c3fda0bed0eb687f842c0a0acd048f8747d826a93750a818740c3cd6096b0ab5875ac3ae617730479853cc139617eb052582f2c1056168b048d87b2c7d12e1f50f0285abc2f4ac5f504b7b8a941826aee576f4aa49558e21f52e2fae47a4e4de1e9b0ead82cc45a7e0abb0b5d8226c15360b7b1d5682364f95e1e24f0faeb9d589ea39dee0faef3d418bec13549ba879ac2ad61d6b05b5875cc11e614f3057987fcc3a1609cb0b4587b2c39e63e897e7a87fb417da9d951cefa8bd439ae0957573a8795d926a1d237d3c68bd7ff0ae9997ecca0693f9eb1fff4cda6f3d613a2e775787ab04d526ea15030f35875ac3ae614f304e587b2df1ea3f04e27ac294d4f32f6a4fc7ac7fb417da0acd4eca8e77d316a0caf447aeb9d43eddf0f5840087ffc186a16350baf824042e0269810f5787ec42cc60a2d0ad5876ac3ae61773064587bcc16163e8929d179dd63ffefe55756aaf5d47d120a8b0b4585dcc11e617ab0ab5a4dd42ebe0bed7f3ab8dd326eb4681609a78dd610020a350b1a8257d7de2156edebac20043ffe9575051a858d42ebe0bed0566bf9d5deaa) (ReplayFast.packedGroup 3 0x287c3c9e1df905df856fc2a2e164f0bdb8245c10e60a93062fb441414be1dbf0eef87edd911a1fff639abdcd5616a090ee446c7c24134a1ebf0adf8593c7e0a09d9048b85efdfc6a1d6d49ba855ac11e6168b1f44bac35861a17d504ea877542fd214dd046e87d743aaecf550baba3d553132ce74f586c75b5826a937574cc879ac16d63efb0eb982bcd3d6a7e80e186e403414beb2550eb6b04d526ea15030f81a76543cd6156b0eb582dac3ae608f30a7982bcc3a1609cb061585fac2d16091b0f65873cc7d1239df5f06bf8342c0a4f8367aa82fb57cea0ad6ff06e30355c19be0d8ed288c5c3ade1fed447a6b837381ad00d0eb7856bd701ad1b90550b91c4185e4d6f05ac87c543d36))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103)) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b54 : f 54 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [45, 65, 78, 90, 99, 109, 113, 121, 169, 193, 206] := by
    by_contra hno
    have : (neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 45 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h45, h65, h78, h90, h99, h109, h113, h121, h169, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end C5Leaf

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b32 b39 b45 b49 b54 b56 b60 b84 b96 b103
