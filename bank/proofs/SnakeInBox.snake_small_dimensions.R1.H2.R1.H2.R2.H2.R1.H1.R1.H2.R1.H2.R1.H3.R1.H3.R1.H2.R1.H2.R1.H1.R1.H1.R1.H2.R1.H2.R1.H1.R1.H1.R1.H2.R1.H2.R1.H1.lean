import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed33Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,true,false),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0


namespace Packed33Bank.R1

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,false,false),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1


namespace Packed33Bank.R2

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(48,true,true),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(48,true,false),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (48 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R2


namespace Packed33Bank.R3

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(41,true,true),(48,true,true),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(41,true,false),(48,true,true),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R3


namespace Packed33Bank.R4

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(12,false,true),(41,true,true),(48,true,true),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(12,false,false),(41,true,true),(48,true,true),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R3.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R4


namespace Packed33Bank.R5

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(60,true,true),(12,false,true),(41,true,true),(48,true,true),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(60,true,false),(12,false,true),(41,true,true),(48,true,true),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R4.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (60 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R5

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 81922811273347) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118482109776551452418818180))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 24740957921293) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))))) (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))))) (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 114910844559497))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (leaf 99516339626117) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47830836371463))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 18143619751945) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 119307280507029) (leaf 119307280507017)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))))) (.fork (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698127515) (leaf 10671579275)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 87046200935750735069642768)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125906229502117) (leaf 125905692565637))))) (.fork (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965))))) (.fork (.fork (.fork (leaf 33538124898317) (leaf 59927477723179)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059277) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 61027123585067) (.fork (leaf 34637770711055) (leaf 61027123585063))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351))) (.fork (leaf 105015105904783) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702322573461))) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 105015642841239) (leaf 135802505322675)))) (.fork (.fork (leaf 135801968418967) (.fork (leaf 135802505322663) (leaf 135802505322647))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286625992909299906)))) (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151)))) (.fork (.fork (leaf 56630687883271) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 48933166964745) (leaf 48933166948361)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)))))) (.fork (.fork (.fork (.fork (leaf 119310502109321) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 130306155323533) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 61029271347279) (.fork (leaf 52232238784527) (leaf 61028197556295))) (.fork (leaf 61029271330887) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513))) (.fork (leaf 62127843385361) (.fork (leaf 123709085556937) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 51132995624981)))) (.fork (.fork (leaf 64327135158341) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 1761367)) (.fork (leaf 65426915254343) (.fork (leaf 65427317907479) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804250415255) (.fork (leaf 135804653068487) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753))) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660)))))) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)))) (.fork (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))) (.fork (leaf 141302345490649) (.fork (leaf 123709890961617) (leaf 141302345474265)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 1892455))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662957))) (.fork (leaf 68727060930605) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463)))))) (.fork (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)) (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941))) (.fork (leaf 139104664461493) (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 66528440279127)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8523833451) (leaf 8255332459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768245)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4227345)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 4325665) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531)))))) (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4227389)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723))) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4489663))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))))) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))))) (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 117659287601196)))))) (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 117659958689846)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))))) (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))))) (.fork (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))) (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))))) (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))))) (.fork (.fork (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 97) (.fork (leaf 122) (leaf 154)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 12550627475) (leaf 59926403915789))) (.fork (leaf 106114751783085) (.fork (leaf 97926681115943859833552900) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 105181121531399715726983244) (leaf 138004750229731)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4489645) (.fork (leaf 14227767307) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 116558433779736) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 116560312827956) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 116561923440716) (leaf 117661971955796))) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 98) (.fork (leaf 192) (leaf 64))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨extraU1, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x8f810fa007d0fde07de81ef61bbc0bbd01de876f036f702de0cde826f403783d7a0ebd81af06af4157a02bc1cbde0cbc04bd045e802f07cf41e7b039e0d9e82cf406783a7b834f014f4127a013c1e3d071ec0c78347a0a3d011e0e1ef830f010f4107a003c1fdd07eec0fb837ba0bdd01ee0eeee0ddc05dd0cee8277007743dbb076e036e86b7415b805bbc39b819ba04dd046e006e87d760f5c075d0dae82d700d770eae06ae8157412b802bb0f2e072e8197434b814bbf012e0e2e8317408b810ba005d87e703e740f3a1b9c0b9dc07383b3a0d9d02ce0cce82676019c1e9d074e81a706a7782a700a74393a0c9c049d044ec01383e3a0f1d038e0d8ee0b1c031d0e8e834701474123b008e0f0e838740c38343be0a1c021d0e0e830701074103b000e0ff683fb40fd837db82fb00fb43bda0dec05ed0cf6c13d803da1eed07760376f0d76057680bb439d819da04ed823b003b43eda0f6c076dc36d816da036d0eb606b6c0ad812da016d0f360736fe066c1a6d0536809b071b418db02360436801b43f581f5b81eb06eb4175a03ac1dad06d6c0b58335a09ad00d60f56f0756035686ab41558055a1cad832b012b4115a00ac1f2dc1e580e5a1b2d05960196874b60d2c052d0496804b078b7c1c580c5a1a2d05160116870b60c2c042d0416800b07f3707e603e686f341798079a1dcd837301734339a09cc01cde1ecc0ecd036686b302b34059b0e660666813341198019b87d303d340e9a1b4c0b4d80d3075341a9a054c094df8053079341c9a064c1a4d0526c0498389a0c4d02260426e004c1f8d07c681e306e34171b01c60ec6836340b18131bc03183d1a0e8d03460d4682a36028c1c8d064681230223700460f8683c340e18361a0b0d80c3074341a1a050c090df00860f06838340c18341a0a0d808307034181a040c080dc00183fea0ff503fa0dfa82fd603f41df506fa817d067d7827d007d43dea0ef406f50d7ac15e805ea1cf5067a027ae08f400f50fba83dd01dd61b740b7501ba875d035d7f815d025d402ea1e740e75033ac34e814ea02750e3a063ae04740875003a87ed03ed40f6b0dda05da80ed43b681b6bc0b68336a09b500da0f5a83ad606b41ab5055a80ad072d7065a025a822d401683e6a0f3581cd06cd4166a03341d35f069a029a824d402683c6a0e35818d068d4146a02341c35c1868086a0835001a0fea83f5607d41bd505ea80f50775783750175433aa09d401d50f6ac1da80daa1ad5056a016ae1cd40cd5026a8235003561f540f5503aa86d502d57e03541d5506aa81550255402ab0f2a072a8195434a814ab80950715418aa04540855002ac3f281f2a07950dca05caf01ca0eca836540b28132a019587a503a540d2a1a940a95c0528392a0c95024a044a802561f140f15038a86c502c57c06283a2a0d15028a048a804561e140e15030a868502857010a0e0a830540828102a001587f903f940fca1be40be5e03e41de506f281790679413cb00f20f7283b940dc835cb82b900b9439ca0ce404e58239003943eca0f640765fc36c816ca03650eb206b281596096401650f328399019970d3205328099438c818ca04658219001943f4a0fa407a5e1ba40ba501d28769036940b4b0cd204d2806943d481d4b81a906a94154a02a41ca50652c0948114a00a50f920792f81c906c94164a03241d250692c0a48124a01250f120712e06241a250512808907094184b02120412800943f881f8bc0f88378a0bc501e20ee28371605c419c504e2807107b170762036286b141588058b0e620662813141188018bf0fa207a281d143688168a03458751035140a8a09440145c3c881c8a06450d220522809161c440c45022282110011787e103e140f0a1b840b8501c2c3b081b0a058504c200c2e1e840e85034286a102a14050b0e420642812141108010be1f040f05038286c102c14060b0e820682814141208020b8781038140c0a1a040a050102c3808180a040504020002f0ffc07fc81fe437f017f203f9877e037e40bf219f809f9c03f03df20ef9037c0d7cc15f005f21cf9067c027cff823e003e43ef20f7807790dbcc16f006f21d7906bc02bce097801790f3c839e019e434f3053c013c871e418f008f3c10f000f21fb907dc03dc86ee60bb803b90edc836e016e70cdc04dc806e43d701d7206b986ae02ae405721cb80cb9f025c045c802e43e701e72073986ce02ce406721d380d39c0a70127201390f1c071c818e61a380a39011c870e030e7810e020e400721fd80fd903ecc37b017b203d90eec06ece05d819d904ec807607b660ed806d90d6c82b600b67e1cd80cd9026c8236003643eb307ac03ac86d6416b006b38756035640ab2095801590f2cc1cb00cb21a59052c012cf0e2c062c8116410b000b21f9983e601e6437320b980399c3b301b32059904cc00cc87a660e9806990d4c82a600a67c393019320499044c004c87c660f1807190d8c82c600c670e8c068c81464123002321e1983860186434320a180219e1c180c19020c8206000643fd307f403f486fa417d007d3877a037a40bd219e809e9807a07ba41dd206e81ae9fc15d005d21ce906740274823a600e81f6907b481da06da705b401b4875a41ad00ad20969805a079a41cd206681a69e0a6802690e34831a011a410d300340fd483ea40f50375382ea00ea43b520da805a90cd4c135003521ea907540354f86aa02aa405521ca80ca90254c115001521f2907940394e1b280b290194874a034a40a5304940094878a41c500c53c3450145202290e140614810a6082800290fe483f201f270de405e480f243b901b9302e40ce48272403903d93f0764036486b24159005921cc9833201324119200c81f49c1e900e921b4905a401a4875260d48054904a480520792783920192434920a4802490e24c18900892084900240fc4e0f8807890dc482e200e243b1306c402c48262403103d13e0e8806890d4482a200a243913064402448222401103e1383c201c2436120b0803090e84c1a100a12090900840f04f0704030486824141004121c09830201024101200081ff1c1fe00fe21bf105f801f8c3be01be205f10cf804f8ff00f80f7883bc40de035e20af180bc073c419e204f008f1c01e03ee20f7103b80db882dc603701d7106b8815c025c7805c079c41ce206701a710538c04e038e20c7102380438e00701fb107d881ec06ec4176301d80ed8836c40b603363e09b001b10f5883ac01ac4356305580158872c419600963822c002c43e620f3007310d98c166006621d3106980298f04980098878c41c600c621a31828c008c438620c300431c106000621fd107e803e8c37a017a203d10ee806e8fc0ba033a209d100e80f6883b4606d01ad1056880b407347066802688234401a03ea20f5181d406d4416a203501d51e0d50055104a88054079441ca303280d288294404a038a383140114410a200501f9107c8c0f2037220b9101c80ec8f836401644132201901e910748c0d2035220a9101480e48e0c9004910448802407c441e2303880d8882c4406203a23c1a200a22091100880f088384606101a110508808407047060802088204400203fc307f003f086f8417c007c3f8778037840bc219e009e100f0c3dc01dc206e10d700570e02e01ce1067081380238401c30fb007b081d8436c016c3c06c03ac20d6102b004b0805861e600e61033086980298701300e308318408c010c2006187e803e840f421ba00ba1f01d00ed0836840b40334209a1806807a841d4206a01aa1c154005421ca1065002508228600a01f21079081c806c8782c800c843a420d2005210490c02403c420e2103100d10e0a2002210e10830801086082000210fe083f001f07e1bc00bc101e08770037040b830ce004e0807043d801d8381b006b04158202c01cc10660c0980118200c10fa007a0f03a00da082d0406803a820d4181500250402821e400e41c0c8034820a4101200e20c18800882084100200fc0f83e001e0437020b8003810ec0c1b000b02098100c00f40e0e8006810d4082a000a043903064002408220401003e03c1e000e021b0105800180874060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc31314c7fe410560c2b0b79827cc3c360c9b0af58248c70530a931414c5af417b930298b5e85e8c47921e5297e4c7d442c761db093e4c5d4413513bc98b4d8af263be60d1b14e448f2617ca0bc3049187fe43c3639c98b79820aa539317c318e4c3134164521c98ef987eac57112ec985c587e2c109616f30ef98202c3c360c9b0ef587e6c4d1124c98ffc8e32610f216b89464c89242b8620c98b458262c3b1616f30ef98202c2b360d1b04cd8d9227a9316c9068c878642c51254985c58212c2de6080b0f0d8326c3f36364984918992619260a9305718c92617a61e529124c5a2c72e21d8b16448202c2d7a099b05494c1262d920ba90bd482e5417ca1e530bd18c64257130c4d057a4ce2610020ae105f0876025b130af30af987fcc2de61df304058786c19360b9b0bf589a2615260bdd1544c5af42f46228984918f22617861e529644c5a2c13161d8b0b79877cc101609eb0acd8346c13360bdd049182a4c178623098bd18794a7a1316c90b458326c12920a93068c8318c2c520bdd0fc58d8263be61dea9304c5bcc3be609eb1904c566c1a3631a09e04c79743cfa25f09a04c20042ec21ee10ec04a0262b1617f304354802612923ff191388346a5fe317ad057a82eac10d616f30bf9827ac3d362df185ee8d7c618c60a9292f8c55f43e6539f18fa182f6411f131f18400857cc2d962ef19a50876026de31539051249bc63cba09350ffa857d474e21dfd065e4b3c618021e5d05c98288c1a420d0d04be82ccc16f20ac29bb8ce0844242332115b8c2c2c111616f30405827ac2b36171b18d04e5c617ba29718b79827aa62e30be50f29485c612463e719a2885a6a5ce31ee305ee4d9c63f460a929338c303412193a718f2e87fd43f7a24509138c77cc13153c718b31823c42b99347186368304419262871855c87b2c2fe61e9a9fd8c77cc2e152fb19dd882a6a6f6316f3064d49ec612363bb184f985daa576308c30f994cec63be623b18b65832e27b63153b1f488236c2bda39b184538597253630c011798877b441c2165d0bad85c9c114e0b5b0f5d8756c11b60a7b0a9d82da413e217410b0885ac47e630a6106644bcc6180239110b428e4c42c220d110ba082d6c4ba2175b0bdd826a272633c3113608297419920b2704538256c11b61dbb0a9d8c8c6135222318ef485ac278630c0115e8826a43b760bbb04ad8756c2c760abb061d85ac419920a6104984af46103217e90b588f74619922dd1849d8d7462eb61eba92e8c2e4c3cb60b5b04ad85d6c164e15e713f0883824da31e5d0afe827f42ce532d18626832d42d060c11055c8a24419e938d195c082b243b0a08c504044fd4610c215b097a8c2e4c3b76087b04ad82b6c2b0e0b2705f3823542cba0a5d0af68d04252a30c191208823542bda1f870b2e82b6c194d3a51867a8a9461a361df30fd548946157217231628c5b2c68a31df3068d49146181a0d0c9c28c8904135128518eef87d44115d205185c985eec170e1f270af38838413520a5d060c87c7411aa17330ae9496462cba24a10bfd4a646170e08d498c8c550c146521919b88823527d230b930b1d854ec12b608db0edd87b9c114e09a90ae987c7414b92491867a832e451230c6b04058272a41230b930fd98f3842ba537118f0a8574a4e230c010f2e8575417aa1ddf0ef6859747cc2090c9288c756c2d8d391185c98e7842cba0a5d0af68904413521dbb043d8256c15b6158705f38235468230a730ae94904617261f1d060c8574c11aa1ee704ad8561a6fc3175b0f9349f8614ba15ed15f0c7c742ba533e1849d85eec3e4e09b104d48206414b939e185938229c194e095b046d82b6c3b76153b0fc3826a413621fe9046a4f3863dce0be704ad82b6c2c76087b1eb0826c241c31f270af38bd866402165c9bb0c79743d4e0ce7065e8cd86132615fd0ec94f586103209a896b0c5d6c160d35618adc85de24ac316c90fd4821a41465316198608ec842e453e61925085b1a5cc309f3061582fe24cc31deb1d30c77cc17352a618faa8c8043f3a3c618f738b18612b60b269a30c774c2ba524618579881844241286185c58e08440c316f30bc187e0c750137a18f2e87ef42cfa1d9295d0c2f94698133a185f282fe2474315ab0ed585bcc13e61e1b0af58766c634330c114504868611123ea1848a828625d4308011a0085b224d43080104708fd02554317c30b5a8b282454316b90bdc82ae25943080d0ec64d28614720cb89250c756c2e4d38a18ead8341a51432f210fc18ac8471821e529790c548c164617831d90c55cc3ca52b218fc18d702664308010b648f0843b0215d1047082cc463820b190b144848615e615f30ff985bcc3be6080b0f0d82e6c2fd62bc09e10c5b242bc23ec118e0858a270430b8b0fc58212c2de61df304058786c3bd61f9b15e0cc3043ca615731c6082c8c6b8315c305ee497062b720cf89ce0c2a64133209a898e0c246417a20b309f60c2c643f2217309b60c5f0c164526c1855d87aec12b6175b0f7387c9c59833201052e4d3062d920c290f294e3062ae615430b914c30612e60bc305914fd062bc21d8097a0c27ac2bd617eb0b79827cc10160bab05b5823ac3fe6394092a0c5bcc3ed5394184008d9043b020c350b668330415e936418400826d43f9a08a1067a4c90613e6091a9120c256c3b753c4185ee8b1063b0217eb040587fca70831e690b2e4a10612b6175b0f2d87aec5f0317410544833224f0315e719008d60257030c0105ad87aec2e820c8906644d606127617bb0f938a6063b6215b1052e859741032156904d449a0612b61e5a9d40c786c2a452a81859282a0c15712281860082d6c3d760cc905648322451031df10ba04c2063e0a1df89040c2f94178608049780c2d0c3aca15789380c26a4146217409580c750c2af1330184c28211246030885053c4f406172617bb0b3d82e1c2bce3201046a858543c2a09a90ae982d442be20bed05b44c80660020b929100c20042d921eef1a00c76042c5215f31400c77cc3f1530018bb9823cc2ba5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa330f2949f5610021fff1f7287e6410b20c59044b82a5c2a6e094f04e78773c2f9e1fcf0b178b9544aaa3ad591aa82f9479aa22d58b798df6279ab159b0f298a354152638d585b88d1e251ab0bd3186ac8fe4620920d584838341c12b61d5b0edd87b9c3b0e39c11c4c48d56172a0cab0b79820ac62f125558b6482c5417520b650aa48aa542d152e558b648815415260c9b04cd85bcc10160b8b04158762c2c5209490ef2833a43bf120558b6482e8c432a15490b458262c2de61df305c5820ac2b360aab0b148779417f23c9905ca4865612e21fa31bf282994162a2c95154ac5bcc1056159b1e4482fe2592b16c90b458786c129223150f298766c3f3609f30405830ac10961df90674858a2462b16c905c9822cc1786092305fc8250c18560ccf04f9889642f1639c10b1485da413521ded0ba882da418f6097b04ad82b6c3dce0a1719008bf963e6615d29bf2cb7943ca60be505e182e5417f239c906554b7962d92159b0fcd85bcc10160cab042588e927dcb08010b648bd942d0216910f488275c17ba2e2904f5877ac2de61df3064d82e6c41cb0a930fd18794a5ecb35651bb2c20043b020af316c485bcc2f061f830f0d8248a6acb08010b64827542c7e29c519d287e8c528a16f30acd8794c17ca27a505ca82ea43cca15650aa487a2c2b1609f30bf985d2c3d9637a58aec82ae24f4b0aab0ef98262c628933a58fd18b692474b16290ef282e525b4b16c915528794c2b361f9b0b798202c2d160c9b0425825244a8a0c929552c5b2417ca0bc31992855242d16098b0b79877cc171615cb041582aac1a36162905ca8971412453325971285bcc1996172b06558786c172a09230bc285d9418f20ab89712c5b24171615cb0415858a45f8a3cd904918c9a41a360ce90ef987fe42d9616b905dc82ae25f8b16c912e282e5415561df304c585b2c12920ce9115087fe24b8b38c91ce2c30c43ff129c58b6482a4c19360a9b0b4d8266c68f216f304f9877cc10160b8b0ae5820ac2b36176b05558346c3b16094905b8858a43bca0ce905ca8d5143ca60bc312648248a6a8b0c330566495162c5216091afc4a5162d16314585b885522428b08011230876025c8b095d0aae8757416ba175d13dc889245b1209490aa48da14100216c90580878246e0a0ba914c282a4c19360a9b0b4d85bcc13e61df30acd8216c1556304894c2c5e8c2d7a2cf91e6c8d7e419253685840085b243b0216910f488b8a418c60a93064d85a6c2de61df30acd8346c3ca6154318824dc1610020b0105048b5e2560b1e5b05ad8256c2eb60b270af38b3024a0b169b0ef98346c620b17c3049148416100216c91124825242a9215710ee08b5e419d216091ffc85af42a8623791402c2a4c5c5228e89002c83a43ca53ff9937c85e8c59f20c931afc82f0c124623f9868d8f7e63be62df98b6582ae26bf31e530af18766c13e6089a98fcc5af4137a287105494bbe62fe61ecb055c49be610020a93107c8266c3b82080b14bc4b3e61936169b0b79877cc2b360d1b1544483e6152617bd054d827cc1035277997ec8552276f31fff0aab875342dad23798b5e8750c6ab12d798b648bb242c512579857a8a9442e4529798ec58552262f317c305fc485e62f8626289f3cc326c6be12e79933c8e4644c51267985e18ac8454f326610f294c9e6105609eb159087fe258f316f30f0d4d1e61936099b0b798202c17161d8b14dc4fee62d9215a505d282fe24f7308010b6487a042f621fb10614833dc13ee3be892dcc9524419229b99ea485522637315bd0f5e8fae615263e710b914dae619261efd064d85bcc183532b9840082f742fd6080b0ff98d8e471730c350ec04a2e6180220e10bad82d6c2e821d510ed8858ec2a76095b046d87b9c114e2f609a9cc556c4a731d5b045d4e4e612b61d5b0fa385b1c4ce13e3985ad85d025c7316f306654d8e617ba09eb0af585bcc13e6168b064d8226c19260a930666880e43c9130398af18324a40731e090af14ff662de6168a97ecc7704157137d9866582ae24fb31ea105fc4ef662d7a1d4304de82a4c165e0a9b0f4287d4413e61db10e95858ec3c760c4504ad8756c15de1efb0bfd87d944b813cd985f282f0c12461e1b058d85bcc2fe60b8b0b558bd667a920b949bacc572c3b9616f30bf98786c2f3622889eacc5f4c3aca3559854985ae4193616f30ae54c5663ab60a7a90acc218c3ca53e5984ad858ea5cb309ed0b664d9662ba615ed06068783254b31e7b046d8271a44b30b930edd821ec12b60adb0bf382f9c640215d31fccc57b43e652f999288878ea6f330b430fe98594418d12b998f4287d443b62163b0f1d8256c3ab61dbb053d8fc641351219985c58212c2de6080b0f0d8326c3f36092305498f266178617d30f294d26612463e7105494e266640208d4944cc31ac101609cb055c4fc663bda0b68978cc5b243bca0b150b1485ea4146533198ae18e464193616f30415858e42ff13919864982a4c15fa0ae30bfc820ac185616f304f98eba43b363248910cc2bcc2be616f30ef98326c75d20b9b13244c066114609f705498ce24193627e98b7982bca77d328c90f244afa663d2177d06498326c133616f3040582e2c3b163ee898f4c952441923ee99ea4825225dd31e531b74c2b8c3b6526e9857482e5275d31e1b064d8248c45d3177d06494f3a67ed209230bbe87b0c192628e98f298326c41d316f30acd4fda63c360d1b0b79877cc2b36169b0f2982b8c19253d69867487fe25ad31d810b04855c42c5139698579857cc2de61df30f0d8326c173609231d34c324c19661e529934caea42de60b8b0acd8f5243ca6094904c58762c3be6080b068d8266c12460cb306494aea62d161e1b064d8252412460c931ea4832cc10961e53040587e6a7d5316c905c58f5242c520ae905ca88724155522a9840085b2417ba09eb0ef585fac2de61df3040585a2c3f161ff31ea48ce24565309490aa488ca616e23d298b14828246a531f710ec0494a62c761e3b04ad8756c3df617fb1ab04b8a617ca) (ReplayFast.packedGroup 6 0xac705938219c3cce08870f0b82f9c2b6232010f68875cc78463b3d0eb682db413be0c8306428ac8c2f2a27ad0f62833146e4709330f19878343bbd2b2385c98288c11aa1f65067285b443fb215d30bb182b0c158a1e0d0ae285a742ce616c31511c3134196a3ffd05914f08e17261d490afa829742cba09df060e85bb42d5a0c83064282c945e8608d50fb283394128a08af0ae987ecc3f8a0c4d065a830e4558616f30535825ac7587080d0ac64ab0e19960bab0f0d8326c3e721775059182a4c3eb208cd04e18bd0417b92f438bca8bd443bbd27438b7085f8442892b439aa1823544f5a0bc50ab18264a6a870b93067285d142ba617e304c94850e17261d930ac9824cc3f6615d29d21c31a42c512a438eb98d60c767a17490eb6879b415761ebb04ef85f7c12b6175b0641876ec127609a90ad8878c43da20a6f16c1c7c14680535839dfe8256c2c760abb0ac3856c419921ed10556875b43cda09df0bef8320c190a0b251a01826a41776087b0ead82b6c1876088705f38c80417260c4d04988205411aa1f65067282514115e15d30412822cc19c60c93064d85a6c2de61df30acd8346c3ca60b430b914d00e3c620a6f0626832d42f8629c91ffec786c2de60a6b04b58b28277fb1dbb0abd833ec3e0e1ee704d48c804182a2efd040c8dd743ada34fd04ef4bbf6172615b1050c854ec3e3a08db0ae98f3f62f0e0ce5046a4d3f6190a16831f3e82e1c2f0e175b046d87aec2a760cc90ad882ab43c620a6f0e9c82c946afb29c905128346c19c6317d8ef9885f62d360c929f3ec2e4c11aa0ce504a28574c2f8a1f1d0e9c8fb7414312c7d85c98288c3b62163b0f1d854ec12b61d5b046d876ec3dce16c70f138319c2f0e08a704d48c804182a08d50fb2833942ba60ac30f8e83434103a0c5c9d5ec2e4c2be208e5139e876c42c761e3b0a9d8256c3ab608db0f73829ec2f0e320112ee49cf62ea21dde9d9ec2b246ba22780999ec30043cb61dbb169ec5d0412a209a8929ec30042ab60d070ba08288418421f44971ec74d41641363d863182f724c7b0c0105c9876c42c761e3b049d854ec12b61d5b0bad8236c3cb61dbb0f73829ec3d7617870ba08c8043be217490f84826a411ca25dd846a82da4142a31dd85f68574a43bb1f0904d44fb763c62081504d489b7611ca08d49d6ec5b24174a2301059748b764502175b051d824ec49bb09310b584e3762d920b19048c858a241bb0abb04ad87c1a5ebb15ed0ae94dd764d820cc893aecd57410013b5d8400820ac13d60bdd15908310c6abb27d90ffc495762f061f8304914a576101a1f8c98aecc7e44a0a365c9f2ec318c13992e5d856c82ae26cbb0a930ede8c35274bb080104a485524407235289e2ec2f74657209eb047a85bcc1755285d9d2885c8a60bb08db0453481763bda3db09fcec5bcc5f3b0ccb065c4de7618021ee70af38256c2eb6163b05ad876c46b3b1d510ba049676100216c91b56858643e2a0a95068c878644b5a2a1d0b4082a442d221e9104eb85804563a3f1d04ae85af42a8628049f8ecc9e42de60c9b054982f4c5cf12b1d9b0e8c9e42de60b4b066582f2c3c360c9b04bc8248c1526267904318de926c3b095d10bc498762cba3a1d9e308574a543b3d4905c585e2c3f16084b0b79827cc3be6080b0b458332c17561e1b064d82a2c3bd61f9b064982a4c174625ed0aae8aa224bdb080105c987ffc620a178305e98794c11660ae3186085b8c17ba084d048f82f7c15aa16d50f2b821dc173e1fdf061f878fc167e0d010440823d416121edf0f24829b412e20ab90aef875643f0a22010f92881b42ba61ee705f38256c15b609070593821ec2d8a1e5504728a1b614ba306d8b8e826a240db15ed0672883845ac216c493d6c2e4c182a0a1504d48574c10f60adb05f34d6b612b61ee692d6c200410b20c59044b8f5242f862e610bc54dab610023cad048087c042eba0cdd135a4f2b6405a2a2d1a968af343f060c430aae87d741246320d0f0d8346c2de61df304c5825242a921571107a4d4b6100216c90b4887a4413ae160105808b9144d6a15c310b88e462545b08010b6485e0c579a16910f488580416022e45198c89ad2405b0801056a8340411020b5d046e8fb92579b08011464825242a922f4d0ab88b914641a15c3110c876042b421da10b508dae415c630cd14a285bcc105617f91a66c572c2b3616b91466c2d0c3ca530cd84918346c3be631f097a6ca234609a254d16f28f3643ca61fa319ba4f5362af209231aa6cc9042f95254d840085b247ab221991e748e5a46eb216291b8285ae42c121d8105dc82f047ff2344d933c82f7412462c7904f54c13646f22d8d0419821e4719215cb0b7985cac193617650bc282a4a5b1b16c916f28ec342de60b8b0ae5820ac13d60c5b0b1485ae417ba2b210ef2833a42dd20b4304028794c15fa1db29446c80345a1a2de51d8685bcc41ea154311064ec3619560c9b05ca82a4c17ca32489686c20041066220d0b798326c152616bd133c87dc4641a22191c8c8a8362d421d809906c99d46ec9220d8b6482e2c2b3620f50b148794c12ba0ce9171448036100216c91d7a886642c520a09067485824479221f50b7982bcc41ea1d8104ae82f04420921f5864d8eba419260a930be98d7e275eb2de51e6c8794c66ea17a3107a85bcc19563ae905ca877945af120f58b6482e2c105609eb0b148ac843bca3d6899bac2a4c19360a9b0b4d85bcc13e61df305c58216c15562f1905ca4b9d61002098113dc499d610021f0104408eed42f061f8304298248c3c360d1b0b79877cc3e36098b0b4d8252440720c929ddac200417ba28c904f5857ac129216f304f9856843c1216a1064d830ac11362081181c49ad610021fff13ea82b54566a3765042c83164152e153704a78273c3b9e17cf0fe7858bc5caa2555109a4acd610020a8104eb82f74519209eb0aa485bcc19360ccd0549484d610021fff1bb287e6410b20c590a9b8273c3b9e17cf0b178eb545ca9243585498326c153616f304f98566c10b6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc010f2e8fdec69f61e590aac881ec3b9a36fb917d8256c120e0b271c208e3ea45f71f3b0f8382e242f8934fb8f2e8edec197938fb8600879742cb215590fa24fdee3d4e31bb0bad85a144f013b7b8600879743ac6227b04ad8796c667a174105f885f642d8a0d070b838756c11b608e70aed8764c64f70c7d0590489ee3cba0907059387d9c2cba1d930f34829f42d89207b8600879742cb21e590aac87b3c18261fc50f838321c12b6175b0483883843cd21f4498ddc2a9c2d4e1ea704ad8756c2eb6163b061d8876c41c122bb8600879743ffe0cd50aea8775417aa17d5045e8595c3f6e0b4f0ecf85e7c147e093f0a9f85cfc3e7e08410b20830f4127a3d5305878c22c19e6351b0b82821542caa1e850b42822bc14de1d25116d8277c2ada15f50aa38751c168e095b0ead85d6c10761dbb0f7387f6c12761f271070829747db61e2910edc55a449b93edb85c9826a410321f1d0b588574c2bda16d0916dc55d418221683164d8e96c3f5a265b1fad85da477153f5b84d4876ec1776239304ad8756c2cda1d3b0bbd8241c11760afb044385fc43fb20b890e9c85b142d260a24932dc78a454b53a5b84b98ec8254b70b930eef85d443bda271115f9859b4158e16c704e385f7c12b61d5b046d87cec19f61f070f73878ec2e4e0c1705c4874e42d620c5d051287b44183a0ce30b4985f8c2ba61dd30f998794c12863f1a964dc566c173616f30ef98332c63e21759055c4fc6e17ca0bc311e48f3647a561db30fdc82ee441562d1b8b798316a6a37278b04ef832143f5a16830e928b86a7c3728cd04914b86e5cd609730ab9876543ca6159b0ecd82e6c2f361f9b0b79827cc3be617f3040585a2c2ad615f30f358212c671208010b6485524129209711cb589e044ba6175b05838339c69d617951e758558c4f5a15a91e9448bae14121d809e75c264c138a0cc49a75c20042d9208d50472833947d2215b10f688d5ac14de3cab0bb4858a42ae20c4d1550876026ad71e3112358b3ca72d716c90b3685f7c42d70b711f35c58242c512e6b916589f2c455608151235826a47dba1787046d854ec5d65246b85c98288c3b760bbb043d8256c3ab60adb0ac38769c3ece08bb044382f9c11aa0ce50ae985f8c6d560b890412855143b061e929b55c59b471a526ab865a8582419ea280904a448aae6c563cab84d482eec69571d5b061d824c271570af51455ca0242a9130ab8bf98562a4157168b05e5855e4152a156504a48552466571e090fb88ba827a571e190b04857a42c961e4b0b79827cc2d161ef319c4825226c5708e5175982e4c2c761e3b0a9d8256c3ab608db0f7385b1c2f0e08d5050a8574c17da2bf30eef49f2e172615b10b1d854ec12b608db0edd8249c3dce17870453826a411ca08d5050a8574c17da165d062e859b4153922cb85c98288c2ed20c151545823543eca0ce51e25856c42c76095b0abd87bec3ff60a670f738585c5dfa09b90ae985fa42fc616730b618308c189a16050591830e41a361df3060888ec278971e31040c877a414de3b8b0556876b44f0217df0bad8209c1659278b8ab68cfca771708010b64831345392286112308346c7a92162919c4877cc13161fab0aa4833d42ae23a8b8b5a876025517178712e98236c2ada166d0a9d8277c2fbe27e30ad84c22e3ae617251af94fc2e10461e049785c780c19061df504ef4ec2e13521e310ad84cc2e60ba153a9185c78ec2e4e15b1040c831724a171db117cc8243252170b710b244c42e17ca16e306498326c2d3616f30ef982e2c15562f589105c794c168627f29605c5b242b361f9b0b798202c1896084b0b148f52416e20c6893f9c7e8c48693bf3854e8317257e7175104864cfce4f0215f51ef9c5d6c168d2df3910c8dd926be70c8505418b5cc13be2b7304ad876ec3dce32011bb985d6c12760b871679821b449e52cf38b428fb742b6124f38400829bc49a630f38ef0833846eca22190ec04ddce14460b470bd38f5ca56e70a230aa38769c7ae715830efa4b5ce2aea0c6d06088934c2d0a081512398c8043dce0be704ad82b6c2c76087b0ad8876c43c62273d04d4491ce4c663db30f18856c42c76093b04ad85d6c2af61ee705138bbf42b12176c9ed9cdacc11aa15870bc38256c11b61dbb0a9d826a45d67273d0ed84dace17260a23047287d9419ca09a90edd82eec10f6095b0ead82b6c2fb6163b05638309c10ce1fc705f3876c4158615d30b6887834189a169d0bb68284c195a0c0915f48bfc4106a22a89319c2e4c75a625d3046a823943eca0ce504d4822bc7d22087b1c69856c415b617df0f6882f9c2ba60cb51968822cc3eb22a2304e18f1724ba715870bc387e1c12b608db056d876ec2a760ca714c04eb4e3c521e310ad8854ec7d2208db1e7e4d34e2f0e08d49269c967414dd38d385c9876ec10f6095b056d8561c164e0be7046a8297419ca2353858e8574a7aa722630b8285d5410aa16550f4285a1414de269304ef85a0c64a61d7305928c24a64a70b6d11c98924c14460abb0f5d826ec2b7626c104ad85d6c11b60adb0f73883843f4e16e71b4948e4e14461dbb043d8256c15b60b270ed387d9c17ce0a5d0b2e8da4e3b0621429349c75b42bea15470ba38256c11b61dbb04dd8924e15920cc90af88877261272ee31f0985d24157616bb04ad8756c19f61f070fbd8341c3a721fd9051285b1419c60ba31de487c4a7c2715f10bd68ef8c3cda17df1209826a417761d5b057d8221c6fc5241393f18e38c14320b7b0bad85bec190e37e38e9c8d5f24fc71ed11a014ef8e1992375d055d8256c3b760cfb0f838759c13521d390f8e85c743c260a249771c5a243e1217df19b1857c43a9209a90edd8256c164e0a5d1c71c3074189a0cb514e485f0c3c3616f30535825ac56c7080d04c64cd8e42c6095b0edd826a44e7a1ddf0ef682da454b2090c90b1c2e4c2ef6090705638799c3fb216c51b9185d8a44c70b931d5e8b1f4548616890f8485f7c13521dbb05dd821ec12b61d5b056d85f6c2c76177b04838561c2a8e) (ReplayFast.packedGroup 6 0x1f8b1e074ac7e10020ce10ef087604428a1ff3128fc2c0c1106291f84058c47e2fd60bdc908fcffbc583e2a1f06088263c2fee321e950fc30441a1d321f9e0f8887e18220a369e0fc5a0c683d2c1f86088783a683f0c110ffb85c5c411e168513a18303a7fdf08010b648cc3c41de256f0b40828a4192e09d70beb87d5c411e1e850b4287a5c2b2e168311778c7dc17561fab0b79877cc641122ef84f5877ac2de61df30f0d82e6c618228cd18b0483be100216c904c085ec43f620cf704fb828dc2aee16830e928f7dc3c91256f963787fdc111e1e0f0b478343c131e208f0b428303c2d063ff705d5898243f552c6f9f57820042a9e159f05af8237c411e1e850b4282cbc3f5e16830e928803c17560c6b0b798202c15e609cb14d7cd284157221af8bac876027d5f08011d1787654132a3d4905c587e2c109616f30ef98202c17561e1b0ef587e6c725e352f1d9782b542daa1f749d97ce13c6dee1ecf14308823c2d0a096e9a97c5e0c3f061d229c97c27743c5e208f0b4287dbc2d0631f1061a82bd2745f16c913e7827743c5e0b7f104785a143ede16830e928933c63e21df30fc589aac2c5127cf840085b24519e1ecf0abf82f7c411e1e850b4285abc12de16830e928b26c48c228611d2d858a4499e1d8105048d2847d1e297106654933e3ee20c351c554a33e100216c912a782b542daa1f7505d5821ac2de617f30e9282e2c2b163e6b04a44953e2d92378f0b1482e2c3f16084b0b79877cc10160bab0f0d877ac3f36384f0fc18214c2d062f209c27cdbdc74b60af5067a85c8c3d7a2ef69bc7c58245b1e238f0b7985a2c501d238f84f58566c631d2d8f8bc187e0c2d061d2510048548a631f36f71d2d8fa3e3a4a094904c58562c3be617f3068d87b2c10d61723065c82ae419ea16fd1847c26f417b9208f846a8561c2f0e095b046d8ccf42a761db09987c20042d921f99042c8225c3c6e1e4f0bfb85b3c2d061d25045c8332c3d9616f30bf982e2c2b163c0f8b148f5242c1209489207c7b2c615609489407c74941291300f84f685732401f165f1ffbc200415ea0cf518fb830d4136a2c4099fbc7af43efa0bdc9efbc5a2c2b1616f30bf9827ac10d631f7857a833d4106a2ef78f5a82f726def1f03068182f7275ef09d10b144abde2f861fae997bc2c2c111616f304058566c2e363ce69c7bc30342e1928f797f38dddc46ed20f79d2d883a417552f778b7982e2a6eef154d0eef49dde2ba60bed14cb4adde2d963fb10b9848dde3cba0b9318cb8d2dc3bda156905f6879a43d3a36b7182b8b39c2eb615e7048b8574c2ce637b7056482aec2b76095b056d82a9c2dce0cbd13688564a6f6f1e5d16db832f4154e095b0ed387d9c7c6d2db78f2e89b443ffa15930fb38256c2b8e17c71a0b8a31a6d6f0c010f2e879642ab224671c7d87e24642e09069a5bc30043cba0b93131b859643cb215590a9e8919c3f1238170bad8579c442e095b04838769c3ece08c50ab18574c2fc63e378ac98288c3a9a1d82931bc3004486e1f6704738256c3ab61e5b053d8875a486f0c010f2e82e4c672e1563182b8564c56ae175b0b3d87c9c2bce085d0ae982c7475ae0cbd0ad382b6c19b621d79dab85d027daf0cb9176bc794c41d20cca936bcb1e417153ad786008797417fa3b570ba08796c2ab6095b0ead82aec117608870fe282894168a0ac905c44ed5e17e2285695abc30043cba0b9305ad832ec190e1dc7041387a9c450217410ba6832f417e20bfd0efe8289417121d2d058e8574c3dce095b063d8a15e12a20b68982bc7974172617e304098574c197a15e70bad87a9a672f376104c985d6c2fc60c130e9387c9c532f0a9d042e4c65e3cba17dd051e8758c652e09930bf18e39c412d3297860087d9c11ce095b0ead8796c1a0e174105f88979a412f0c010f2e82e4c3b2637a1053e8845c2e820bf10b628241c160e095b0bad87b9c102e2fe4908bc2e4c3cb60b5b04ad85d6c2fce15e717f24c85e12b622178f8388bec18261fc49a0bc7a74482f174d0e964e05e19760c870be287f1418260b8897f3c30043cba25670f2c8556440f624670ee687e246df535e7844182f724bcf17d90b624e79e13e61e4a94f3c20042d920af3060582e2c3b021629050483384176a1fd10bd04f39e74b617229673c79743d4e22a7065e4e39e3cba0b9305f68574c3dce15e704ad85d6c120e1f670f53832f43ac6230696b3c5d6c2bcd35678f738574a4acf0c01115d8fdec76f634fb04098e99c7d4e37a710704e99e2be20ac91d9e82aec2d0a095b199e88b7248cf1ff70af882b2471f638a10b5d4fe9e16da156d0b874de9e2eb60b5b0ba082fc412a20b69063d829ec12b61d5b041d876ec3c761d871a934fa9e3bda156905f6879a4724e22a70bad8cc9a454f0c010f2e82d6c13b60c8705238339c6ec217410ac982ff43d061fc5059a8751416413327851d824ec2f760b871a93c5ac459e609309c93c30042ada166d0b4e8a31c12b616db0b1d8211c3ece16b10ed882cd42d0a282705908e21c2e8128278f2e82e4c738e15d304f38579c3ab6175b045d8221c6d8e0b890ea28289417fa1e929ce3cab1c3d261d451b6385d6c147609309b63c32ec190e0b8904124ab1e3cba0bfd13688245c2eb634c7865d8321c17120a249463c797417261f3b0f8387b9c2c2e0b8905128574c1006167291a3c30043cba0b931afd855b42cda08cf1ec38256c3cb61f3b067d87c1c154e1ee7199e85d0417120cbd05f885f643ac616c50583883542eb616850b3d874e416d20a2505f688e1e2fc615d29ec3c30043cba163b063d8241c2b0e1f670bf3823542d0a2a07065e8758c460e30870b6282fc414d217410b588e21e6956155a9443c57cc3b013087860087974172617d9053e825f42e821e930f998b81a460f0c010f2e82e4c17da1e690b6285f6414fa17410f498b81e16b617e30bad8579c2ba52a07860082e4c2d4e1ea70ad38756c2eb60adb045d82bec110e15e7066d82e243a721741051282fc412a217e318ee82da26bf7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3764a708c7b9c17ce095b056d82aec18f6087b04d48234413e20b690ece82b2284231e5b05ad8256c2eb60abb059385eec159278210b2e5e04612fa0cc2ac08c55443b61681185648d74441c170118600875b415920cc9052e824842f12092d0afa5df8618421e210bbc59f8618421748a3f0cc56416d17be18f2d82d6c12b6175b0b1d85eec3b620b5104d45f78617260b5b158285d6c163a17bb0af38838463ba09a8acf0cc3cc100169e18bf085b845be651e1840085f848b4141e18f428763afdc31e850f4b57b863d0a0b36b770c7a14101d4ee18f4282cbaedc316c904d2875cc172946e184058266af5c308010fb0827843b014ae1aca09e982e5c31d850fa254b86100216c9057982e2cb9c33af70ec05b386513e0ab9197b82c8c197244e184de9e38611fa0bdcac70c2e2c3f1616f30ef98332c3bd6289f055c5fd8616861678afb0c2e6c74b56f618f79827cc11957761847e82c8aaec30af30af987fcc2de61df304058332c3c360b9b0bf582ae474b60bdd04de85c8a9ac308010b6e85e0c3f0615230f0d8346c2e3616f30ef98202c15e616cb044587604157209c10b985d9863f061522ab30c5d6410a22b77055c5e986a8c208d5106a8561c2f0e095b046d876ec2a7609a910479318671f60a690ed8551862e0a74a132d0830442c9e0b1f0b42855b4bf4257c10b8f501863df21f590b3c57e86180217410f2d82d6c3eb6095b0bad8236c2ef609070bdd8781c13521d850f4295282fb431e5305a1859e412461f592ad0c270c17b965a1acd09e6828b4316e10ec05e686cd824a20acd0c30043cba0b930b2c855643fee0b6d1233826a43b760bbb043d8256c3ab60adb055d8241c164e08bb05f383324118a0a5d0bc48558c46a56ca1857985bcc141574a1afe09e282a94320e11dbd879a4d44178a1b45087494944168a1860085e5c944216b7054f87a7c149e161f048f8593c2e8216850f2d82d6c3eb60cdb0bd78256c2eb608db056d85dec120e0b270fb385eec2bce1e070ad38b5fc13521d85271082c7c2b520aad0b3685a0c3e3e309f1d1f5b88617161628a710c7974b04220e10f3487d1414fa1e850fec5a8863fb21f44a510c30042c9e160f0ba082db4f8431e5b05ad8256c2eb60abb0bdd88384159278218f34826a2b0431e5b05ad8ac1412b6175b0fb38579c428620e0afe0c30043f021f410b0f99f02af831d5134e059f06b78217970b5b9af02b7831d2533605af06149e091f336082a7c3d3e171f0b4287a143aa217af0e9792704d3820aad0b369ec043e3d69c1a56092d0293831e030b4182c7c2ada093525a087fd43bda38510aa35db062d0a1e850a9759b062c1e171f05b68754453616ac18b428303a95831ded1ed88e9faa58308010ec0993043de57cc18579857cc2de61df30b4587e2c7dd164c184f9830ac62f178c18ff987602b18316850fb75a3062d0a0c6ea460cd8fc100170c19ce48332aa1830abb0f5d8256c2eb6083b0edd824ec135215691ebf59d062b7e1ebf065f832bcee02166ea5a0c83842cba175b059385c9c2c0e095b0ead876143b760a7b129e826a417e20b68aca0c3004537e09a90edd82eec2f76087b04ad8756c2eb60adb0b1d82aec120e15870b1382c9c3ece0c3b045d8221c16b61ea705f3823542e0a3bbf0ba087d046f7e2d7f328085974155a166d2a408adfc2d066f810b4289dfc3e1d6f818e9283134cf0177818b458a5c4507d6781840085b24423e09c90ae4877241a326d812ac087e6415720b7126805b60610020ad532c082bd2ab03168522c05960616e228aaa2c0c2004dd021f6f05b8855242d16158b0b7985fcc15e61ecb17785ba06b9020b710aa485a2c1316158b0b79877cc2fe609eb0acd8346c10d6283f1c27825bab903157f05b78b63c3c122144aa40c56fc3d7e1f9f0aab87b7c3e9e0a770b87832fc2d0a1e850e92859bc195e2b7f3b80dec04513e309f2380c346486017b0198f8877cc3f163d4921808a0fc628a2f5ea180c27ac613e16f314a25b40617421d80a680c552461561ecaaa80c204c6de1650195bf8edfc172616831dff82974183a214338008574c3ba615630af68264c6ec2087f053f8577c199e1f0f062f879dc16ae0ce3055e874942d0a1e850f3782abc593631f1133c8e96c3ca61df305f28596c3b6570018f2e85f8c163a099305c48758c144a0bfd065e4effe155a166d0b4287a144efe1e6f043f829fc177e15df066787c3c18be1e7705ab82abc103a1d250ee98b26c63e23a5b0f29877cc17ca1f8b05558f524172a1565184f8bd7a4eff1d51126e4edfe6cfe08be95bfcf9fc117e1d511ebfc5a1449b92d7f8f2e855b42cba0a5d10a18c5fe3d060983065e4f9fe18221f0f1b3fc5a143aa23a7f9e5585ac254ff1e5d05c985bb42bda169d0ae68574c174617e30b3987a4c144a09fd0e9c4defe16da1df105644eefe18021e5d05c9859643cb21559046287f142ac6238694dfc56a451ee0c85055682db42ada166d142f8f8fc597e1ff706088233a597f38bf06268b8fc2cdd38bf8400831343f3e15570f6f87d3c14ee170f065f833843bc22ea10ec0878643bca16090618858743de639e70af44f8fe189a3bde971fc5a14411d363f85798ed743b013a3f8b648a0fc781e223f85c587e2c2de61df30665857cc4fbd283f8b458562c2de617f305798df7e3d9627df926f832e277bf08cf0adf87afc3f3e15570f6f87d3c14ee170f065f87494613e289f104788d1c3d0a168505be832bc2cde0bdd19af87d6445a924df8400858e469420bdd172e876027ebf0813065e4bd7e66be3fd913afc25242a92160919954cd7e2d920b8b0acd8316c2c523d491d2d858243bca094904c5877cc15560d1b05ca875943ca61e1d05e1876cc124609e31c2fc750c17b9285f8b648847c119e15bf0f5f87e7c2aae1edf0fa7829dc2e1e0cbf104787a142d0a0caf0b3787494563e309f144f88d1c50c22c9b05be858a47a920bdd0b048750c12923ff118b04a27e160635e6984fc5b2413d61deb0b79877cc2d16) (ReplayFast.packedGroup 6 0xb5b2414960a61a2216110ba0520a61802668905ce9a6242e927f710ba0938443b1e08852be4d8624a76167c9a2e485c14e7924549042696ac4ed1173c9860091524109a0d110b0885d043cb6095b059396ac49662165ca2e4d0b242f1e1f0529d897b243cda1d6d0b6787d3cb7a229c8af64c3004172645490426834442c22174105ad9f524560a175b053994b262bce62c998ee88382859367493464905c4d31217490f5d85d6c170e08d50472915c4109d68c98642903243ada1f4f062691522819345490600821341a2216110ba0905c4fa91674986009fdc4cc920b49064291524109a4171068885d04fa931e5b05ad8256c2eb615871070995263ad208d4a2a4c7ce4f2930ccb0b6587b2c2de61df30bf98566c1a361e9b05919b9262e460a930649832cc64916649ba248752482e24a492cc498622949308850ec782b9416a208d510478761c2b3a47e0a624c29ec16d17449a3c4832141726538904279f9c482e208d50b3487b9415920abb04ad87b9c2ba608b30f2995e268a22159ab3c4c332c3e7147898ac382e1c12b6175b0f2d87aeccd1153898af88239415921ebb0bad82e1cc2e14d898be58c9042e45558985c9875a43dca2353042e566262a9a0cceb4c4c25c42be2084f0a92911c2c3137f09224496ac49d1274f1254453a263c527689be1094224cd130c01066482b24fee209f10ba052a26180220510bad82d6c3d760cc905649fdc42e821df104278549485e1448985569a224e9e24f70b444c78a4f84243092844c7aec2eb64b3110705fc2617264ff10f149d424155a7c21218482aec3d76095b0bad87b9c170e20e119009e42286130c01066482b2413e265710ba05d426a4e25a090427854948c1179098eb482fb443216909860082e4c3cda7de10ba0827c415926811055d89b0417da095b058e8d59a8c1316633d04d9f4415255a098af882394164a4171046a8561c3b0e0b8704ad8756c2eb61e5b0f7d87fec3e8e0a7b0b6387aec15921e6d0b6796f442e4609430667877b4e0e14ff1ba7893dc4b5e245f10bad82d6c19761ebb20f883004d3e217410ef882b243cda65f10bc4898f4abe31d510667597c63e120a4ea2f8c24ec2f763b0aacf8c78c4135169f1860082d6c3d7617410ef885d2283e37f710b18856c42c76095b0edd855ec3dce09a90b0a8bbf2b5e3084f0a92915c48da252f18ac385da470a142f1902885d6c3d760ac904b8911c2e9e332010f7382f9c12b60adb055d821ec13521769211882ab4946140f18fb282352fee30c89052757dc611aa0ce50ae953dc618020aad102885d6c16b61ebb066482b2412e265710ba0877c4109e15250b31859143a56757184f982b2c3e7165718544948c28ae31663054982a6c13e61d2b062282994c2e308d520b8c2054149d7e71843193ac4d0e20a92a738c32d42eea0bab0fd585bcc3be6159b068d8794c3b860b22a938cc804c4e31ee70af382f9c12b6175b056d858ec16b6087b3dd8511c62cc67871854985914d0e30a9b04f9874aae0e30c0133d882da42e920cd1056885d0413721e61053085812cf630a69294851ec613720d04bdd8c30042b621db10b18878c45a7953b18bc79c4c4109a5eb1190087b9c2bce095b0bad858ec15760b5b2d5883324159271b18600856c43b620a61061085d02bd637ab10ef299ac29d631525043182594188966b1ab1885bccb4617ab1a55896ac63ada0c4d0fa752ac62d9257313058858a42b5220510bad87aec159209712c588794cfc6268b10415562c62b3668b18b79854ac149e22812f18582c62f16084b04f98202c18561f9b3b98df8c43ca557318bc990cc4109e73310af89a04496631ded06675ccc640a2175b11408293a86631525043182594188a152b0e9585bcc13e61f1b054d82a4c3e261ead0af15c4c66d820d1b0ef985b2cf4617e3185e18ce82bc63084f0a92938c63cca0844bb18c7d443b61563186659e8c2cc63153b182e85972f4630b250f9c568c610560c311840528c6199208892918c7ab42d9d623194e487d3a846332010f738579c12b6175b055d82d6cf062483123685e0c63cda1d6d05ce9674290630c01066482b242e122880a018c54943cca0a93064982e5410c616b30f2959f463d3617f30f6587ce2b7a30d1b3ee8877cc2dc6217ca9e8c5df417b963d18f298998417b97dd18f0d8346c2de61df30acd85a6c41c965d18fb2826e28ba31ea105985e74671ba0b30ace8c79cc11e60c550f2a875542eaa17730ece8267491a16ed18f0d8e7242ff176d1865a95442ada30cf504d082cc28da308010b6487e6414b21e370f278213c2a4a166305498326c153616f304f982e2c3a5616290b7885912b1a30c9b130485a6a91a30c0105c995e44faa27b510ae987b9c12b6163b055d856c43b621de933f05ed463cba0b9305218590c18fe53518ea882c345f321db0bea8c7974c2a21d3d059e82e0c2bae1e3f0ebf826fcf3220c830f68878c4cb22176eb0a8c30043cba0b930ae9883543dce15e704ad85d6c2c761d3b055d8551c3cce0b5b0ad887b4414621de90f1885d24101268510ba0859642ab20a3d0bb182312d0a30c010f2e833542baa1dd50b2b824fc14de09df0bef8bc2c5b0557918f2e82e4c2e7a1f3d046987f5c167e0bff041e85dfc3b7e0c833f489e6443da21e310477996462f861f0515115e646180215b10b1d8256c3cb6157b0ba085c2414317e9185119f2442cfe1d510ed8858ec3c76095b0ead87d1c2d8e0c67056194a46181a0b0cb148c26e410460d04be48d60442c761e3b049d8256c3ab6175b0abd87bec2ff61ebb3048878c4be220a18b048c56e4e22217492f88c7c24133d6f1184718dd829e2320510bad87aec199217e905f496c4614ba08d5065382b6c3f0d53118bc38236c2a7543119a288548afa231e5d0ffa9e4443f7a0cbcba88c5fa414b955118bba8af243f554511971c87ce2f2231e5d0afa877f43fe9491191a985e22e22377e10600544462fe661118f4d82a4a82231ead065f5f84644322d88af08c28e42c72)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb96a582c2a5418920844a982c326c3d3616f30bf982bcc3d966104a682c27ac2b3664b8aa82c200413ae255d0f0d8346c2de61df3057985b2cc20b1d810ef08aa02fc0b08010b6485ec410e20844bb02c54ac3a5616f304f9827ac2b360a9b393c52816100216c938028260410e20cf7240294ee4e7727405866587b2c2de617f304f58566c3d367278a402df9c4a7717005840098fe42d0209d729dc832143e720ccb0f6585bcc2fe6162b04f58566c3d360985371c9f9c43ca563f9b6fc832143e722c5112ae5b7e62d9253b9267c82d74190a1f39066582b2c2d961ecb0b79827cc3be617f305c5858ac2b36161b05558346c3d363d4904c28324c80627e710b148794c2fca0cb305ca8248c2cca1742a67cdfde47a920b8b0fc58212cb57216f30ef98202cfce20c9b0ef587e6ce4f17f79840085b2482f20a93064d82a6c133616f304f98202c15e60b8b0b25858ac2b361d2b0ec582614fce20c453c388794c162a1e650bb8858a43b020a0904a487c84123a15e8a0bcc218c14c6527904c2939e62c561e2b049585bcc3be617f3064d82e6c17d67279b71c8794aa4f316c927dc8324c1936099b0b798202c171609eb0acd8316c3b160bdd0f2987b0c89720b150f3285e143b6616290b74859229f737bb9057182f74d77209eaa3dccb1843b757bb98f298566cd77316f306659cee6190a1f38a9dcddae4190a1f39066585b2c3d9616f30ef985fcc13d6159b068d87a6c15260c932f5c8794cc3730cb305718a0a412455eb985e985e8ca7a20922bb5cc247c3e4a1eeeb35cc2e4c3dce1617255456ae63f161df30f1582612e5737de10b8e8ac12c5730bc10aa450ae62a7679a8be5cc7e2c10961df30405877ac3f3664b9918482f72897308010b648324c19360a9b04cd85bcc13e6080b057982e2c13d60c1b0e958762c188a08450531875c42ee20bdd0b14876043d860a090f7e82a8412916d39840085b242d660ab3057182e5417ba1e650531858a4f0e217710ec08282412921f210af45b8e615260c93053182b8c17b96639840085e6410b20c59052c8225c3c6e0b4f0be785d7419ba74d90ad49af64190a1f39066582b2c2d961ecb0b79827cc3be617f30acd8586c1a361e9b05278324c3e4a084f3f389a3643ca6166533ac5af662d920b93266c832143e720ccb0b6587b2c2de61df30bf982e2c2b365cd905558346c3d363d490b148794c15260c93045985f9419660ba305ca8248c14ca0943046a8561c3b0e095b0ead87b9c3fce15d33e6cc2fb43e655cd9a0b89dfa42f1d4cd9864298d62e9b30c852c6c553662c0e0c870ac287f12f1b31587046a56366f6b24b58b46cd5e243ca667890b7982e2c7a924f590b5999f4419254f5985ca82aac3be66ce8b3acc32cc8eb3174304915ed66fd52084f0f928293a96b379590bc797564c6b367d11b3850d662ba60915046a575668a2277e8b6acc561c3f0e095b056d876ec194e286cbcacc300491326fe905b099a64bf324b9905329e16419260ce30b718293c2d9e08150536823542b0e095b0edd87c1c2c8e15c70be3826a42e9a15890b8e82894195a0c610a9c879d2f0b316c9064d8d1e42de60ba905c5905c42c5252f1046a57e663ca6159b0fcd85bcc1016168b064d8212c19263d49298c52e668a220b8b1ea499f4415260c930b5985b8c172a16cf055589e9414da1df30fa78262c2a92094906668faa2c3330b8b042585bcc10161e1b064d87e6c74d20b22b34cdea642fa67a08bd4cd4a647a920b8b0b798326c6ce152998b6487e8c15260c9b0b4d8266c68f216f30ef98202c16e20b8b05558762c90314899be8c9f9c4109e7819238c8333ca0320a650fb28763c2cf275710be551c6616861d8f066787d94a0314b19841985f4c7d7153198b648a5144a8a0948be8cd5464f0327518b68cc324c7ce20b22ba8cd4064199d55198f2e82e4c144617953c0c99e242de6159b0f29822ccfd52084f0fb2833942ba61ee704f38779c17ce095b0ead8236c15b60b2704038599c3bf6087b052e826e4135208192a0cc34142c0a080304115e066109a4548ac0cc22cc2ba568198bb4858a290331629137482522a0332f5104d48585452a25b10aff4d9fa418016fe9a4f4915229fd31e1b31185dfa61056159b3b9859fa62b621db10b188d672b7d3159b35f4cb1e416454be98afe832f2e7d317231aa6859e2c7d316c9064d8d1e42de61d713710537a63ca6159b0ecd85bcc13e60cab045587f94172949e98426955a42f1e5b6904d485da4e9d21d8f062685b243e9e0a6d0b679baa42c52156518859b3a43be61fcb05cd829e410d2220ab674c5b2c3e714ce996058882ae9d30ccf05c987d443b62163b0f1d854ec12b61d5b046d87bec3dce17fb0bc3856e48da21f65046a833e4122a08c30ae956da63b76095b0b1d856c43b621ed10bc8831343e9e72a90ec787d44199d55698600917c42eb60b5b0f539f6a4ecd209a90edd8256c2c7615b10ed8858c4abe21740bb34c30043cba0b930bb4858543c6271a90ad8858ec3c76153b04ad8756c11b6157b0f7d87fec3e8e1ee70b638789c114e09b90b02834142d860803065e91b445dfa0ce50bf4879842ba60c5d0ba0822cc103a1d350ea89f744181a092304a183432fb5379a90b1d8256c3b7609a90bb49c6a43eca46d0bcd4c30042b6258110b1885d02e35316150f1882354a62215b0bf54c598c11e27870b754c2e2c109616f304058326c3f367aa985498324c3f466f28a554c59cc2ba572a9853685b3cb1527e310efc82c5414f20bcb0be585bcc13e6159b054d88392b153082b061585bcc13e60bcb064d8766c5e020c933794c5b8c3ca54f29b914964a4190a4549042695f24b65341e10b4285e3c3e720ccb056585bcc13e6082b0acd85f2cfc621e530eb29fd828a531f650bad8f402b2530c8520949152292531e1b064d85c8c17a60a92a094c3004109a0d110b0885d0416b6175b0bdd8579c135232012d5889744199d72298600878a4cf921e550baa8c8043dce15e704ad85d6c1576) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a706068c8042ba60c5d0f0a87c7411aa09a9385a82b9415860b0cbb5ac79741646092306268250c16861fd30aa182f7416fa60b52a5a82c3c3fee170f04079dcd43e1d54b59ea496554100208f10f228573415821634b85ac7d442ea209e4b05ac7974192e16570aab82d5c3d2e7735a1f287d442eb61db10f53858ec3c760cbd04ad8756c3c6a43358fa39f4d62d8e2450ae9ac2e4c9cf276052a2a95954ba2a49350ae99eb5411662004a49ac5b24f5aa16f3057982e2c2c9609eb0acd8316cfa4a1e53054d85a6c133609f30ef98202c2ed60aeb0b0d82aac1a361d8b04918250c93aa6bd5064b8595c2b92171705ab9cb1487ca15ed0bad82d6cbfd2163b0f1d8256c3ab61f470b63830343c1a1fd51e385af562d924b151ea49e7542e860a6304de93c54172a1e650b14824743b660985369c5e7562cca0b950b3193c5293ab08010b6485ec43f620871051b9a1143c920a9525829b4943b7a0b590ba15eb5617960cab050d8786c1936092305498324c14c617430b329935491aa0b593f0259356100216c9054887a4416b20a78a46ac5b24962a4d550f298766c1736179b0fcd827cc3be617f30405855ac3bd61e6b042582f74101a3d49067e82e549bd209e90f7487e329aab6e390b59877ac172a45558ef987e2c7a91595584008d1e4129263e90bb888baac2ab1d5b0ff350556164e08a704ad8236c3b76153b3dd8559563dce15e705f38256c2eb60adb0b1d82d6c10f615b10ed8878c41352175105678777cf761545586078565c3e6e6855047992152d0ab5d95242ac598ca0a97055859385972a0ab0b9305498326c2d3616f30ef982e2c2b360aab1ea48794c11664f150ae982e543dce166504ad879bc5f92152eaecad9a54114e08db0a9d876c42cc60a93064d85a6c2de61df305c58566c15563d490f2993c54172a16650f3787d442a5d66958b3185b2415260c9b0b4d85bcc3be60b8b0acd8316c15560d1b1ea48794c3b864f15059182e54189a1e650b37879bc2c5215ed048e859743b660a6d0b71825ba9e2b16c9058a85f94c549671585c982fb42e6671a904d45ac563dca7cd8a58ac2c3c3fee0c0f36f285c3cf22a5d15b4f28298c15260c9b2a8ac5bcc2b3645158ee18794af22b0b933a0a85bcc2b367d25320a8794c2d3608b30ef98346c124609430ea18203c3e1e1f510ed8858ec3c76095b0ead87d1c3dce16c706068574c2bda0b0cba0ac326ca82b16630549590563cba0b9304f58566c17ba1e5305be8f3a4116609430f8790f942eb60b5b0f5397fa4197a163b0f1d878d412b61d5b0fa387b9c2d8e3658a1f2c24ec8be25de58ba8876c2dbcb46e534f2967942de609eb05ee8fda4639159e58f0d8c722d3cb4ee50f298566c173616f30ef98326c3bd653d1064953b963d860cb305ee9a094192546e5853182a4c1936169b0b79877cc2b360d1b0f298770c63915ce5a8f08336415714ce594649f84488ca4e793a029d814d4ca6565051b94392e1cb08d90ec0543962d92166305498326c2d3616f30ef982e2c2b360d1b0f2982f0c17ca092336528257419b2237913149cee418625e110b14833c4130a4e30b2b2d6994100216c904388b9d4d08a0a9525829b4943b7a0b590b9c899e48cca16f30ae585ae4efd14665850d8786c8eb15a65acf089672d4cb08010b6485a443d2256a50b798326c15260a63133c8e46417ba2e29153c51196100216c90bc98259410c60a93064d82a6c2d361e9b0b79827cc3be617f305c5820ac2c5609eb0e9582aac1a361e0b0f659b4948b4a16910f4885f0c124617f90aa1858e417b945a5b5529a694d3c227deb4d2c5f0c124615431a6682f742c7217f9065c87ce4106208d9050855a961056159b0f2982f0c17ca1ff8b552c5b247a920b950ef298a96130a16290eb882912b94b0a7d0ffa5b2962d920c9b054d85a6c2de609f30ef982e2c13d6159b062d8586c15560d1b05ee8794c1646092305f282b8c3b6617430646824742cca32790b1482e542f721da919805f49613d6159b393c5b496100216c90bd8821c41489652585499a1c4148979258a9d856c2b24b08010b3182a4c19360a9b0b79827cc15e615cb0415858ac2b361d2b04c2831149d621645058a859943ca61ef10b5c82f0c90497c258f34998c43b616c258a929c092984b0ae30f295d0962d361df30aa582aacef89782585538256c3b4d68259bd8827aa904b275d0ec05c0962f061f830f5f875cc190616631a4c5bf16611e0922a7e2c76f4152577c58b6487ffc2b4a1dc90fe487c64edc16bc58b6487694130973c5843187912a78b16c90fb489ba2878b1d8b10648202c2efa099b06495d716fd8a0c93064d87a6c2de617f30fa5827ac3d960bdd167c824e4e7717ec5865994b142de61eab05b5833ac3c3609230b5e83044d58b72c50b1a85b32e58b1fff04f654b1613d6363cb162c5a2c13161d8b0b79877cc101609eb068d8266cc3720c92bc62c2004940a6e45052b85edc2c7e0881046e9dae4190a16633ba253d169a020ab8bba2c5b2415260c9b054d85bcc13e60b8b0fa58572c1056162b0acd874ac12720985062293ac4162a1e650b328794c2c5216b905e18e712e28b5fe90f1d8f6c43ab61ded0ba893122dc8b778505498326c1536169b04cd85bcc13e61df3040582e2c2c561d2b068d8762c988a0c8512ae53116c08a684504c283214b08a7ea92d8256116be0a7284b422c20042d9217b10fd885922c08b0a952fc29f814a7095f8584c28f524188a5b04bbc2c20042d920c8524c285ec43f620871067b90e14a70b0cb70f9285ada870b08633b0282114152a16490b458762c2de6080b04f58566c13367278a4c2c2004bd0a255d2a828346c19423df8af42c20042cc65b052f829ca147a921f8b2c70877cc19421de114435ca1610025c85065085684481e0ab8ae42c2004d10a16f306658aa043bc259e10ec09bd8412716885840082bcc3e961d81049c8778479597f05a98282002be0b0801057e888643c720c930ec087a6c3bc22ef8ad82c5e5c3e4a) (ReplayFast.packedGroup 6 0x38c105ee515763cba495d05c9565763ece515d1c28525763d4609a304c95457619ce16e70bad82b6c3e4e15bb052e85fa41991565d84c98564c10fa08e2bd2ece10415915a5d8534855a41592165d1bf087aeac4bb0b9304a982fb477e55c5d8bad8339ad8bb751104d4531763bd209a8ba2ec32d4ef39545d8b368304c3e59445d85349f092f0bb0b9331388dc44be39485d85c9858ec2a76095b046d876ec3dce178721ac826a2ef3b4d9d273855e763b760cc923cec256c2c7671b0adcecbd7418b96b9d9d9e833242cd271b131cec2e4c2a763e91046d85ccc73614d9d907b85dd2eb3b1e5b0edd89c02cb3b08010eb985c8c3c36091b068d85bcc13e61df305798572c13d617cb0fd585a6ce13a0a930649876f4e53a0ad50b6a85dd2e53b0bdd067e87b8c50ba15770fab94782d93b15df053f821fcd13a7dd105a18750cb13b69e505915a2763ae67dd10b915c276100216c90abc859e415221eb8af8edc6a411aa208f0bc3858c411b67924a38ec2994e63a75cd05b6859b4ded9731d8472917c42eb60b5b0f5d87a9c19ce2d7f3f76830042b625fe93dd8858c43b760bbb0fdd8daac2e82095b0ead8236c6f7e16270403877ec1372081d05c98597418ba0aad063987814187208bf05578221418be1e77320e874943e1d641da40e820043f3216cf196885fda903b08010b4187c3c18220cb9066585b2c3d9609cb0b79877cc2fe6080b05c5827ac2b360aab0ac5831acebda168104eb85f5c3eae4ded86268c7daebdb16c91ea48552412920b710b1485824a78a0b7f0abf8e96ac3db27e928f0507b66c120bdcbf76c30043cba0b930b1d878ec12b61d5b0edd855ec3df61ffb0fa385b1c3c4e09a904dc830343c621f1d0682858145dfa0c5d040185ecc3cc2081d065e85d043aa21d350eb1834343f7a1e92b7b6c30043cba0b933536878a43ad209690b34831743b621fb30639858ec3c76093b04ad8756c2eb61e5b067d87bec3ff60a070f6d8259c19ce09b90682856143c0a16310ba08db1cf4da1e930471855f43afa0b20bd36c797417fa0b38b536d17c413ca175b054385a1c16b6095b0ead876ec3c767bb0ba36c797417260a2304a9916b4f75a17950b9983174153a1e311185856c43ab6163b04fd8256c13721ffb053395062f75b71a9054e9f6b418b94bad859389a0482a953ad8a93976b4875b1d5b0aad5f6b62bda08beaed6c249c2a4e095b0ead858ec17767bb0a2d6c5b94e3527be120aa9e6a42c76095b0edd8249cce2a3bf2af56c30043cba0b9313c08974cdfea175b05ad8581c160e0a4704a382d1c3d4e17a70ab385d9c19ce77cd2396876e4de5a0953338685b943f020a3d0a9e8233c11aa08152cc6984b4ef196f2d85c98574c3c2a08d50fb29ba328e5b0c010f2e82e4c9c5a432d0ae987854939a08d4a196c79741726095306728558c11aa1d93040a984b42cba0bed3d168dd843b0a512d853e82312c25b08a720aa8236cf45a153b2630538b6ff9a514d0567905545afe08bebd16c30043cba1e5904ac87e04147a153d0467910b4e35208d504d4820543b762c612cc6510b617260a230bca85ccc2cba0b2704ad87fec14ce3f0abfe6c2e4c2ba61e1525e682352ef9b0b933d2694b342ba61e15046a9e734979b75cd0b938229c3ab608db0b43854ec13ca09690ed85d7362cba0a5d0eb487c74fe1979cd860087974172649cd9d698239413523e910edd82eec12b61d5b0b1382c9c100e165d052e831cc103a5fe90f2c825643c0952cd860082e4c3ba6514d0567905542cba1733338a824cc17da08d50edd8205412b61d850bed858ec3b6217910b688308414420ac51d9e82a0ce91a08850ef7859943ae67d4d0b518263c16b27ea8bea6c75cc2bbe1663054982a6c2d3609f30ef985f2c1a36255d2e9a82d6475b9514d8af685974164e08a704ad8236c3b76153b0ad8876c43c6227c8bd26c30043cba0b932c8699c342dca165904ac85564de1a08c50f19824cc4b221f78b226c30043cba0a23062a85dcc640209e73138981363ab61e5904ac854f4100e16671f855de3618021e5d05c98974cdfea748d2e469ba3412a6670d0b728596412b21f81051e854f4119e71a9046a82054c41a598d85c98597414ba15ed049987cd4132633f30f168344add1b0c010f2e82e4c2ba61e15046a82b947d221db13cd4875e43cb20a3d2dfa9f23611c60992ae46c2e3c195e415516bf5d23617266f0d05c7905542cba0a5d2f868574c3c2a1f1d046a875a4fe1b7df504d457c362bda0aaeb786d64342dca670d25868233ace1b41553cd4859742c762241338a52c3618021e5d051187e04147a153d0fb18560c3fea1f350af68aec42cba24a10ff3564363cba0b9305118574cc81a1e15046a82b947d2215b10ed89e6a4b02216310fa8828f42a7a08cf0f9a8560c12ea1df4b106c2c9c2e4e095b0ead876ec2ff609a905a885de2c81b0b930ae987854163a08d5052e82b94164e3e9104ad856c43b7659f0b7fac7b9c17ce095b056d858ec164e087b14c056fd617261e150bd987ecc3c0a0a5d163087feafbeb1dbb04f28256c150d4df5bcfa82a4c19260a631738517d6dc7279f58b818240c17b969f5b422828da93eb08010b6485a443d221ff8a0fad3394ba6a17930ee98259410c60a93064d82a6c2d36099b0b79827cc3be6080b057982e2c2b961f2b04f58342c2f961d2b04d585dac10b60aab068d8762cda4a697506078565c3cde1eb91ea482e542bca55750a9787d443b62163b0a9d8256c11b61dbb0f7385e1c640208d50572826a42ed21fe4aabac2d0c12f216790b6c8958414a16975860087974ed6a09c305ee82af42a8624350b769bed4a4ea15d505ea8595c3bbe1eb9128585e4412f22850a93ac5b24a8ea0b571ea487bb411e2162929e285922a8eb43e50bad82d6cff6a1db12ff485e443ea20c9705c787ae412f17fb585c98288c97696fb585c98288c161e1ff70f8790f942eb60b5b2ff492ed62c761e3b0a9d8256c3ab608db0edd87d1c3dce16870b638319c2f0e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7642ac31c332441ba0c24a431c2e4c3ffe0a2324518327c83460cc9055d87aec12b6175b0edd855ec140e1f07053387b9c170e61fd05be87b8c15c6097f0f298774c2ba60a150412823542b0a08e504d48227443423edd061199ae283471fff0f8485a2412fe1ee33b21854942fde22810bad85eec170e15e704d482e4c3ffe0bdd2741827ac2a4a16f30bf78786c11ca0b23046a832cc142a59c2a451d828cc3f970a38f84832248b8560a385be9688cd6457f23840092d0cf5c209250b98822e4166209c12970831442bb16b238f7182b8c3ca61dd322919d48c9a4644c30ea69a88a9a47552306645d48e159255238f5d85d6c89854523860082e4c163e0cbf0b44833241576095b0f838591c2f8e1ee70ae982c74142a08ad0512855843ce95a238aba9220ad447445d1f489c88e2eb60b5b38d85888e17260b870f938579c11aa3411042e5d08e100217e1057a85f041571782385649570c199168238ef88238a90470c0104d485e2413e208bb21d685d02bf871e5d055d856ec12b60adb055385b9cff057bc38f2e8796c19b6095b056d87d9c2b4e7f82a1e1c7fccdc7a080b0bbe8c47a9b87094d0fdf5d70e3e126b42aae1c300415127b42a2e1dad0c2e8179c3853982a72b38734610f295a70e2b7641c3056d87a0c2dce1592a0e1c7974157615bb04ad82b6c154e16e7065e8260c2b257ac38acd82e6c2de61df30f0d877aca7a20b22a161c79743cb60cdb04ad82b6c3ece15a718bf8564a89871d4d13c05e30e129a7630ac61c339ca0861e830ac95c30e18021ee70af382f9c12b6175b056d82aec16b6087b056483324f687174104449ad0e13e209a8a5a1deb84197173438b5a833d2a6871e25045282a949d06177d05918786c1a3616f30ef98566c2d360ae305498856419dd7143840085b242f620c71041482f24cc856e43845285ada9c876b5d06495d90e3dc616e3237e5990e9f060b230f0d8346c2de61df30535825ac2dd609eb0b4d82f74f0865442a621c75342eb63580aa21c2c94192564438eda830b288870a890ba05e10e19fa0ae30f7187ffc1a3a2b62a821c79743d4e0ce73fc1c32f42b26087d04c953e0ef70617230f0d85bcc13d655a0bdc1c770ca7060b9b0ef9877acab4153838f299560c16d6176b0b79827cc13d6091b26ae5560e3fa60bd30f665160e2a9a1e76bcc1c22b4199269838be38256c157571839ed89c6c2a30717150f8a9a7d28307568330fe82c94a9067bdca741d1bf42f2653dcab41c5c8c3c3616f304f582f74164a5c82a541c22cc3ca57283ae4191bf42f2653dd3e41dad746be15c8384ae9ef742f26689d2a41c2f4c3fa60a93054d827cc2ed61ecca441c2e4c820617a50fd28319410ae1f5f046a875cc3b0e1d5b0bfd82c94d606095d3e815ac0e8dfa179329ee90c0cafba563ca181c5af4a8057d0385929ef74f206094305a18297c2e5e1f51067c5e40e2e460d1b0ef985a6c19260cfd2bee8a172820708010b649dbf42d2209910b2b8275c2bae1fd70eb99900c12ba6c030b918346c3be6169b05928d9c4f7b96c0385929ef7417a65403b5ae82a4ac8074ffd2201c5c8c3c360d1b0b79877cc12d6169b059291bf419260cb3055982e329ffb094330fe87af42a8616bd0ea182d5c3d2e154d0fa8876c42c761e3b04ad8756c3e8e16c735ae939c4181a0a930fab82c342e4a1ded0b8b879b47b6161fd85ee827ac2de61e1b059182c94cdf976fdb87e824fcd4f966fda4949a7928dfb51dd2aee5ebf6f9fa1dc3317e8a17419ea5c3d236e58bf6196a5add2b1e5f3f61002603d371e82c8c15ea0cf50f0d85ad42de61d8104f5828d417b970fdb53e82e0c2f061f8304218310c105e0bff0a91875cc3c36091b068d85bcc13e61df3057985f2c3f566c250ff7995f415ea0cf5040085ad47171657d84008ce242d1e467d0550832d43b02157f046082b043cda1e790ad7821fc3eca1f510aa68a6c28cfb08010bba85b04c1b96a7d8eb9929f6d67a49bd2e3e82e6c3be615f328f0571f698fa4fbcb63ec5494afb94c7dbbde85df43d861e5305e99aef2f0fb0801055a8270cc07a0b230bba8786c2d8216f32fded837414d6080ca7ded5ef4ef7b6e3d28f055ef6977a15430b5e8794c19666bbda6ee85c4a977b0bdd0bf58202c3fe651e0a1dec2f4c3fa615ccaedec7d94be396dbd860099ae42ce6095b0f0b858ec3ab61db10aad8d672937b5c3d335e98af2a37b1f7d0bbe87b0c19ea1e53043582f4c2fe61e9b0b8959af62b360b9b0b79877cc17561e1b0ef594af6f6ba0b22b15ede2f419ea0bab0435980f42de617f304f587a6ce67a0bdcbc5ec2004817a15b50fbe980f4dc7a38b9057a502f617ba09eb0b7982eac3c360c9b1ffb82c8cb67a17932d6e56cf6164a69e4b59ed74f4a3c2563cb99ec7b0c2efa1e530fd185c4afa7b0c630bde574f615e615f30b79877cc3c365f610b91514f6173617eb26ae564f617561fab301e85bcc3be609eb0acd8346c9ab95e3da8f0833d2dc7b0af3321e857caec7b0ab505ee558f610021d730b918a1744af21e1b0b7982bcc13d60ab505ee9f0f6146a3a8aae1ec550c3d7a16bd057a95374c079643d8b79877cc3c360b9b3bee5a0f617ba1deb381ec77cc17364514b01ec2eac3f5616f30ef98566c1a3677dd9d2d82c8aafbb1d732dee88864a3c17bdd9fb496272b7bb51dd2aee85e4cfbba53dd85ee9a794d7d209eabeeedd7742d7a0a9326eed87b4193575dd9cb494782abbb1e53249485bcc13d64d0505ee82a4c7ce238c0a8eec566c173616f30ef98786c19361deb1c1485c8aadbb35811ae8833228dbb0bdd14b882eaab5bb6cdd05ee857ac3bd609f30ef98226c173615e3286e5b3762a8616bd1afc85c4aa9bb0bab043585bcc2fe6159b0f4d8794c19661712a86ecc9242e2560dd840082c8c3c3616f30579825ac3b021f210ec659d762c3a1628a3aec57a42c517b5d857a8cfdc19e96b5d864d85a6ce6bb16f30ef9827ac2b367d5d868d9b572babb09c305915b57616464d5d8ee18270c3ca6) (ReplayFast.packedGroup 6 0xd1520a5833241576095b0eed9852e2c621d60a0a5daa2c18017e4b860082e4c3d7608fb1bb0833243c660a61041c82ac42c761e3b04ad8756c3b761efb0ffd87a1c2ff65233057c826e2a89715f3381e9b8f288971e5d065e8258cdd164b8b1bd087ccc422e17e70ff38205c12b61d5b0bad876ec3ace16bb15c096e2e199255c3068952e2e18021f670b738256c15b61e5b0eb3856ec2e820cc90544832241a25458ba1059e62e3cba0b930ae992a2c3dce15e70bee8256c2eb61e6737885ba2e180250432fe19ef0c2eb60cc90ba0824ecd5170a61055852a2e18020b930ae987b9c13ce15e704ad8756c2eb60abb05b382d6c5702688b28215622e189a16beb445c332488860d12b845c2b24157616bb04ad8756c3dce0a7b330553c2e109a42f2bb85c7974d3863f5f04b18260c3b255b0bae7982b24157616bb0f5d8256c3ab6175b0f73829ec3fce0b87046a82c9410021fff2b0587e6410b20c59052c8225c3c6e1e4f0ee785f3c145e0cdd27945582ef016660b85c987ffc841615d339059282e2fda1fbeb905c7ffc16d217510fdf5082e3ffe0a15064f5702e3cba0b930511833e42ef21d333c085102e140a15b8bc05d30cc109a0c8504009bfcc15aa16d50acf858fc3a7e71f2b7f9ddfcc2a9a0a7ebbf9d9fcc8fe557f3a95e85c8acfe7154d062f51fcee7e60cf72d1187afc97e71e4d043f5cfce17264df305f68574c116646fd04ae9dcca9be70b693111967cc141a1f3305d19500ab3e71e772d119130c117d71f38aef879343bda1edf05b49888c2eea0a0d0ee99ac54c07a0ba32a6e5ebce13d6159b062d8bba417b972f385498324c14c66252a179c7ffcbbca1fbeae79c7ffc12e209f10af8879a414d249b30f7f857fc2dae1f770ee78557c187e17ef0a928598c15260c9b054d85a6c2de609f30ef982bcc2c5609eb0acd874ac1356176b05758586c1a3657b30426945cc17ba0c8538b9965ce12ca166524b9c5d0c79d1717384c282912a2e70abd0f2e82e4c3ffe0c4d0b5f921cc12ca16650f29826bc11661db10b1d878ec1276095b0ead85d6c154e1ee706238259c3fce0b47065e8574c3ec6791115d887cd290e70801060087ffc3c8a09d90f6c87604135e17213df085d02af671fff35d983214637238c118075aece3ffe0bdd36d985afc190a172305919b1f4a3796db38400855d4190a71330b9192c64e78a43bd0be0858d2936708013859962cc2a4a5cb32359902cc15aa09d53b59c598cad670a9317d8827328d671fff045182a8c3f260a93054d827cc2ed60aeb04f687b32b96717830fc18598c1526169b0ef98346cf2661e22ac59c307c3fde1eef20595c2ce10021f99052c9a6228167793323999b4ccce660c853b99dc50cc4a64e42b399c3214f90547338f4a8549415de0cb706779688c570215ef0bad883843c9a1deeb699c5b24134a1da505778598cca494533a441822faf267084d222e564ce1646515310028786ae2677bdd2741544ce2f120cc8b099c2e4c10ba1d690f3482fb411aa4d5304718574c3fb20a153970568ce18020c890f30824141a29523386008796c3e76174106449cd4c1a294c3385c982aec3d7626c104ad85d6c14e61ee73164520ce18021e5d05c982b24199209f10af8879a42e82165d107083224164e175b04ad832ec2ace0ce72821876ec3ff61e870ac99b34c13fa735304a983452cba70b870fc385d6c15b61ebb06539e972e3a716690eb49a042c3a71f350afa5074ed5a6175b3111879a4159216bb0add8756c15b609670b739f232d5a7156706739f232e5a70b87040b823543e660c150af685c7ad9a71e5d32698264c2fba08e2b269d410cbf86175b0564879a4c44548d38bf292d4ae1a71f67067385b9c12b6175b056d8796c3b7609270f93856ec15920cc90f349ad4eab862996a5a9c24743b657353860082b24199255c324119254c14c20904a6a9c5aec3d761d5b0bad85fec3e4e0cf90ab48217292a70c010f3085e22a2a70b230ed98b46c3c357e538b6482d0c2e461e1b048d85bcc13e60b8b042d858a43dda0a32a529c796c3b76483104d45894e3cba0b930fff8338ca6867ac330498290c3c8616d304ff9264c2d3d6853866482aec12b61dbb0ae385f1c1352174d37c9c5c742e594f9384ad8756c164e152714cb51e4e180215870ec382e1c12b61d5b0bad8796c3b7609670f5d8339c15920cc904c99a08c2e82170904d4857c411c54993b84995a4cb44609bf30fe87b8c3afe168906649310c3d7556938f2a987f42efa0afd0f7182b8c16461d7f0f298346c2d121df3066485b2c2d761d5b0bfd9a24c3b5e0b4305929a272d1271f790eac9e8c2e1271e6d3c31875fac1277ee3062a9778c9e255f1385649df8c19914f1385c990f0cfa2608ed06769658c113e61fd0f71879fc2d120cc934c185cb2fa270c010f2e87ffce2261e590aac82f3c640209e70ead8593c110e1fc4b889d5f8cf82632010f738579c17ce095b0bad82b6c15760b5b043d82b24199255c33bf19884ae42748310af8826a2c42761fd0f7187c7af8271fff064f987f417261fff0f7182b8c12fe1e530b448774c19920abb04ad8571c2f8e1ee70ae982ecc9fc7174d0b965df8eeb862b80abf1d87f42efa0cfd0f71980f487c61d6d0f36832fc3eae5e3ca1f1c7ffc2dae5d62aef1c797417261fff0ed1877fc133e69e30f369e18c2efd69e3b0fe87b8c2efe168906648837410497ee38f2e82e4c3ffe67630ed18334c3fae1dff3bb1987f42d92177d057e82c8c3c3616f305c5820ac3dc6099f0bbf85a2419920abb04ad876ec3e0e08250af283054102a09a90477856a4100a0c310b145dd8e3ada5a230edf59d8ea2c659630fff9558c2dae1fff30fe85df419fa1ee3301e9758e12fe096d0b5f9e1f419e955638eb6879b4b4467863065f5658e3ffe1f7f0f369e18c3cfd516385c987ffc84c61f6d04768573c3efe085d0f9385d6c3d760cc9044f85a2445021e7f05f785494ec85426386008797490c61e590aac8593cb0c616890f679e18e164a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95b055d99fea800f0c010f2d8571c2f8e17410ba682a243e5967fb860082b2419920971053482a242e821e5b04ad8561ce79608d4aefdc79743fc64b8b27bd832f2abf70aa70f538569c12b6175b056d82aec2f760cdb3c11587ee18021fff04bf985ecc3b654fb317d87d9c19ce16e704ad85d6c15b61e5b049d856ecbef562fb8fff85ab42d7e1e830ac98204c193d74fb8fff9370aa9f70c010f2e95dec9ef60cbd05538569c12b60adb0b1d82aec19b65f7b8564938ac19914f7b84b19beac1325577b8600879743ffe1f67047382b9c9716095b0ead8236cbf867bc3055387f9c2e8e0cc90ba0832f47812096104b187ccc2d5a1fbd05fa85afac2f70b9304a9999ec2dce0adb0add82b2414d27fcab33dd4eec18021e5d05c987ffcf7760ac90664857c42d5a16bf303d8260c2b261d93043985f8c2afa08d52e7582e1c12c2175b05a382fd2c0f71e5d05c9832f4154e095b0ac38799c11aa08e304398264af7770b930f5d97f0c2eb6087314c854eee3ffe1de30ac987a0c2d5a16beb6ddc30043ffe1e69056482aec3d7615bb04ad85d6c15b61e5b0be382a9c3ace1ee705c385b9c2e8208d53d5d825fc84167b3abd5dc2e4c3ffe0a89295d9282c2ba552bb8f2e82e4c10e60a732fe18564c3bfa08acba5dc27c415920abb0b5d87aec2b76095b0ead85d6c15b60aa70f7387b6c14f61fe705c385b9cba7608d4b39dc7ffc19a21fbebd9dc2e4c3ffe15d304998264ca93616ad06899dc2c2d7d5d3b8f2e82e4c841615d3389d832f412c64d5b0ec9855a414fa327ab89dc2e4ca9360933142b504ee18020b93256d950ec170209f1056482aec2d761ebb04ad8756c2eb6083b0f73829ec12760b87046a96d6c2ba6743b85f68a15aa8770b9334359a56cc3b60bed233582e4c81d670d32a4d878ccbfb57fdb8b5682dfabfb7154d28ed8300493b617413e6d829a416a20ac9055d85aec3d76095b0ead85d6c3df60a07049387b9c3ef60d0704b382e1c3e4e09b9054e984ca93b71e5b27c98556aa3b716890b8f5876e172615d33cc58579c8bd64edb8bad8ae02edb708013d708760411b20ab8bd6dd6c2cc6560c85226d52b6ecba641ab046a827c498660ac8be6dc300419120a890530917acb5d60bed3cc55136e1802555b05c0827c415920abb0b5d87aec12b61d5b0bad820ec3dce0a7b049d82e1c11aa435b2dadc2e4c12a61e153111855a4c6b70931055850d6e172615d305f68ccf416d14d5b84b18de843e65555b85c9906ac109a686b322d9a56e12a65dab0ef191e4c83a608d50af8828543c2a0ac9055d85aec3d76095b0ead85d6c3df60a070fbd85fec1a0e0c673111856e43b0a15690ef69702cd441645ba33582df481d60c09382d828bcead5705bb02d9416e2a9a0b56b02dd9a6c13ba0ca30551827dcaf361d4d0adf55e6e18020b930aba9866c16fe0a89386185d042ba61e5b05ad82fb412b6175b055d8211c158e1f67046382b242e6a549b0534878cc71ee0a7eb0cdc32d4185a1f6b047585bcc13e60bab0f79978f2cd370b93314d8ae042d12175b0e9387c9c2bce2776b14dd17acf3161dd3054f85adc2c3e091f2c4d5526e66c21e5cb24dc5d0410ba2c610f2d5626ecbd60c0105c99246c2e4217412e758796c16b61fe304ad85d6cf31642c3055d85dec17f60847056387d9c118e0bed0564820e42e6a09930534878cc15f238f7045f877bcc8360b5905575246e18020b93240d87f8c151241d30ba082fb43cb60b5b21618256c2eb60abb042382b1c3ece08c7056485cd413260a690f198e3dcc0361def38759906ea89651e13e7e82ae43b862ed6a40dc3004b9d60a612b755806e18020b930ff182a242b26099320e985d043d0609330f198796c16b6095b0bad82aec108e0ac7046382b242e6a0c0d053485c34117d65eb8492833ba8bd70b930af882b24157616bb04ad8756c140e1ee70683876142ba6156306625dbae3c9a0bbeab75dd3ac15921e69053496bae1562163b0a9d8256c11b6092704538a65af9d7154d045f573ae180217411a9c85e22e9d70b93055d87aec12b6175b049387b9c3e4e2776b875c200419b208d91e20503ae18020b93066482aec3d76095b0bad8796c2b8e17c7049387b9c3e4e17410ae982fb410ba0a9d0ba687f8c2cea1f2cbab5c200410b20c590f2785f3c149e0b9315c085d6c170e15e7046a8574c102a1dd30bc79dfa42de61d4d27f4519ae3cba0cbd254582a9c2d4e1ea70ad382fb412b61d5b0bad82b6c15760b270a9385eec19b60ac935a983322d0d71e5d0bee976ac9516096305f69beace1a60992b7d5d2e2c6f421f33108b85f9c3fce081704ad8756c2eb61dbb0eb385aecbe265b8b0564576ae172609533269821cc3f6608d505c387e1c2eb60adb0f5d8329c15921e69042e506ae18021e5d05c996974cba64211046a85d0498660ac90664857c43cd20a61064482a2441c2165d0bad82c9c2e4e08fb0f538559c2ece095b0ead87bec3ff61e870bfd9bcac2fba504304398344ade571e5d05c9832f46ec208393788878cc15f2095304dc968cc2ffa4832b195c30043ffe16d70fbb8773c187e0c853b15823542b0e0b870bc38256c2eb608db0f2d87aec2a760ac90664827c49c570a692a155d8ae18021fff3845825c413e215f10f34829a42fde642b05538569c12b60adb0b1d82aec19b66bcaaa15d052c2e81642b8f2e82e4c8b160953222585f74ae967fcb0ac9877f4e7957fcb860087d9c19ce16e704ad85d6c15b61e5b049d856ecd79717411f9882ac2e7971e5d05c987ffc3d060bfd04fe85afc124a5acb04ad85dec17f61f67041c8264c17461e33057c826bc2cca0b590f22854ac3a5616f304f982bcc159651e1055c56b2e18020b930f2d8776c3df61ffb050387a1c2e8215852fa58758415625a330f1d824ec13721d5b0bad87dec2ff63761041c878cc15f15f4b8600858c414c25863068a55d2e18021e5d040987f8c18060a030bfe9d52c2e821e5b0aad8256c3ab60abb045d944caea977e4b0bad824ec130e) (ReplayFast.packedGroup 6 0xa930649937d410c652378b718a9e2c46f09c31b5c508de10025cd739eb9e39cafae0ad50b6a858fc3dbe0bdf0bba96f441756086b0b9185bcc2fe6159b0f4d82a4c19260bd3379455f5e8fae4532b3ebdd90c9c8547d78aa688144adba3b3d1ed89c88ae7af65d710289cae42eb61ebb056483324ab86479d0edd5575e157a0cbcb2ebc200418026cd704ad82aec15920cc904b882224151209a90bdd85d6c16b617410ef89cb5c15aa09d50f6f87bbc2f5a76b2b96bd8b5c2f5a7ceab16bd688c2bde1ebf378b5735ebf0e54d6b66bc76ec2af67f5704d45535ecfe620512b6e8ecf42eb6097105ad87aecda6671b11f2c9294afeaf0c010f2e822242e3a0cc9342982aec12b616470ae385f1c3ace174d05968300cbaae16610f3a5755e143221a124cb5355e100216c90f40826042f620c710614833dc13ee0a770bd682c94190a7282bf2bc753489866e579d9e95b742eb60b5b0f5d9c6c4d73a163b27888e14294af157735b39d90c19256257856483324af2e4442ae2bc753440a2175b05ad832ec3d760a4704a382d1c1592405706645c15e16462c793d795815e3d5a5bd0a02bdc60caf2e5f978600879742e82096137b355e5e18020b8104909e4442bea0975044485a24ab8647b9380850e5e2cc61deebecbc200415aa09d505ef87bbc2cc61ead2b595165e2cbe1d730f569b4cad32f79c305c95265e182a0912b8cbc78a42b521d73294b5065e10025ce528f082f7419720ab90f1c9c392cd2f15630ae951a5eedb64b433d70878e415720cd905ee54a5e17264ce70532859a411ca0ae50f72825a415920abb0f5d8256c2eb61ee7049d87c9c2ba608b32f0b93c5c3a9a71d2b78bdad74e5e54f178fff87efcae2f094d0ed859c5e100216c911d08a1842f86162905918779418621e1b058d85bcc2fe6082b04b58566c2d5608050f2982e5410c608e90f8985e3415fa0bcd05d087ed2bc2f1fff2e0b956243dfe15ff0b6b87ddc3b9e155f061f826bc2fde16bf044293c2c2f5a5fe6ae0bc7ffccfce1eff0aff85b5c3eee1dcf0aaf830fc12fe09af0bf785afc110a4f0b0b5697f9e2a4a46fd04ae9e40c16867132b3f3dc74c109a78e70642820042d924de72f738320415020a290beb9040c2aad4de7840082b543bba159f0b1f874fc17be1edf0f9787bbceda2745d0a9282d0ccb395ee7b3f985534f5ce0ccf23739c3f4117d46e7867b9cb9af5cf15dd05d78307c2a4a6c9cb973c20042d9217b10638832dc2a4a7282b673d59743cb94ce7bd6d9dc1cc6ce736724739e39ed1ce17ad065f5a39e2b5a4110a473d6d9ccba608d53db382b2414d2476725b35bd9e2fea15f5063e87cd2aecf09f3040d9f4f28ecf1e4d14d85ed9e98665b678f2692d9ad6cf1ead0abb52d9e3d5a0bbeb9b3c7ffc3d5a097eb1b3c7ffcabf6422732d382a24f0ce08d50af29659cb4ce506727835659eecce09f1056485aec3ab60a7b303382e4cbf4e743b04398574aeccf0b9327439bb1c2ba60bed39e35699e13e20ac9055d87aec12b6175b0f2d820ec3b76093b371387ffc9e0e1fff26e19eec2f0cf0b872b4385d6c13e21ebb05645419e9d0e7426b033c7534d21140678f29899e4b7d15fa7b9d3878549d0e09f1056482aec3d76095b0bad820ec12766e26b9d3c2e4c3ffe15d33763827c4159216bb0ead829ece8764f06b2d3c2e4c19920abb0b5d87aec12b61d5b0bad8796c3bb61e870ae385f1c124e1d67053d8259c3fce0b870f93823542bca7e27261982134a94e74a70ae99bb1c17da40a6ba53d321c172554a785c98338c10e615d30ee982fb410ba0c1d0f169fc9c814f09f1142b5fc9e1802174123e397e1cf30e7f873c93857c4fa4e1f630f998250c190a59330b91954543c357d278f2e85f7412260815229387c142f865932a293c5eb42cdd79278f2e82da4824e17dd04898771411621d60a093d7f1c3cb97e278fff9389c9e0d6e2784a898d6a9c4f462705c99321c193a4fe2a313c2e4c3ffe08730ae99d09c13e2673b250582da2844f1ee738618256c15124c27855d83322e84f0c012be3833241576095b0f2d8571c2f8e09270ba0831d4193a174d059657f1e197a161305019852c1a2957c78fff85a24193d47c785f69cf1c199216bb30aa90f1ae78f0c010544854b4c93543c7860087974157616bb04dd930cc12b61d5b046d879343cb60c470ba385d0418ea4c47065e87cd42bfa0bf4b763c300417266547066482aec2d761ebb04ad8756c2eb61e5b0f7d87fec140e1e87053387b9c1a0e1fe7049d85d042ba61fff2aa393c1c18020bed3fa39001c2cc20ab0bfa3c30043cba0a23053482d44137240070b3a859842ac20cbd0411824141a2a58630ac282d8c3e66097d0b625351e13860ab504c65551e18ea4006b2a3c300417261fff054485a242e8270c30f2d82d6c2ba6095b0bad8774c15760b270f3385f9c159209710af8879a4193e085d107083074109a1d4d3c235711e11460ca30f895311e3cba3c0905fa821f43f7a6b14bc23de61cbf0e7f87282385eb43dbd5047a02383214df0d40478bd687d3aff0f17ad0adf57e1e2f5a1f9eb7c3d161c3ec66b1504a185c8c3c36091b0b79827ccc30e1d2b32c38aec4164a17ad0af7832bc18c61ed90b3287912cb0f17ad045f5161e157a5986bcc3c5eb43d7d5987b0c385bcc3c360b2304e19a0f2c30f09eb0acd82f743ca61ec33d7953a1e172608733d4355a1e18021587142082e1af50f0b933a438332415761ebb04ad85d6c2b8e17c705c382354990f0a7327f15d21e18020a890ba08796c2ab6095b0ead858ec15761587061d82b2411aa0a690f0a98d6a9e0f17ad0b5f5dc1e18021e5d05c987ffc827616d70fbb8773c187e0c853a5d9b6ecc3f655fb31039181c12a60be30ac98264c10fa0cbd23c9877f411aa0a732f0385d0415127982af03c556c3eb61d5b046d87f1c178e2416a303c7974c3b65dfb0ac98264c10fa5407065e5881e18021f670b738256c15b61e5b0add8be02a80f1e5d0fff9526c2b2615630efe85fbc800e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58c12be75efbeb0520c00adf7c200418021721051c82e84b1821e9f2f7785bcc17560cf50fd69ff6c131e72b90b4485d041a2256dca4f7c20043c3616f30579829ac12d67e6eaf77c29ac12d6080d3fd75dbbe3d9617f30f4d9711a8ddf1f2504528307c131e0b591a385cbbe85de52ef8f0d991bc72e142ef85918270cb9df080105ee827ac2bd61deb0bf585bcc13e61df304058332c2ad6166b0ff9832e41572080d0bac9febc3b01776f840085b24185209f70b809d5bc13d615eb117785bcc13e60ccb0f0d8232c1972496f049c5d5be17ba496f0f0d85bcc14d6096b04069351a92df1723059182d0c11fa1ec31f6b5f9be3b021ea105d08eb0a9cdf0bdd323785c8c16460b433d37c5b2417ba1ec3047e832e4199616cb0b79877cc2b360aab0f29826942b4a0b94b237c20043c360d1b0b79877cc15e616cb065c82ae43c7221aebfd7c20043d420ba10ac653ebe2d962e5d18f855ebe3a861f59112851ebe2e460b230ea18ac82d75f080104f585fac2de6080b066582eac3fe66daf865c936be19ea74233680556be56420bdd0591858e49e6d59afac57826a2d35f16c904f5877ac2de61df3065587e2c7a9223a4b757c753413bd4eaf840085b242d22099105c651abee55e08d505c987b943ad2261cb957c2e4c2b0e1f8704ad82b6c3dce0ca70ae982fb42cb954af8bf58c27c10161ff319c4562bea5920b92b457c77b42ea266312b8b542be88ba3b3cb057c5eec180e09a90b0a878c41a094f2fa1138c802ee5f16070583876141189472f85c9876ec10f6095b056d87d9c17ce669704c950cbee4260ac8be97c7f6471a15d2f98608b1e4ad494d2f840092d0cf5c245d1049c514be10020859062c9dfa2d25f267905f29c15ae25f16630f89544be6eba20e10b8e82fb413515e2f86429b8bef45e0a3722179c50c2e4a31b92d075e8becf9e32010f738579c17ce095b0bad82b6c1576087b2f8985ada985f17b905fc5d0be146e782f3417910be2b2a708ebc17c2924132a1e48b417c5a2c1316158b0b79877cc2fe609eb068d821acafe54fcf8b9298f3aef9f5bf705c955f3ee32e47d6b3e7d160c164a5dcebde7c26a42e121740b5e7c29d42e814bcf851b9e31419b25384b1e7cc6e4b87a2578bee7c7c7413515dcfb04782e64aa9e1d732e6782d84f59e41cf06269c4ccf2921793065c9f744eec141cf853b95c3c560a72b9060e855dc3dc6478f12a0820b2f59f0bdd04f585bcc3d560b6b06758326cba9e0c4d27415733ee99e0a7706269060ae99f157535a782df48f1e16f3041587dac2b3642f70abb9cae413861e772e879dd3ade9f7bdd35ae8d9c2ee9f444f3bc797b842d0a5f8f15d087cdad69f0bdd04f585bcc3d560b6b06758326cba9f1fff054987e8c2c6a2e58aaa7c28dce11e494f0f2485a2c878a3970a4a7c2d84443e0a773f479cae4bb1e0b7d21e29a7d4a3060a9523c785bcc1056159b062d9113c168e175b0f93883846b020a5d0b7697b84183a220b0ee18dba2889f09c33bc797b842d0a1f370b1c82014bf1e713306469ebcabf1f179305a19f7441245778f9ac085d6c3d4e728ea3c7c2d2c19960c9b05498324c2cc60afd0bbe9cee4f9ee15d8aec7c2f7413d61deb0b79877cc16960c9b05cd82a4c2cc61fa31a609a794f9ee15d93ae25fa3e2aee7af704f5877ac2de61df3064d82e6c15260c930fd185b8c6981728f860087974197a1e770f1a857d418ea4c8f8ba08a2e43aa21ded1ed8876c2f11f0875063a832f42a6a1740b847c76549e1e3a5ab047c2af4d21e157705cc99c3ccc1d4f0f8acd8ff64d3e9570fa30783002ce1f0bbd041a856f414ee1e772e879a03c16c20ab90f65875cca2215d0f8aa382d1c12b6175b0edd87c9c41c2790f852e877b460d9690fa5079983c177a15bd055c8332c3d9616f30bf98566c3d363a5b05495983e3ae65a0ea307c24442e221740ad07c318c8dee0a92a507c2d84173263f704f5877ac2de61df305b58326c17363a5b1f2e856f41525780f8f538339cc76d680f8f2e87f54f2221e77065e9003e17260aa70f538256c2eb60b270bdd8579c41c20a5d2dfbc77b42bda2be104d45cfde3eb21d430bde58fde2d6e1d7332fb97b842d0a1d430f9b957deb7a23104b2fbc79746b02175b05ad87aec168e1ea7065e9dbdc14ee221f04528ecf4af3a5f12bb7bde4443faa76b7237bcbec47cb97af785ee875cc3dc676b7064d85bcc3ed66442a17bc7b8cc8857cf78f5582dac19d61e1b049182d0cd58964f7adbb876541a321e193bbb85adca1ed70f7b2db85fd2a1ef1797207b583de16860978a07bc587cdeee309f243b5bdde19c21de117505ddde2ca609d7067b895744dae3d48adbbc5adc153e7476a5bbcba842aca0b9505f28794cfb420b430f7c8248a9aef1e11353b5d5de10020af30fa58566c3b023a5b0fb8855249e8a1e8b04c58562cef0209f30ef985fcc2ed6161b068d87b2c19721f71253b5a9de16221740a53bc200414022e5d0be085d64127208fd049190ef42e857477a5db8587c2f2e43013fdb8582490ed687798a289d7a90ef16c90eb99baa4ed6e38d50b145fede1292168b0ec585bcc1016159b04cd93ada8f6f08d9066c96ede3b026bb78f1c82f72976f0ce10ef085e5c8b6d63b78f2e996dcb1861d930bfa87fd41806157d065e596de62fe1e5ca2dbc20043b020af30af987fcc2de61df304058326c173617eb0b0f93ade74b676b7864982a4c3dc6363ca35bc200419c21de10ec05aade100217eb21808202c19c21de13c605f2de2d921f9f053b8555c2c5174b78f56821b4111d64b78ea68974a896f5c57379b82134dcae2050a45bc5b243c36091b0b79827cc17160a4b1d215bcde3ae67936a79bccec41a357737840082b542daa159f0b1f87b7c2eea603d05d587eac10d616f30ef985fcc2b360d1b0f4d9b922aa6f0ab30f29594de3a9616ab3be25e4de9aae713723eb829fa926f0cc10ec05c4de10020b253d1b87e6410b20c59052c8225c3c9e17cf066e9011c9e517a378642908dab46f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x603d0591833d41a360cfd18be78906a37a1f7d142e70907d6020b6178c082e6518820aad0eb982c94de9e4e82c620c75cda881f44184e182ad43b19d441c22085d546402505b3138b41030883505b59c0a2104182217175fc09c65c8fae0b56c420c555c164abf8167c0741062b2ec0417020c2f75630209eae020c58e42b866ed105916fe062d0a7ee10acbba604ba5e4066e7c0c7975e7021f890ff089e042eb60b470f53821b49d06713305beba604197a1e974ac087d95170341f505cb7ce0723021716d9c0c789412aa0a557ec093a0c10da89810b8b7f6063cba0b7d44c085c5c1822155713c085d6c168e1ea7065ea56074b02086d3dee69607d3021e9705ab879743c6a1f432e529f4fbd3031d65307b82d0c9b118981845285e5be303095d70c06c6062de61e1b1b6064606e32e5c56f0c0c54c417329e810556875cc164a4303220167a075e02505b414085c8c3c36091b068d85bcc13e61df304b58566c2f96160b0b4db0a04fdc2b4811900989c42b2e0b250be18c0a541021d8d0eba82a4b85031f590f3c60a063ce616951d2dad2042b367ee10b7982f2c12f18c818b798566c74b5b4818eb985c8c12360d1b04f9877cc1036160b0b4db02043c4aa081060885c5c154a0b9732018336414c60b750bde682077e020a10e040f7c0414221d255f80c21b46be1df01860882d5caf9e1716d780c750c3d2e7ee105ab855343ea21db10b1d854ec12b608db0f738229c6402205d0b2e7ac06164ab300d580c750c3eb273e8c580c5d6c16b67beed980c75ccb4fe155705cc8ede5ea02bd010556963fb7a03427f0b918346c3be616cb0b4d93f141571f501da00b2405b2020ccb0b6585bcc3be609eb068dae406baba0bdcec80c32e49d0608fd057e9b46392030aad367f8250d94021e55190087b9c3bce4cff04ad8236c2b2e0bfb0efd956bc45de15b904f587a5c2de61f790665875641571a601858585c2c111616f30ef98202c13d616cb0b8d9b38394033b795a00a900414aacc010f4ba08042de60ccb76006080613d6159b760085b2c3be67d5cf600c2ae43ab2433ee600dcffc15720b592d826d006fdc216850acb88bbcab5da40185ab82e4c9bfe1e9705a19cffc19720ab905ac82e5caffe1e1b0b798566cad4a1e530acb822cc99fe17970ae98205419ca46af280c55ffe1646496f133c82f742bd609f30465824e2e7ff0ccb0b6585bcc3be609eb068d925bc17b94dff8fa89cbfc8afe39110eac877b41572165d066585c9c114e0ca70b798756c11b60adb04f585fec2a761f872ad7833e4136208d505028565ae5ff0c01057285b9467c23e910bad935fad9ff50df0b91533fe180215e7313885d6c16221e111f1c563fe180257af0f4b909fc2e460d1b0ef99fb842d960b991dbc82ae43ab20cd905cb82d5c3eca1f512d82915fc64021ee70af38256c2eb6163b26bfc2d6c13621db10fd09a9da8aff39110ef685974164e172704538329c12b61d5b046d82b6c3df617fb0a9d87e1c2ef209b1220582352b4ff45bf2bd787a5c877e0aad263f909fe137a0ab906659cd742d954c7f8b918346c3be67ee10b6582e6415720b57066c855343ea20b970fb29cefca77e32010f738579c12b6175b0636858ec16b617173df7876c2e77f0aa52e5f54efe53621fad0b8b50efeeb7e172312bc8346c177a3df8badfc7af4137a2899057a516fea7be1e972b5f82ab4937f4e8338dfd06fc3efa08fd1248506fe1646603d068d833d43be616fd11d855afeb87e6cbf04e182c8c3c360d1b0b79877cc12d616cb065c85bf43b195cbf863685c5ad97f0bdd04f5857ac3bd60beb0b79827cc3be617f305a58332c2a560bab0f0d855ac3dd60b9b049582ae42e460b233f70875642bb2094305cc9c4fcbc7e0a55219fc2d5cfa7f154d0fa882be417f617fb04ad8756c3b761ee70b939a4fe2cba493fbbe782972e27f1fff0f5985a341a3a16ad067a578fe8a2a083305e9998fc11e27172b31fc5c5c16ae154d0fa88a6c42b1a0ae5065a91f5c3eae72b93df7570fe3aaa1f5519008579c2eb60b5b286f85c8c16465fdf2741831b42b5a17170fab9efbc844d5fdf847e87b0c2efa0cb9066587b2c2de617f30acd87a6c3ca60bd30f8954f7e14461db93daf9937c18aa17550bb98c80413ce1de70ead8236c100e16670efd826e4d5be1e1b068d85bcc3be609eb0b6582f74ab5e0cb905be8565c18723f0ab56fc5c8c1646496f05a185b0c4cf20bdd0acb827ac3c0a16f3061c8be72c9bf5e5f286f85c8c1646496f05a187accc7a150df8f0d8346c2de61df304b5827ac2d960bdd065c85bf411fa1d8cbdafc2ab4eabe1e1b068d85bcc3be609eb0b6587eac17ba0cb90b7e833d2eabf17230591925bc1686267905ee827ac2bd6715f8b79827cc199608cb3f2fc24e419715e5fac2f9997c10ae15d70feb9817accbf6a9f3bb79497ca5de1723059182d0cf8bd525f8f9182b7c2ffe5d9ebe2fd067cb9de496f0f528315c2a9e1d9f0baf8337cea3d585f866b82ddc12be0aff297793e7ac0bf16c92ecf828a42fae479f27cfc5c8c1646496f05a19a0f28f3f1e1b068d85bcc3be6096b04f585b2c17ba0cb9047e93ababb3f1fff354f9ddbccb3e15ff34cf5967ed33e08370f1785cfcea3d699fa97785c8c16460b432f4f9067e3ffe155f2d4f57a7ead3e0c572d4f53a7e12b60ac7068655a7ef53e751f0aa796a7af53f1d9f2d4fd25bcd0796a9f860082ec414e216710f38876dc3bee52ef0b9182c8c92de0b43133c82f74116e09eb0ef585bcc3be60ccb065587e2c17360cb9055c8794c18720b59063c87adc13660ab70f9282054172a17c50b0c8f5243e0e163704ad82aec1191751f85cc9ddbce5de0ca305299dbbc19720ab90bac829fc2a9a5e1f237787a7abc3f080124f785c8c18f25bef0ec082bcc3de615f30b79827cc3be6168b065582eac15161f8b05cd97fbc19ea501f04c78a724196a58c105bf9cae4f7de57cea80fdd7b4f9821dcd29e282c22bfdf4fef0fd68263a9fdf7fdb395c9efbc5392) (ReplayFast.packedGroup 6 0xb2564b0830043cba15310f42a5f84101e22ef5d70b37848f5e088f7c08c786c1a3616f30ef9829ac12d6160b0406a00442e820c756bf0b80462bea1f2d0f1a92fa3002308010f2e87d04126a0a113c8887c8415420cbd055e8ac843b19d7e18ec48583b2fc30c01066482b24536217510ea885d04101209612529857d412b6160d382a7cf863ae616853b6082c959cc2cde104b7b7784181e3d494af07778618020cc914d882a246b39cde1b02b87ab42e460b430ea19c4cb2bc3c96104368326c1336cec10b798202c15e699e18ec5be703d3c31e5d05c982e0c148616430b698575c15ee17ff6870b7b8383c32b711430aca85384279d0ef70c7a142d0a1daf0bb788bbc48c228615d708ac7c3d1eeae10bad82d6c3ae6ba6123d76eb8659363a5b2bd7956bbd5c30801060085b242f761f270b2e829742dda1ded060e826a42ed217e915e8858a4199217910ea8855942f860abb04ad8796c2e8217210ec082bc42eb2c8e10eca8e96c18d2159b0b798312b91c33d4d05a18750cd25e4066e870c2004180216c904ca85654192a1d25049287a3c103e169f114085d6c127617bb0f938597414ba16ed0ef6826a42ed208190bf4833241576095b0f2d87a142d0a16b10ed785dbc2f221d5111778918450c2174123d7858a42e4248b70578876039ac31de904986358618020abb0f5d8256c2eb61dbb049d876c42b62f9618ba8875444e01d961860094d45d2c315b154b0c59842e81c9618436a258615261fa306319c4cba2c316f305798d023c2c31ead33eb685863bda165ce0b0c2b250cc255c30fdd8236c198e0c0cf730c29742fd24210e730c2e2c3f16084b0b79877cc10161e1b0ef587e6cdab986618664ac9841591ba61c53085d6c3d760cc90564ac985e4c18a61e810bc986c0ae1d7ed930c3004151255c30ba0876ec126a0c21274f7f18613d6159b26ae7718790c27ae16e50a628358c31d737a307318613821ea10ec07d186164a94611c6eb1c8328c30b8b0fc58212c2de61df304058332c3c3615f30ef587e6d9f41c861cbd082e2c3f16084b0b79877cc10160ccb0f0d857cc3bd61f9b059282a0d9f4217833b3073e8674b60b230b919638489c24b42cbd0ce375f7421d730592b1c830f43093504867ee863eba1d73054182c946a5e1e1b068d85c6c2de61df3040582bcc3e9616cb0445934bb0743e1a105c18775c2dee082f0faf824fc11fe0bff0b47821fc3ae61e4d1a97a9f043c36171b2b8785bcc1016dca15b5082e2c11161e031c6e82cc42ba20b2526b078687f942e2a11c6eaca842d920b3118e0857442c52e4211f609e7d44289f6a18af3bca836d43dfc153e08c8043dce15e704ad85d6c2a8e1ea775e076a862bea154705a38256c2eb61ee77950cc805bb81b2a1bd7087fcc4a3e2460f150c2c2c56e216f304f59e7d3f9431f8b46508a183b9431d731a978786c2de60af33d70632866c1279f4fa50f62842e45b4a184ba85fd3a9432b71059885b24638215d172108a27c50c2b420ec50fe484519998a18579857cc3fe616f30ef98202c3c360b9b0bf58a27d41434d5d371e7028617261f6d047682b5c2eee15cf041f833fc2dfe17bf0647879342d4a179d0593a08843e4dc7218400af8850242c2210b9882cc5324217d10ee8b9084513edd2104e19357417ba5761068d876043be616cb172e7748610020b23371e8346c3b021df304e08b7e36a431ffb04038256c3ab60b2705dd8279cd27df921859185c8c3d86385ecc90c566c3b360b9b0b79827cc3be60b4b06658232c2be61deb144fa170302430b0b4640a98037c43c6211d2d8566c17361f9b0b79877cc10160b0b0af98212c2e62d2210598718874c0217310598ba884513e57af27377a8863bd617eb0ef98202c3f161ff36910c20042d920c5104289738384439c2105986088612b6175b0f2d95c3d40419c218b648c7042ba2e421144f888fd684321451f60858a3284358e10b1479086100216c90ef585fac3be6080b0fc587fcc2c523ec10ec0720862e620b31062882144a5c1d0218bdd87c9cf21e165cd010c2d1cf01dc0218f9382975ff830b1d0b8e966bbbf831e4d2007b77054f82175b05a3baf03ef830b930fb982dcc2ba597c18b2e8f9843e19a7c185ad8ac142eb617bb0af39df3c41c19bc1855290cbbd7830c010f2e87fd42fea1e35049a9af3c197993c185c5986642de64928e1e0d5c3c3c9a0b5b0badb77062f761f270af3924fc41c1cdc18ea6942bcfcadf5c1c8c0af9036b83172506419dcdb2b834d770600797062a92216b04a471706b15e2050c2e0ea7041571f9c1a35ba67041971d9c186528787b338391c1055c7a7063e229180d4e0c20042e62469726978270412ba15d8c8e0c2004129215490ad0877043b01fec1840087e6410b273b90642b3b035d83259d0bc773b06164a7948c760c200415e609eb666075b0617561fab043585bcc3be617f304f58346c3d360bdd117482c8b55832d67190072b0612960cab3be27cb0618021db10ad8828c414c209a9053485d23058335ad0b1d7f306172617a50fd282353398308010b64878245ad1ccc185ee856d43b01f4c184d0876036983e8c11c6e82e2c3f1616f30ef982eac3c361deb2bf9763063ae643bf24df7a307cc820b30d460c2005ce82b3410b798332c3c360b2314e48270c17ba15eb0bf5827cc101608cb0ff99478415ea0cf50b5aadd063b0209390be0822e3ce83c74128f0b2d038e83544b0aa1974f3f6831ef30ff9827cc1016156b0bf5a4d0396830801057a9f0f419e9b34184b5827ad2683f44105ee78d06877e71bf35d782f7306837197225b7f506100216c90fff8320415021681064882a442d221e9104c8828a41a2e0c97042b8595c19ae16d70aeb87f5c2c020b010be4832158481f1418fa8826c43c620c0d04d4877b4161a090d0fa185cd37c837197379b779069f9ed640cf20c2c2c111616f30405827ac2b36171b36ae759069d067ac36520799061616170b04458cbdc2de61df30405827ac3f56171b295e72907c482))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc92ccb8c566c62e27af2d4b8c2004b46e0c9b054d85bcc13e60af30b15827ac3a56d6713b609649419b208d905ee8ac84bc221d810f7185ed46d71d67184c2b64c32ce31645052283364b2e60bdcc338c7ffcf1ce1ead3a5b87b3c2fbe1d77046b825fc3afe1e7f0bbf8797c3b32fc712b87abec578e1fc71d3e082efb78e30c010f8f8229415920cc95238832242eaa16550ba08308453620bbed238fd2c59b81c471855282b2419921df10af89294c12b6163b0e9d8211c2a8e0b275fd885d6c16b671b12fcba01c62eaa16554bf06fec62f7615e74de08c805dcc1afb18f5d85d6ded420bbefbd8c599416b21e44ebd8c7ffdfa82bbb149989e39c3d5a76eb04bf6eec63ffeebb170b0825fbd76396b105b082e6567626b5d252b6cec76d6289613ca4a4f041936169b0f4d8266c2de61df30bf98202c15e609eb068d821ac3b160b230b919ed7563621f110b3b8755c13be08cf045f8217c157e09bf0edfa9f04f7ddb1b1e0d8a86c43e2e16377f58686c67a92f9c0e0d8c32fded62170eff58c2c3c3fee090f0f478563c191e1f0f4758e9f052b81f6b19ea49a1db6d6378e70f889d2db2d63c6b14358b85843aedc6b1f0b08235b0d63a4b12c68a258494ae78e70f5685eb4e96e1ecf0bef875fc3cfe177f0f2f876657962175540a882efb796344c30bad82d6c3d760b477a58b03451a61f4b18eaa8c804767a0cc923ce87b9b496384b170b085f7b0963b8b170b087b3b7163ed3105ccac2c331630b930bdd87c9c73821f6d047685e73616390b170b08797b2163a0b170b085dfb4163ff315398b85843afdff3185c987db411da1e7f0ab787e759bc20b27045387abc12b608db0f2d90ae34e6327810bad82d1d966278e7499876cc7c0a241552ff4a8584c739cb318abab8cc464028a3170b082efb26636b5d44b078cc63dce4cff04ad825bc3cde163b66f09e30c2a5ded318b429db059bc2096ec698d634512c21ead549882efb2a630801051c858e43b020bdd0b608318ce7edd9318b318599416b20c44d498c3005746209557898d089d1c620a89044485d04d21209a90edd82eec12b61d5b055d822ec3c8e57970564638c617260cc91bae82aec3d760b1d04ad85d6c2ba61dbb28976e8c7eb82da31845285c7b34630c010f2e87fd4f11e17f4c518c20042d92f4310bd887ec418e20c290adb82ddc3c02170104e4a0544bb9e086d051b9b90deb81f43185c9a2945c5a21ea90f5287e9418ca15290b9487d4c121ec9d149e8821bcb1a289610f568797dbfa2095b0ae385f1c154e174d75e0af9452fa1dfd18b1d82c9c2cba0a5d060ea1b431fa3163b059395c5dafa3160d0b2e65f4618021e5d065e878d42bea17c3045a831d4164617410f0d8346c3e8216f30ef997ef463e193d18b4297fa42c76153b04ad8236c19f61ffb0ae385f1c124e0aa7053385e1c114e174d75e0bf30414ba08a5054e8288d7ca208230682878142c620b38e4e8c796c2ab6095b0ead858ec3a760abb0ac382c9c2a4e165d052e830750da2086f0b42bf304ae2e0aa50ea88583410120a9d0afa824b43e9186d18be182c8c3c3616f30535825ac101a098d05c6822d43da2d2d18afa858342d61e2d185c9ad945eca2815156688796d4f82095b0fb69c15359a3c0d10647bda856d42400f5e289bfd42eb6080f0ee38209d9bc2174d0447ac344181e5fe9702892eb4ab123db0d868c30043cba22ef23d7be04575c1c0d1d4a89634512c21ead41a8bda856d42400f5e28b37042eb608a505528771c104e174d067785b242cc6712f0e9787c7c2cca935104ae82b8cce2e40670f649f94b26a31e5d5f28832f4157ae040c1a8c30043cba0b930fb6833b43cfe165d05938229c12b608db0be382a9c2a76ebc12b8baf9443aa20cbd0ba0878d418ea15f4d4a8c2e4d22a21f6d0ab78597466165fe8c8a8f370414aa08a5702885ebb02a3165504aaa76437ca30c010f2e9e4443bfa15fd049a9110c3e59f651e0f0b71836ca316c904d282e9412be15315e28b2b04ca6e0b2f0b7985fcd560209eb058dae40314a3e2516128a9f043d4a6b5d64b07894612befc50d128df4443c19c251d62887a95f8a3086d40286f1463ea21e852b8b9cbfda0a1ac518436a914398a30cab055585bcc3be60af304c585b2df381a4518b64a0144134a15a505d2bde4412aa0a55702887ebd20a20b2f3c61b4147e7223db0c828eac057721e051aff49c51488ba3db0c028f25859d8293c1064d8266c2de6080b05798762db221f7918b64826942b4a0ba54dc8aac05772287918fd7bee462d0a5eacddc8f4e4419c2dd90cdc8d3b84165e1f51397f8e445e7231e29222e8ae63a723ab016ec891add47231de10ff994b0410161639188f77646a5de36c0cec8c200519220ad504ea87f7c2c7e1e3f0e9fa9f05ed42b6a1200785d6c13b60cbb0f5d8251c168e1dc70413875cc164a174d4e488343c10da68c10b7cbaa4579220c010f2eb3a442e820c75700873a463cba1d51049a9f444f22297c1065e85bb414fa0b210be1825c4164627b10b667aa461802bc917e4885d043aa209353e88a5f043bda3db10b58877a47955fc918ec48247b79230bdf2de88db0339230cc9056495e5c5702091ec648fa7853e2208a3065185f5c13ee0aff53e0bda842eb6173b0f5d82d1c3ae60b250f898326c3d36099b0b7985fcc10160af305c587b2c3b16d9114bf08263b3e230801060085b252622e3110bd887ec418e20b77067b878042e0209c93717a9f05ed42175b065d87aec128e0b4735b3821b4c4ae0a36c988c275dfa81e311f48885e0c3f0608ff0a91a9f05ed421e1b068d85d6c2de61df30b9d87aec168e0af305c58262c2d960b256c88a5f842d1dd9119ea4821b5f381e91185c9aa8443eda0aed0b2e82c9c2e4e1f2704ad8756c2eb61e5b0b6387aec3ae60b25670885a142addce118600963443d0a1eaf1177aeb84563e0c8f0664a25843d5a1e7f054485d043aa287a0d508e9f05ed42b6a1200785d6c2e761ebb05a38771c104e174d79f0963443ae6) (ReplayFast.packedGroup 6 0x3a5b25bb87b24717dff29ef948304410bddf29d794beca59e5209ded794c59dd9e5333894794c2bcc2be61ff30b79877cc10161e1b05cd85fadd191fb29c064a6ca4182208becd94c3044137e1dbf0467832fda6520ca5058f74ca618021e5d05c9b40a42e420b814114856c42c761e3b049d854ec12b61d5b0bad8236c8d6e1de10edd855ec3e8e09270f73829ec2d0e0c470b638339c2f0e08a70579857cc3fe60c0d0b79877cc1016168b05e5832ac3c361f8b05cd85fac7a923a5b058fa68a5519291890b9a831f42afa1e7d0f4982c342fc62f5ccd14c5d443ea209a9065785da4182a1e8925bb823545dfa166f3a369c2d3045316c90b18828c42cde46b70ef08ac7c717e0af30af987b242b520d190b79877cc13526ab705e5832ac3c360b9b0edd8e96c12b64b770b1d9d8c4195dd0299bce830048d6e1de1067082bcc2be61ff30b79877cc1016090b0b458312c17960cab05b58786c3f160b9b0bf58f52474b60b1f4b64a772412b6163b0ed8875442ea21f510ba0832bc16b6175b0bdd90f941352166f0bb492ddb3b930c010f2e8796c10761f3b0edd833ec3e0e0aa70b0b85d043aa21db10f1d824ec2a761d5b0bad8236c14f60ce70453aa32523121fd50e9a832f416fa0bdd63a0bbb24aa021e3105c47bb262cde09311c5f877a410320b71153f831732d930c010f2e856c42c761e3b0a9d8256c3ab608db0f2d876ec3ff609270553829ec2f0e08a70ba087545519208d548c4829943a6a0b95065e82df417bac7417c64859bc2f860be51c5f8248c3ca60b711bcc7e3261726746d0a9cbc4242ba5e8c98626a8283519316c90bca83054135215a90ef6858a416d2160904b88592301930c11055f7fd2618020b9361a4ab5243eda08ed057685ddc2b9e083f055f879fc18baa8f15e78b9924164e172704ad8756c3cb616c70bdfb55242e4209b50ba0823d43aa21fd5048670d261002085f0f2faf3c551e2d5490500a80235a93e54904df875fdb492e64926f67552610029e090ec079527ea12e14968a4ba5243aee1ecf0bbf85f7d3091e949eb248200352930b930af682ccc3c19f1498f7d87fedfae1d1498edf8277d9c91e1498b4287a1551e2ee4904b785abdbc9331f122aaaa7c3dc93bcf1500499d039c9308015524859dc3aeed649de78a69243b01e64985d5821ac2de617f305c58562ded61da49a380952bb34930c4d2c9ebf3c354939849046787b3d51e2bcf15004749262d9231f13bc0877cc3f160aab068d8f524129215490b04a73042c520af30ff982ea42de6080b05ca8332c2fd60cb9055c858e42bf26fc4cc24ea3c410020c016204832fd79e287090ec082c7c117e17210652be2242cde08155344a7dc418021d510410a462413621e314ac48256c17f61587056382355b712175b780476e263cba0cbb0b038321c3d4e0b892a80832f4157a8d890657babc553e2f6b1068c82e2c613e16f305ee8332d9b131e39065c636263eca39f10ac2830142f8995898f2e87cec3b761f07055382e24135255010ad4832f4613e0abd05ee878e419722e3914f3646261726163b0f1d8256c3ab61f470f7385b1c181a0d0d04868250c3a66169d04918574c2d8617e3335c69a2618021e5d05c98de75311243e529d692eb4e8da5f1d0ba097fa42eb615d3238e875442c761e3b04ed85cec3d4e17e3057287d9412b61d5b2a6c87fc43e8e16c70633854e4181a2cf1171e832f3f113778118f88a005ed6198898f2d82d6c12b6175b0b1d90f943b621f5133a0642262eaa32014160826c3811315610bfa6022734120a95068c9a6bc747d9f0985c58262c2d96a1b0e784c765474b6159b05cd85bcc3be6168b0665857cdf38187098f0d8346c2de61df305c58262ded61ab09ca0482a4d62120c92f984c55b4e1edb309b2dbbaf03a61317350f3e82c33c6130ca504cf68c267a924f44e184c5d444e2183098ac1827d3fa130c010f2e8288c13ce604d267f6b4262d0a5fe8e684dde04447e29b8fa84c75cd6a131f711a3ca542615260c630fd19a7944b720bdd5c84c27ac3bd616f30ef985a2c3f1629b8c484c96742cddf1098fe182c13621308010f7185b8c9a0a7cb90b798f5242d160ccb13bc778262ea216b0cf04f30247a920b8b0fc585bcc3be60ccb05d5877adcc130801172e82ae419720bdd0be085bf411e99a09840085b24ef0209490aa4858243b8215714a10648262cba28b905938229c12b608db0edd854ed381315b10ed8828c44f91cc09840083134d05e593d315c82bd3281308011a3c87704fe09c409f7f8878641a323d495ff88ba8330131e5b05ad8256c2eb60ac77804c5eec118ed00984d4a40263bda0c0d15f96802610021d8177f88f5257fe30b8b0b7982eadf9e1eff18400aa7c567e2168b0f458562c2de609f30bf982bcc13d6174b0f65821ac3b020ab9065c9065c174215d9041a823d367e308010b6485524129208f105b889d7d4de275770ec08ba842de60bf3057482d2c1996172b065582dac2fe60b95055c875ac2eca15d905a68798c106a3544d4f8c20042d92eaf10aa48252416e2a6f13abb876045d4216f30ff982ba419960cab0f0d8202c172a0ab90bf5831e43aca1f593d378248b4de308010b648568414120cb90b148bddc1995eaf1840085a2c2b1616f30bf982bcc13d61ecb0ec082ae419721f5935db7f3c6189a7342de78c2bcc2be616f30ef985a2c3f16f6b0c678c20042d9209233bbb8786c1a3616f30ef982bcc1716098b1594763c619ea0a8d055a9f3f351e308010b648765474b6159b05cd87e6c2de61df3040585a2c2be6084b159477dc646520948cfb8c22442e82268105ed73dc6189acb7144b07ddc617260c5d0b8e82c74181a09a90ae98afcc3dca3c090b9a76dc739820948cdb8f2dc419260c4d6f2072dc6189a6b5cc5b8c3135fa81f371864d8266cc7d216f304058786415e61d8b2caa7f5c613721604deb8c255500e1dd71a26185d6c3d76da315238735c62d0a1e850f3785f0c155e09232fc78750d32e216f3064d9dadca46e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x153b0ba087e84136186d98fc49efbd2332a7c0ed6cc313595b2ead98baaa3d646401cad9ee6c8783d2332f6a10bada8b64114a161ed16cd5f3c2caa29b10ea88ae042c3ddcd985c9a7a6549b2aa5947aca482414ba15ed0ae982c75e932165ed26cc5a149dc21faf157b83044d75e88d90b1c82f743a869558c46cc32e4e1823fb8d86ce95643ce61d550baa85dcc11e6db5905b0a7d642b6eb598cface1d658eb28f590fdbb55631eb31ee705f38de7412b60adb0b1d821ed3811c759fdacad6630eb309374cac7ed6615ee15f7190076d6617268e59049b856dc3f6e0af70afb8574c3dce15e705f38256c2eb60adb0b1d82aec16b6087b66ac9efbdeab1cd599bcebcb05eab39b71051b6d5665ba20ac8eaacc313494f995598be190c449f5da559fbcca856572b215b74cac6e56722b21fb74cacc3135d2b3593d54acd4785ce821ff3371e8202c1386311ec8aceb664126ed258d0ace7a650731c15985c9b6cc42ba60b1d04b777966f7de7822cf2cc32e4157234a10b1ca82631cb3cf991d2d8566c173616f30ef982eac2be61deb0626833d59682763ccd2cc76c440ba9208d52cc2c9c114e095b046d854eda7d1d259840085b242f621fb1063882bdc2bee1e010b8082724bb9dec598626b2dc565327afcc62cc30043cbaa4590b2c85564118a0c4ed22cc797417267bef6ef082b243b46083d050f877c590b31fd9046262167073208bef82cc5d443b62163b0f1d8256c3ab61f47062385b1c181a1e5d0ef685d45a6122bf2e7ccc3135c6818f9985cd8f86bef330c4d6c606de6619361e9b0b7985fcc13d637dee3ccc200419361e9b79cc85bcc2fe61d8104f587b2c10d6e608f9ccc326c3d3616f30bf9827ac3d96cd8905ee60e6723321d7367b86f66615260c933b5b87e8ca46dad99c794947839b33d5990ff988864523db599862695f73ab330af30ff985bcc10161e1b064d85fac19260a932f5c85af472d1a99985c99a7943ca67af3060e822ccb73991998f07b2b043cda16f30eb98597c13d674253b5b67a663f12ff190fcb826dc3c9e159f05af8237c3f3ee6998eb9831341822e2990b7982bcc13d6b29905eeb2d046372086b71d4895e36533095d055ab5b0419e9e299840082eac3c360af5067abf3c4164631b9061a82a343d1afb410ec07d266196a0c11067a82eac3f56086b063585bcc3be617f3040582bcc13d60d1b0ac58272df3820cb90eca82c8c877e78e0d04cc20042eb21f591e207fc679e3217cf051787d3c189a1d737f6073c6726320add0b6e8275c19ee1f5d042987afc3ae6777712ae8786c1a3616f30ef982bcc3e36098b0b4d8ce2474ba0c92c98ce0c642faefd4106268555b0633b91904ee827dc2b7e08010b64875ccb88e3019064d8266c68f216f3040582bcc17161d8b1ea4b7dc37233eea961d487b7c14ee085f055f826fc3b7e08cf0b3b8277c3ae6de19550c822fb023308015584bcea37c33b50975d4778662d0a83e944847b8662b62163b0a9d8256c11b61dbb0abd8249c3dce1787045383175343209a934cb89b7334330c190bf48bbf35433e1e905b0aafa42eda0c010f2e82e4d87d2169d0af6877b5ffd20b810ea88de743b6215d30b1d878ec1166095b0ead9f7443b76157b0fa382a9c2d8e09a9060682454b3c2166f0f18828642c5a66b90b6187f0c12460cbd04a1874d41a19ffe9ebf48256c2c7615b10ed8858356fd298092ff4a0fa36fd31e3141f475fa618020b930f2d876ec2af61ee77ef485d04135215d304c48fa8357d30c2705138256c2eb6093b69f4c56c43b621d510ba8bf7a387d3bde941f4d67842cddfde9bace830037bd30c0105c992eb4c4e243e5062e85d6c2e3a0b1d05ad8291c2ba65fe90b1d878ec12b61d5b0edd87d1c14f616c70ff3826a4181af7710ba8a0ba457e5e1e9860082e4d1212259d5a84b23a541d24bad313890f942eb60b5b052387a9cbfd2163b0f1d8256c3ab61dbb0abd87d1c14f616c70ff38303579d2f771062e875442e3a0b1d0486826a42ba682e9849087b9416d1bce98f2e82e4c2d3a15ed0ef68574c13521e150bb4878c414320c0904c4858b457d26dbd1e8487f0c2de60cbd04f5bc9a391d30cbf37548f525836243010ec591b84ed6da0e9ecb4a5da5d7521e5b05ad8256c2eb60847056382c9c2fce17bb04638579deee1976986008754410421fc172b4aada418ba171d058ea2da41351ab6985938e4e42e4d8b6985c9a75a412b61f470f73830342ba6090d0f728271c16d208db0f3d675a617260c7b0563a402416d20cc70f728236c3bce15d2f2b4c76ec3f76095b046d82b1c198e2670ecb4c30041726169d0af6877b564d21e310b1887cc413521dbb05dd85eec3f76087b04ad8756c2eb608db056d82b1c3c2e0b5b066382f9c2e820c0d0ae9820841a1a08b30f0a8250cfba209230b61859cc14260b1ef934c2af417b9b269f4348300417261d510410826c42c761e3b04ad8756c3b76157b0fa387b9c2d8e09a906068574c1a1a161504598250c14327dd10b168248c2d8666b8f434c2e4dd7521e5b0aad82d6c12b61d5b0bad858ec108e0ac70ebd85eec2bf608c70af3bc504135209b90ae9832bc2ed216153057822cc143216c3060497e3c63d21e5310748f423d7530801060085d042e42f3a98ec082bcc3de6221938af78ea62fe616bd308870ea7eb520ae105f0ab6a5d35208014794876035b53080104c0910bd9ee1f5a9f4d4a66a36b531e090f1c832e419961ecb0b7985fcc1716158b1f74766a70112d248ccd4c75cd36e1e9a98eb9831356b81c9a9840085b24130217b10fd8910bcf05e168b0ec590f142de6080b04f58266c5be1eea9840085b242cdac6a904c085ec43f620a77110f83134e85dc6a98400a72a415aa16d50f6f82f7da5523d4905c585bcc17560c4d0bba74aa6182216c9047a82eac10d616f30bf982e2c2b16e5c0ce54c5b25fe920b617f9485a143d0a0c110657859bc8d6e1de106708ac7c15e615f30ff985bcc3be6080b05e5832ac3c361f8b05cd85fac7a92) (ReplayFast.packedGroup 6 0xb4740c2b75c43e1df185c8c28583c3e4a0a0ec8c2c2294154a0ceed0c2c5c7c114a1f0ec0c2c300534b2cc79490477a1618020c855e429130cdfea175b05ad9e3159b325a65235bb0c15e50a9a85408ca8a142e424c8ecd42fd21554b292090af6b056414b9f2858400aa4e411b20cd92ddb832e3450b81195ad482f7419b2f484de42c2d852b8272b953e0bd215e6e25a377e387d2162e3e1f250ef7752162ca60c8512ae8346d81721df30b4785a6c154a54150ff77a2163f3e1ebf0eb9a4214190aef052d32be413210b0b617f82859bc3e0a259d77827fc162df20c8566ccb3c15de0b170f5782c2294163dcf058fc4b02e5e60a175b05ada9c14109aad04d382c3004172608bf776c8f6c5e40a095b05938597414ba15ed6d027cc175a0a084d7c3c74c16164a0c85448278c162be63a6152ec70c1613d61deb0b79877cc2d160ccb0fc5a86c35a0b17230591bf184138616f30b458332d43620ab90fc5826f483d9f9058b37822fc2d0a92b8cc82c2c7d6d7208bed482c574c16864a82c482f90143f3e1ebf0eb9b3664f9d60c0105c9af0143f1246b76f0c969951212a4057dc8822fdddb23db1280c85e55e40a095b0593829742cba17336d02ef86591d208210b8e82c75207215d2f902c30043b7609a90f18826c43aa21f510ba083185e291bc058b87822fd4f82f6a13df785d6caf9e165514d88754457020b1ef202c7535b009a40585ad85d6d8b8220510f0a9f523b00b97f905b087c452b820b5b53e09cae42eb6fff90bc187e0c2ca6168f0eb9a33c3fff30c5f0eb9bbfe4b4ca1f0ef7fcc7c3c3cde0bbf0b42993dc40a208153ea465fe62d92e5f904d2856943b4a0ba505af875cd0f2216f95afcaf7e455ee092304a18317d37223bd97efc91adc19c2a390fefcf14e511b1bdf98f0d8346c2de61df30579827ac2d96f5f9a35b89f7b6bf31e0f48c0bf1e418bde5f98eb9a67e44abac0b90b47a4605f8f2087eccfcf366410020c010f2eae5e575f2fb910607879bc8d6e400f53e0ada85ed42175b5a848276c168e1d810b9085d04126a1d513c88832f4157a0a7d79cc82c8412e29508dd7cc2e4cb4ca1f0f2007ada85ed42bc510be185d6c101e5f8f05a38771c104e174d48bc82a4c1926bd9905d18318c2cc60ce30447b11e4141e094342bc85bcc19961feb647c822cd9ef2165506729bfd42ba5c8f984008794c3b360b9b164d827cc3be6089b0ef58578d2a6273b9056085ee43b0208311c8c73de62d9208b3055982b8c44b2160f176482f742bd61deb04f9877cc18561dab0ab5859ad06f2171d04d4856a42c520c3110408a57414721fb4c1bcc797414ba172d0e9682c9c2e4e1d890ac4877f42dea095b0ead8ccf4197a1f470b638e9c30af3159b2a9ba65c372f391810b4287a15f8f21e6f055785f0cbf1efa790549a45e619360a9b0b4d87a6cb1a216f304f9877cc2fe6082b04f58566c10360d1b0f6589f7d2a621e5304919cee417ca9938fd3cd7e3c18c64397623882aec3d7626c104ad85d6c183a1dbb4cb885bcc3c36cd717fe082efbf8f3a7c17b5085d6c2e761ebb05a3a01c398f31ded0b06875447b62e9610afa651e63c521ded6a1c8597388f33ce91a26611e6b0321e52fc3cfda84117db87984518328c14a6173f0adf87535f7729db905b083215ab721e8505d782c943d3e1d730b898326c153616f304f982bcc3a5646b704c7bd6e43d76228105648307c12e2f7b0fddcc7894190aebb8eddcc5fa4125a1788f5dcc75cc2e260c9b0f4d8266c2de617f3040582bcc17161ecb0ec5a86c4131e08a50f4f676e6190ad5b90f429630503720baefadcc5d6ded420a7eeadcc75cc2e260b25064d87a6c133616f30bf98202c15e60b8b0f658762d4362e9c104c76c6e62aeafcb9045185f5c13eea6b8e0dcc5535ed4181b98400875cc164a1713064d87a6c2de617f3057987b2c535db6b98aa68a6c5ed421d51276d69ae6164a0c850eb982a4c19361e9b0b7985fcc15e61ecb04359478410020c4d515c64ae62a9aa7c16d9868ae6e846fcf10ec060ae62a9a43e4fe5cfd4e42f061f8304eb833dc2aba1f5d0642a9ce5097251e1057985bcc3c360c4d0a91612e73e72159512ae8786c1a3616f30ef982bcc3e9616cb0fd5831344af2fcf15ba08200381731e1b068d85bcc3be60af34f8467ce610020c4d0a918786c1a3616f30ef982bcc2d961fab36d769ce7667208950aca831342a461e1b068d85bcc3be648c10b6587eace845b33992ae8786c1a3616f30ef982bcc2d961fab28f08313415ea8d390b8a830d491818d39ba118c7c3ea731fff631c85b5c3eee155f0642b44e38a731639051c82f75413222d504f5664e62c464c2ef49cda7944a91a9398f659d0142fe6086330886c4e611822b00e89cfc7642b2a0c4d591c684e6199616cb0b79877cc13d60d1b2f5c9309417b9ae39dc84b34239c731fff06528327bec731e99064c826a3ac730b5b3df085d6c3c5245f0e31cc2e652472084d0aa6bf5043cee0c5f451c83215b7b18a398f4a856556473593d54acbb0e32473bc3905ab879dc18be0c850eb9b556378730b254fec770e68aba5c5d1ac07b0e619ea0ab53e7e87a3552b2d8f15460750e6164e08a704ad8236c3b76153b7c1cf78241351b8398b6482e2c2b3616290f2982dc41686bfd904916c0e618020a611fa8640e63dce1de705f38256c11b60adb6aec6ff661a3622713c1767f6716e20c0176ecad76417620a710b38876dd8fb21e730642ac7638fb39bd90fa885cdc110af1d8edecfa565d7b19bd9d5ecbaf66190a8e58d5ecc2d8507b21db1049d85d6c3d76a3d90642a856347b31f490608858db07b317050b42822dca3c20c4d10907b766162e0c570642bc7631bb315ed046182c336bb30c8554ec75766158e0cc7043db40234bb30af30ff985bcc10160c9b0bf582a4c8bea2158d4ecf476416ee095f78ece65651cb1b1d9daccbb163a3b3b0d90f52826dc2a9e1d9f0baf8337db5b286d9734c8783bddb30c010ba8877b42cba08a755b48236c1042)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6f1ea487c15ee49ebe585428e374f5c2c9a4c5f2c20042d92c5e50bd887ec418e20c29049b87edc19ee1e010b8082724bc5e0b6172f282a152bca0a376972bd6932bcb1719605279797637295c1053b717975dca17830fc18594c105e093f0f118786c1a3616f30ef982bcc1716098b0b65854c563721ebf4ae0af3942d1e17250642a86c35dcb0c85477273b9610fa1762c772ee395e9cae6e558dc9babd8b49e6e5c572ac6e4119e1d4d7e8487e3cb1a20b2544b07ab963e220b256572d69943fed8ae5d172a5705f97292e4e972c2c95b18192e5bdf7a33942e1da2e5ee7287e256372b7655e72c753548e1dce5c672ac6e42e1e1d4d47ac87c3b19cb17257d527d3962a9e1d9f5872ac6e43c1e1f9f0b9287535fa12d584dc72e7d942a9e1d9f58728783c2e3217256352b629361cb80e505649089d3782cba504b89165b01cb0b612b8787e7c164a8864cfb2ead9416c2a7650ff0b9d95a74ab765846785c3cbe260b1ef3b2e0a944d41a7658600879742baa1dd50eefbad9494fa09def5b2c7935b541ab65cab2a7905854af365840082cc43ba217d17210bd5942de61e1b05919357413861f9b05ee8202d8e82084b58b27d59610020af305c5ac5932acb08010ab98765474b6544b0acd87e6c2de6080b05858212c16621dd10be8ac597764a1d80e8b2c26551cc991658aca8765538ca1d951d2d8566c173616f30ef9857cc16160bab5e32639961002d4a15a60b990578ca0bab0bd587eac18d6603d0b79827cc3be6080b0fa5827ac2e960d1b04e585c8df8ca095d04de822e43d420938fe32de384fe45bc65857abfa9419e99c65840085b243b921f9f35d7bbe9580ca16f30579a7a954f4a16cb04e5877cc1016170b063585cc42b820af4e432f0f0418bd8865b5d7a2a94877ec7997032641978782087ef032c2f75114a0c92e032c242c16160ccb05d585cc4e8461e50f7d2d59854f4a0af30b798332c17560ab9067a87d65d149a7a58400a7a943b0216cb04e5877cc1016170b063595b43974b15250b0f88a0415ddb3a5ca308e373a74b83a16e3064e963cb6421115828256c2fd24c26fed2cddc4102294611c6eb8d050242be214c908e96beb4b1fb72b87829dbab4b0a930649876f415fa0bdce2d2c30043cba0a230aea87754187a093d41848277b934b0c9b054d85a6c2de609f30ef98586c2e160d1b6410a9a93fd4b08010b98bec9416619ea5840082ae41972d6a50b85877cc3f564daeeb52c20042e62cc61059869a962e861722e352c32ada2c28ca4fd52f3664f292eb2549e0a86c3d54bdfc12007996db954b82a53d7062a9615e61ff30b798202c17561e1b0bf595fcb854bce611c6e60a9615e615f30ff99b8f42de61df304058786c8a798ca5865582aac2d5616f30ef985fcc15e6098b0f8582525a14a1548ec52c5b242b4a76e0f452c2f751d8216fd1fce622962efa0afd279b82c8ba14b08010b9882cc43d822a0ce052c5c95d64a1648ff92c2e1c3e4e20e1052e82e4d8b822051053999523ee4b0c9b0f4d8266c2de617f3040582bcc3d9699e0fd92c5705e981bb258b64858a4149a3ec0f592c5a2c3b1643c50b798202c13360a93316293413c64b16c90aa48252416e20a090b1482e2c2de60c9b1f3c8324c17ba177d12a46d49618021e5d0aea877542bea09dee292c30043cba153158dca531416821e5904ac85564126e154f0417878bc3f020a41051e854f4119e1d4d0592832156d8a1ff70f88a8894c96e44c337fa85d6c2e76094705a385e9c19ceda2504528593bb44b3b3d2b6e9117410120b8505118313c2c9e168915a18560d6941a225842a8595412aa16850f4287e3c171ef5c50400b2f1416b216654be28593d678ac8250b798282c19960bcb39dc82ae41472163967e282843904b08010579858acd78a8fc50e9582cac13e61df3056587f2ce7720ab9051c858e43b02cfc5d89c82f731f8b084504b882b24a1826810cbe2c27ac17d617eb0b7985fcc10160ccb0a95824ac3fe6d3c5055c72f16189e4ae10b27acf163e12cdc4e9e2c20042c9e6bc566e287c255b8a0b590b329cee4108a0a39249b6b716b2820c4ee6e2c332441ba17c4fae2c75cd9b32e9c5068d877cc2d360c9306718593cb0c616895ecc87b3bd38b0a230be182b3c1246a7c17b5082d0c2eb61ebb047d82c1c128e0b470bd38560d22f217f50549825d417461663462c6db163f12cf09636285a14b4ca1f8ee362c2e4d9b325a65235bb0c143f1e164f040abd314159eb5217b50858142eb61e31065d8321c3f8a17c52dfa82e25fa1215d3221691abcdab208d4fa62de3143e4af2850627653162d92a8c5061487edc19ee09f7053b87534164a0c85692c6a31618021e5d5c3cb1e142baa1dd505ea85f543b3e093f042085904187a093d37578277d108a0b0f0e928288c190acf094a228cfcc16c2c8450bad82d1c2f4e09f50ac18321c104e15670673b4d14194a0d1ee9a2c347c17260a230eefb0c256a423db17e2285f7db3520a6f280c820558c8a09ef0fb283394115e91450ae987b9c13ce1de705f38256c3ab608db056d8561c2cce1dfb043d8fb74c5219145845985f8c132615451b6387f14104a17690f8e830e418120a5d065c82c9c1996095b0b7999ae42d86b838e322c2e1411e2b24504ad876ec13521e3104d88a14416b258e151846c916150e0ac70593aa52414ba6ce7385a88243f88b0b932a2e8304c2b121d2d04c9826a4163a2f512397854cc11c594458b4287a1414de08af642285d6c168e15f505b0ab8e43ee2de48e422fda843bbd88458f88857d467e615470ea382d1c2e8e09550f428256c3ab6175b046d876ec3dce1fdb049d87c9c41c209bb052e82b243cd23edae3c2f4c143c4a09550fcaba2143a9a1d736a42bce154b098b85defc8db03e70bfd850642ab6152b821f11395c8783cc9ee165efec2c22943e4a1e0f4ec2c2bbc11e26d32d6c2d130c2eb60b5b05a3a061418bdd5858fd78abdd7bf20b22d2c2f7a15b30a95c10f88a9f043e1dd985a26185d6c16b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dbb0f13824ec3e4e09a90ad8876c5fbd208190ea8820743f39a4758f1483005ff6a1741743a876c530eb17510b3f7a1d62c76153b04ad8236c2f8e09270453859fc3bda1f9d4b5a87cb41539ffb584a8876c42c76095b0fa3abed62cfe1ded049a830344a15b7b5840085b246b0225d30bad82c1c190e0a4704a382d1c2f4eb8b56e1c875cc2e4a0a830436b9ad43c5215a9222eac6d43e8209510ed8854ec11b608a7052e85974183a1d69046a833142bca0a1f71828598c3b020a93064dbcdc42de608a10f9082e2c2c963d4923ae6c6d6180217417f5a856c43b6216610ba89874bfd6b163b0a9d8256c11b609270453829742cba1ded0f9a857d52d6b0c75054e79ad61802dcb50ba0acad42c76153b04ad8236c3b7608a704d4829741832e834d95ac30042b621db17ef48598412b615f50593b5f443e69dcb58511bd0d5d96b163b0f1d854ec12b61d5b046d876ec3c4e08a704d4829742cba171d799a6e2d63c4a1f950541821b4190aa0b50a9db7cd411b608a70b2e877b42cfda0b58511856c43b62943571848560bbe6b0c010511858ec3c76153b04ad8756c11b61dbb0f138229c13520a5d0b2e85c742efef3350ba0993dc194a16250ac1b0223e66b0c0105c0825d5266b15f5719ac24d41039a33586008288d426a09550eaa82a94114a16a51ac085d6c16b6173b065d87aec168e17a70ac187fd42feae9350fa49117412420808f49ac300412c217410b10876c42a7608db0453b6ee414b9a135c21a85d5419e6e2354d1a82b252c6a71b10b1d824ec12b6175b0edd97c4c133d96358f2d82d6c12b6175b0b1d85eec2b6281150ed8668d615761ebb04ad85d6c127615b10ed8ac0e43bd2333cf11ac288c19920abb0f5d826ec12b6175b046d8796c127617470fd3bd0d62b621db16a1ac560d286b0c010ffa85fd42c42a960c21ae975413261d73541a760d612b61f07741ac2094133da835e9ea82a0c19920ac95dea859fc18020a2363ea876ec1776095b0ead858ec2a8e1da704338791ce3621e850ac182b0c2feac16104b0825d38fabf3d50b8282c9537a9bbd58f2d8b185dcc19bd5cde09570c143e177f0f56aa5c3e7abaa59222e9b173a7ab0a23055d87aec1376095b0bad8236c3b761f270ba387e9c14ba165d0ac187fd42cfe1ded0b068af441351a5d5867385b9cb2ba175b056d87c9c2b767a5cf4eac7ffc3bfe16d70fbb82c943ae682d4e8eaf1b54199191d58f2e8796c19b642c304ad82b6c2a8e15a732db87fd42fea1e350601832f3edab0abb04ddb5b5612b608db055385d1d6611c6d58600b4b542e821d51516a82b24157609bb04ad8236c154e1747137874b5618020a610b84be0e345ab1d5104f88c8c305ab1fff5b2a875bdc2aa588b0fff87a14135ef9552afd830043cba1fff0fdfb7d541992bd557c6ac2aec2d7609bb043a831d412b61d5b046d832f43cb61f470b6385d1c3c6a174106069f4443aa20d0cefaac22241512a75504ad8796c10761dbb6b2a824c4ab86b5590b5869d562c760abb0aa382b1c1592d3550aad82d6c3ab6175b061d85eec1262f838e9aac3004ab8617410fdd8308411b60cc713786f5563cba0cc9055d826ec12b608db0f2d8571c2f8e17474d1885d342bea1f2d063e92fa3f2ab1fff54aa825fbb2ab0c010f2d876ecf79da9558be1bc55392ab093104ad820ebe2ab86715eccb4556bf1ecd9948bc785563ffe0aad66ccbd9542d7e096d04bf85f0d7b321e8504d7a3956bf1e9178fb2ae19556371b6558b7cb9953acab088905448ccf3ccab1fff0b42875bb8cab17ad5d2a619561022164d56306e9562e1eea556b8a90443d4ab0b135782a0d042caa9904f92ac29353c8282a53d70ace95e6c9a255852e857b446a582558aa699133f8ab0ccb0b6585bcc3be609eb068d8957417b98c55855cbae541971b4558bada8083a8ab0b130642be15497e6087f422afab656329f855e42a87535d0aab195053f7a1562eaaf015190072157412ae7950eaa85d5464021ee70af38256c2eb60abb05adb3e54109a8f595e72821b43e1dcf958ea6933fd1eb2bce50f37a2e143e1de795caca875353729c795840082f743eb273b90650824e3372b086d55ca7ae568f6e0800d5caec655472a0b5b395c85d6ce96e44c304aaa5c53472b0c5f0f87a5ac5132a154705a385d1c12b6175b046d876ec898609bb04aa9e08b2b2b084d58ca821b50ce21f0f395ca26542a8e0b4704ad85d6c3b76c020c4cae8615e2620c00d8cac30043cbaf6a15b50a9f04801e175b04ed85cec168e1dc70413a06142e9a165504aa85a15f8f274b7714a832f4f22215fd0efe824d43e5a174104c482985a872165d0af6877b42c1a3e910b5878a5618021e5d05c9821f43f7a0c7d053e857d418ea17410ea8a5f04164215ed0ef68fa443fe216b13b978f2ac2e3a8379052e8284c7439e8958f2e82af43a861f59065e8248cf222091b0fea95d9b412b1d4d7b8a879dded42a7c10bad82d1c10da8185051b82555f8f1f7158baaa94546401d7158eaa93cbb2e2b0b5b5560a4e934e2bc5250f39831543aaa17551900833cc2ee61ee704f38579c17ce095b0ead85d6c15b6163b055d8551c3b4e088705ad87a9c10f6b015042682935aa2ab1b962d2754578a2a093772f2a94571eb21e76e28ac3215f2298515e77287973f22bfe150aa7820bc3c5eb1b90467bf4243f1eeae50ed8856c4164acae51d9e83325022b0a69262e7f857342a0b61670abd855637295c10adf73857637295c10f5f7d857637295c13df787e7c2e1e0b254484b3665d64ac305610a82c7b342bf01547acbd2c418be1f0f0b92a48558172255cc90ac5c95d029e215d8dca3d64117dc215e60a8f524171658e10b798332c1936d5a5065c730563cbaf72504a4be70419260a9306048332c19c616f305128566c2a7255d7509c7a0571eb26271062f969943cddf015c7ac829fb602b8be504518328c18a60a5304fb878bc2e7e1d5d0fc985c4c193616f3057982e2dd7cab1b90592856fd2b82bce50ea6989c4131e) (ReplayFast.packedGroup 6 0xd90d0b0c83214172a086d6628778b7b45a16570fdb831dc2f3e093f0b9fb18b5c21ab5250faa8f7cd3161c62d8f8882c3c2e4a0c854826768b6164a9a2dda1685f5c13ee1df70f1782b7cb88e0c9b0f4d8266c2de617f3040582bcc17161ecb0ec5b5a35b21a1d9904c783215b221b42d85c9b2d342f4a1fa504328215c2b6e0bb70ea787d7c2a52172905a982e64190a902d0f88a4135fd61902d8600879759d9a175504aa87a142d0a904d0487ba735279aabcd04ad8796c3e0e0aa70ba0baf05d79a0cbd0f1a857d412c215610be28787bd79bc0cd0f2e6af363a760abb0bbd8241c3ccec2cd056464f3618021e5d05c0824d43aa21ff50afabed343f7af9cd04ad82aec120e0b270f3383325b99a0a5d049685bbdbd9a1e5efce6c20ec3e8e0931536685ac3d39b0c010aa382d1c2e8e095b0bad8236c3cb6083b049d826ec19929ecd05c089dfbbd9b867154b867b361802174106448787b9d9b86cd48268243c114a1e1eeb66c24c41012b0390fa469b363c761d5b3e9a61b37759a904d04876eb37999a095b0b1d874ec1576177b04838551c3cce78c32b8b82b243aa2c2cd8404b73343c6a1763642c773363cba1ff57da6a1454a259cccd86008796c3e0e1f470553a23342e8209350ea895c5c3c76093b0ead85d6c2d8e0b473e8889143119b1e5d57a6baf057e9a15f50f1a832f5819b0bfd0afe87f143c3dbf4d86008598412c23dd10ad86bd36168e17470bad8236c127609bb581c83323ce9b15f53e88b65845f321e0cfda6c7974144679110ffa832f4f04a1582e5a6c321418021e5d6526859642ab20c970e9b87e0414820a3d0a9e82e65ed42a7150bad821b43d5a173b0f5d82c1c168e17a70ab387fdc3d9e1f1105118560c3fea17f57f26879543aaa08f30564833242ec6092d04628a9843bda0808ff26ed93412aa16850664824b411120a5d0593b2555a871b64db4578f6c4ae2e160d0b2e82c9c12b61dbb04d482224adba1f49055282023949b0c0105c9ae6350f1a0bb10538859c41a2e16f705cca41342c6e1f49055d87aec12b6175b0f73824ec41c232010b76857b52d1a15d34338875dc1166bd99064d85bcc2b361e53682685cdc3d0a78c2e826c75944415904d8436bac959b32d78ce026c2e2c3f1616f30ef98786c19361deb064982a4c18c65eb9749c82f73af1b0801235bb0c156a12de8d0ec061e37771a0b996c866ee36100216c90b4887a4413ae0b99422ab06e54f82175b05a387a9d0b1a15970be1b7635db1a7ee0eec6e3d6464028184f6c6d7e3dd12a56a5623c85bcc7e3a0c9b05f2af664192639191afc616362d0a8255495c6e63616c2e98d068bb5a33d31bc98d0b7bb5a33931bf18d05d8b5a33e31b08016b4687c442c6e086d5a84bac959b321d816182b7a37c64a0d190f0c8f5254de20b8b15f485bcc7a11d68d85cca3ac32d1b0b930f938579d44aa20e0c346d5c3db219fa8d8556829b43ada08010b64bc954152216910b8b87d5d7b32169b0ef985c2c3fc21d30c146c7d95f11a1f2ede46c326c3d3616f30bf987d2c3d967e5ec646c29943eca60f70f4b75237491a1d6d0f36832fb491b170f05368223b091b084d49987e23617260a65047283394135215d30bb487c7418ba16ed2674742363dde08f13ecb78236164a808cd046c31542ee6db0cc046d3ca4114a0a4edf86c5fdc2e4a6639190087b9c99fe095b0bc7abb042c760b613674856c42f861df30f68828ac2ff1db0d85c98796c16b6095b0bad8561c2bce32012fb874c362f865f8f56868794b461b0b930bdd8579c102e15d3358a83394e5a609a8d686c5b8d9a1b0be57706634361906a60cfa86c2c95b219b50d84008aa0419721f590bac96edb8a1b0b99395ca5703f21b08d532e885813b21bd455538a6643615e61ff30b798202c193617eb3b5b6c4373162f6a0e886c26fc3c9a0c7ef086c30043cba15d50eea820fc2a7e1ddf75b28277bdc1b0a1d0ed96b8361132169904d463837fb4a8aa568b26d8363fa60acceb06f2a9556c9960d84eb85f5dfa81a60d8a98bb0338c1b154d0567618363cba0b930f9187a8c134615a30ed18234c3fae15f70b178337c167e0bff041e878f42aa617535606876fc1906ec0d8bd6ac6e3581ba3350ac7b8dd41506dff50aa382d1c12b6175b041d876ec12761f276406b89d4135217553a887203618021e29600682985607216b10baa855a42cb9c00d999e85ac43b621685049877fd73dea8bf50f14b9fd537ea0c011ac085d6c16b6ffb50ba079fd618020b814dfa8d6042eb60b5b0523ac6d337eb17050b42823bc2e4a9d74c5fac288d1eea8df50ef485fa414ba1f27045385d6c11b617a70673854ec2b62095504c98560b1beb0c0104d4876ec177617bb04ad8756c2eb617db0b1d8589c164e08bb05ad829742cba81f505c08258414c2b0390afa85ac43d0abd74c0fac3004171217410496a4cd33deb0a230baa833cd79ea095b0b1d8211c164e1da70ad8876c560721de9557a826a42f76175b05adb50d355eb0c010ab4825442ea21f9d0ba08556c3e6a1d5b0afa822ec125a0b88de7ac30043cb61dbb0fa3b63d41352d4f50ba08ccf55f69d4f586008288c12c2b0390bfa824ec2eb617a70ac1763d63c521de90bf4856c43c76093b0a9d8756c2eb608db0f1385e9c114e1f9d6fba87a24133ddf7586008288c2e821583719a87fd31eeb0c010ffa85fd412c2eb7504ad82c9c14ba17e90496826a41712253905dd7add618021e5b0edd8591c2e8209a9765a858844461e375e6ba85c142d0a08ef0e92b75d37aeb160d0b68775d615069d758eb9821b4b4c9ad75cb5a829739aebc1750f2d8556c16b6095b0ead85d6c2c76154705938791c3f8e17bb0ad8876c530ea09a90518820642e5a1f9d04ba857d42c1a167ee0baeded418aa1d550679a91d5c4eac6750511a99d42b621db17ef4a50d412b61da70ac1699d7b06a163ae33ac30041702167f049a875442bea1db10b1d8256c3b7616470be3826a4df260974f13ac551c3a8e0b4704ad8756c2eb6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff6faeb8375209a0a8f2afd83325f1aa55fb5eaa783763ffee6550b7cafd753aea0a8edfaed57edbea9df5d8fffa4134151eb25d642e8796c16b6095b0bad858ec3a760abb0bddb91730ebb1fff61ae825fb76bb1fff7b1c856643b7617bb05478256c2eb6154705ad87a9dd7821e03482670d763ffe0a836aae82d559abadc5d0547ba755af61cd5d8fffa1574151e82d56bd875577a2ba16190fffa15742b320a8ec2aec2eb5ee4aeb2566cc82a4c1926f9c10b7187b8c199616f32682745763ffeae5d7b2e82a3c175aeb2566cc969948d6e09490f04a04635cbb1fff6e2e82a3decbbc65d055d87aec12b6175b0f2db1e738cbb1fff066482b252c6ac79d38d885d6c2c76095b0edd97c4c193db25df12e82aec4d028d60f12ec332415921df10af8a58d48f3ad954ee2ecf524175a0b8b0b798326c15260c930b7187b8cf971945d8642b6173c8bb57170ba88754413520809044487d23b0bb1fff53ce82a3d50bb08a5064f7217618021e5d63ce85d6c168e1dc7041387a9dd782174d5f28832f43c6a1fbd0afa831d42e821d512b8b858ec3c76095b0ead90cd34f3b0a83482671e76127617bb7dcec30042b62f9612b8b66e776b3af7c149ceace742aaa0c857cce6ce76190afc1d50ce64e763ffe1e2548eaa8085edaa175b0bddbb6743a4a0a8ef6cec30043ffeae0d0664b4a741591b59d8f738579c12b6175b0aa382d6c3d4eb308fccec7ffdc33a1e2504928749523aaa0210bf782a3dedaa175b0bdda6f03c33bce3950cec7ffd23aaa0217b6a85d6c1476093b0bdd82e1c118e1ec70af3a9875153a1e03144f8564c3bd61df30fc5b2a747a920c9f0609bb5b412fdca9d8fffaca73153b1fff494eaca77a3aa0a8ee94edc28c193d929d8fffa18755a121d6f5efcbec748d6e1ef30af9827cc3be617c3052d82e6c12460c9f05c987ffd7a3ac89d06718304c2fc6097f0ae98774d9a1a1e52e44ec2e4c3ffe09930ac9996dc3d0616a704d38756c11b60afb04438781dce3a15850aa28558c11aa15d30f42822cc519a09aef38ec3004104a1fc50f30874e3f63b1fff064fa34757a3a961d06098564ccb6e1e830b538269c3ab608db057d8221c3c0e1585768e6f47610aa0c1513e495c5bda3b08250fe2876243a718d1d860082e4c3ffe2cf30eb7bd8743ac615630ae98c15c142a159332db87a0c2d4e09a70ead8236c15f608870fe382f1c2e9ae61d04bfb38742e821d390ea8828959ac216b0e70ec31d43b121f2cfb0ec7ffc13260c134b0ec25fdcc3b09ad6cd4698763eced6d50573618763ffe3a5b0acd82e6c2de61df30665857cc3bd6f5f9235b875bc19720ab9064fbae5459e617eefe0ec7d542aaaa0210bad85eedec71ac1dfa0eac3b4173e841cfa0ec253c139ee0ed0679a83b5621a15555a2a610771bdaf01d7bb6ba0742aaa90ecf40ef83b58142a0210badac433e03b0b930f5485ca416a61f5304878766511da0cf30b52a47554042f6d50bad8332412761d270f938597414ba9bed797685d1c11b60ae70ac9854b415399bedb2db87a0c154e16a704ad8756c2a8e1e670fb382d9c1802cded56f69b39c6f7e17414b5a82985a5a1aded8a968344b9bdb1689054e637b617261f89587687aa43f4a08650a9485ca416a61f534cf6833cd11d999edc47682e65d9dad6ed32db82a9c2d4e095b0ead8551c2c4e0b27045d8221c2a4e165d052eb67043c3e0a9d0609820943b1281f4eb76fcbb42a8e0b470ba38256c2eb608db049387c9c15ce0a5d6ce08564d91da0a9cf976c300566121ff50bfa82a9c2d4e093504ad8756c2e820b270a93ab5d3d9db1e5d0f2d8556c19b6095b0ead82b6c2a8e0b270a938569c14ba65b7798487fd43c6a0cbd043a82a7391db0c130f0f623b63ae60a8362966c3b7eeda0b994876e83b5c1db1d736bb6683b61726eaa50fb685974164e1f2704ad85d6c3cb60aa705a3acc23eedb1e730679b5db61506fbaccbb6c797417261fff05c18290c2c8616d30f698575c15ee1fcf0baf878fc2ffe1fdd0b1e827fc190a0b9956b687a3c1506bd6d8e92875cd20999d6d8526b5833dadb09ad355b6b5b61626b56ce6b6c322c3ed60d0905166d5b63ae60a830592af9b42a8e0b470ba38256c2eb608db0f2d876ec127609bb4de08207dc2da09550eaa8d603c2dbde59066482b243afedecd38d86f9b61446fa6d0f2d8256c15761da70ac187fd5ccda09550eaaa3f43ccdb0cc90564aef542eaa9634fd36eb1b4144609550eaa82294154aaa5946b08d6042cba175b0ef685cec197617a70ac187fd42fea0935749a820243e91ac6d86008288dff5a09350ba0b21b42b0617f55fa6831d43d0a16850ebf876bd52aa176ef436ef6642f86d154e436c769c2f4e1fa704ad85d6c11b61dbb049d826eda5aa0cc8ffd6c288c3fea15830ed382e9c3f4e095b0ead8236c2d8e09bb06868332415920a690ea8b6553f75b0b93755687db411da0aed04e98335c16ee177704e78573c12be1fdf041f823fc15fe1d290f948754d0d5a0b270b9387c9c114ebaad04ad8756c2eb608db0f2d820ec140e0aa7059d87dec1a0e16c704b387aec168e153b75e0a1454190a0b2548268323c3b32b6ad066482b24e36216550f42a8944126a1e353e976dab612aa0aa573a697fa42b6209356b6661ab63f3a1f550bce6eab6164e095b0f2da5703d55beb2d066a821dc2e9e0b9f6b4682e654f82f6a15b5085d6c13b6173b0f5d82c1c190e094705a38771c104e1ea7059285d35495abd716ec6692b61a1edd8d0baa821542caa09550b42830043cbacf2d049a878d42e820cbd0afe82ff4123e0c010512829843d12d4390b2e877b42bda8df4e796c30043cba79117da6857d410fa0a7d714a825d5a11a0b810b3085b1528f217f0f596c20058a5a17990fcc821642a6e1e4f04a782d3c2f9e0a2f6b4682e657a5b0c85059287ce419961ecb0b7985fcc3d368455054987e8c8a5e858d0bc7714b62d92de2d0f52826942b4a1f9704db876dc2a9e1d9f6b46b84b43c1e1d997a86784b62e4a) (ReplayFast.packedGroup 6 0x1e8f7541c7c45a21ae2dce541c20043b026ca105086ca0f8b7a8bbce941c2f5d200592838fff826bc2f861fbf04919e30c3ea209430b1d878ec12b61d5b0f7d87d1c2ff616c70f13856e4181a0cf9058685b9415ca1fecec41f52343ae60b250642a6434c0ae6ea95ecc8326c15361e9b0b79827cc2fe615cb0b15827ac2b360c5b0be5874ac2c361ecb73819ab05a61a6ee0f381c2e4d940632010f87ab40d3a060c0f0be1b4c355a1a080f0b078794cf1861dd32232854ec2ba60a0f78c28236c142a1f651a696740e2df21eb94c816b40e16c295c10f7aad43518aa1e5b4c048203c2c1ef18505078256c182a1f653c6c6640ea75a4bad415c85d6c16b65fe90b1d878ec12b61d5b0edd87d1c2d8ed603050782e4c181af1856deeaaf7414ca0ce57dee8203bac0716c905c2b59c42cc641f5040782954d78a967104b885bc4d0322b98e501c7b9c2bce0be704ad85d6c15b6163b05ad821ed2b82fb9d0f876f00fe80609df04df82afc119e15576201a0ef3e807c6390542859352c1a081148b2a383388070aad6c0182d7dda7a1f9eec01c3215a0060a770f5f8555d7ada3fa70eb9a74f3a007153158dc6400e18021fff04a08550419220b17062b87b5c3bae083745fe82ab56ffa1575769e6dff63aae0a6d0eb68235c3e2e1d730b92af664dd52990d04cd8202c3b1646b7555e62ff6190adf3d0eaba97f43ae60b250f88be3f387fb1d4d05ccb14354e2a0bad0abb677f62ada8bbcf6fec323c3ada8bbce6fec7ffc13fe1dff0fbfa07f42d7d95fd849d85eecf761a5fd85c987ffd03fa1f23056987f5c186e15f705fb858bc19be0b3f05ff877fd43fa0a85785e687f63a9a0b994306607f63ffeebbd677e8315c3b6e155f560e8317b9dfb1fff7d7e827742bba17d7041b877dc15be15ff05cca02f3f5fb1fff657e8775c2dee1eff560e821fb95fb1d736f3e8321418021fff42be87904192215910ec882e4415520b17054b8795c3dae17810620824a416528f7d0f12855543aaa17575c7ebe3f74f3a1f16dc7ec2e4c154a08a50f58858ec3c76093b0a9d8256c3ab6175b046d87cec3dce0b3b0f5d8229c2cba0a5d0404857b492221f48c7beeddf43a4aa79cdbbec7c5c3b32175705c987ac52112163b0f1d824ec2a76095b0ead85d6c11b60b25054187fec3dce0b3b0f5d85e1c114e0ac90b2e82974101215ed0ae9829cc163a0c73046a8235c1a0a1f650f568765dd0da0996c2bec7ffd02faa97d0fbb823dc3b9e8c7cd4befc5f412ee0b1370767c5f7583aa17d0667b85f322fb0bad0b67785f62bbeedbcd0bec253c173e8bbcc0bec7ffc1a2ec0bd0b6b779f610021fff0b8282d542eaafa7d054085a04192216d7058982c9415069a2d05ab7e9f63ffed27d0454854dc10ee08f7058982c9415069a2d04bb749f610021fff4bdebb1f43f320859054b8253c3b9e0a83505e7b1f63ffeb47d0f6ba31f63abe0c3f55de6d1f61802b7bd0ac88764415521e570bab82e4c164a0a830b4287a142d621d9704cb858ec2a76095b046d87b9c114e0a5d0b2e857b42ba617c3045982c7545ba08d74338a39557b31b7bdc5deab0742bbd97bd840087ffc3d020981058b856ddfe7a1f76eddec7ffc3a9a155ef5dec7534e9f5abbd8592875cd69b98bbdc1de82afdc77aa3bd420e85efbc77bc3bd51dec79342f7dc3bddd56a46f3077b9dbd042f82c4d617a0a5ecedec75cddb7b8dbd05cc82a0df1798dbd85ccb96f5fe7ababd0f8887c3bcb7b0b130541a74f38b7b1fff0bcf820fc147e6eaf05ccaa6f3d37b1d654e6e6a6f63bbec1b90bad82d1c2f4e0b1362d2646f617261f6d0476a1ab3837b1fff0b4b82f3c185e092f535e82a0c164a1d736f9e8233c3ada0a6d0ffbb93743d9da6bde30682c4dbe7ae0bd04676eaf63c9ad68ced5ec7ffc9b861f115a6e6aaf67a92d0bce55ec7ffdbe7a16bef95ec5e0c3f06093f0aae87d7410fe1d736f9e82a0c12461ebf7e2a8786c1a361e4d65a685bcc3be60aad0eb682bcc1716098b50d885a3bf17b086d538a6e2f652161628ec5ec20042d02df3d0aab6a2f6100209816f9e829dbe17b0a834eb66c2f63c9ae0ece85ec2eb5b6e21548f05ef83b4159da0bdde968333b817bac1d05ab602f63ae6ff3d859282a0db219df3d8aba820043ffe0b130eb98320d4c1a17990fcc8216418b20a59044b82a5c3c6e15370f278253c169e09cf0ee785f3c3f9e0a2f0b17833741732dd3d0bfb85c9418da0c4d7f60774f6808ee08cce9ee34355a79ed3d8a98b18e35a7b0a770aab85c3c137e167704678277c3b7e085f0eab87e7c3b32993d0542a75b3327b0c85471e85d542d0a1e850b37832bc164afe3d0556ba954f7de0cb1521e7f8f74e2ad48d5ecc8326c2de6159b671ec316da6198e3dfa1ebf0f43aaa32010f738279c2bce0be704ad8756c2eb60adb0b1d82aec18760b5b043d9efbd6eca0b9d0ad8989c5e58209310f149e0c3f87baf050592ab0f4155a7ceb621e6b0f74e2ad48d35aeaf663e87b084d7c1e82ab58caa7bef521edcae4f1cdc43dc1a0a2c05fe49f83dd38ab5234164acd995ecc9baa419360a9b0f4d85bcc13e617f30fa5858ac14d6096b0fb5827ac1836159b062d874ac2c361ecb73ee8c8042bce8b01710a79f7710b2080d5782bcf74163dfbdd8ae9822ccfb41dbddbc2e9c6a4c4ba09a8d5eec7d443eca8dd93c2e7cf76d78aeedd0af7a777416c27bef5a8689f7c16b60caf2294859bb3bbbe215552caa774195ed30d5a86b1e5412ba1db504e187b8cbf1e1efd0f29aa6643c7215b32469b35b353bb0c010fa887d944c7a1db105c0858ec3c76f05904ad8756c90ba1f470b63830351bb1eedd84008598d2ce216f10f789f2dc3b02161d048482ed43fa20a2d0fe687e3419661f4d0b119745412ca2434c56ec5eec2bf60c0705c38fb75fae1e2ddcbb6831fb45bb0af30af985bcc3be61e1b47cc77376129a43e4ce6ec2e5417ca1e5305a18248c80c22b20da6ec7ffc3f7e9b9d526e79377b8ba855cd26ee51750ebabb5d0541830043cba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5fd2b8782d6c2eb615e71900a419337c7df3d0f5fa778c2adaa5fd0ea6b5a3410fdd3e38b41bf78b27c7080141f18260587c70a837ef160f8e1506bde2fef1f378d5bc5bde38592bb78bbbc71d7375716778e3ae6ff42f6f1c75cd34c5ade38a98bd78b9bc716a9054bb4a0bebc71d730fffb278c17621fb705bb87ddc15eedf3d053b875351c46a2e30e92828db93c70c010fffbbb8c3a820ca9068b854dc11ee1ef76f9e859dd1c4616370e92a698bddc70b930fffb9b8c2da609ff6f9e826fc3a9af2e2f371c7ffd15c60cd704e7820fc3efe16ff6f9ebab8e157ec0c34efebfd0b15c7b2e37971c2c9545c5b2e3f531875342a9adf3d045f68b8e3ffeb4e37471878dc169e1dcf0fe7b7cf43e9e8e230589bfd0c2fedb4e3840087ffc190216570b6b8575c1626df3d7fa1b62f51c461716f471f238c3f6e9a62e471c20042d921fff7b3182ab56372eb255531a698c2f621fb10638856dc3eee0af70afb878041392bb8305cc875b42aee0a3734fa9815d7b32c9a9054a8326c15360b610b79827cc2b961f6b04f58566c18b60d0b0be585dac3cee0a517b8aa458c3e6e1eb90b42989c4975a53ad40b197fa42c76095b0eddae58c979e42f705ee6e58e1726dbdd68b187d9419ca0b370ae9983dc116634c0e8b1d07d4196d91638be1ab434124655830f296058e3cb60b5b04ad85d6c2c7682b93c6187cdde9460b36fb31c7ffd34c615b70fbb82bdc2beedf3d5531a97f43e22c3fd051b6698e16268a62f531dd3ed9579aa638589aa2f514c708010fffba48c19aa0ad50b6a87b5413aa087705cf87f7c187e1e3f059f8340411020b5d046e82e6588c615750bd683134ee6dc4638f6fa388c3a9abb83068782f7c175a9ba305b0a57044b3a1e5b05ad831bcd182095b0bad933fc2c761587059385eec640215df7dd687bd4123ed08d4c04820543e4a1e316d8682354136208b30bc8a0a33374716c9048f9baa4c0aed08d1ea482e143e4a94a30baa821542caa68c10b4287a14795a1f2f7a518566c3b3616f304f985a2c19960cab05b58326c2ad608eb064982a4c19c60ba30aef85f0d16461f8d049187f343da20c3104a183024109216290b66856a42aca16ed05ca827e43e721d595151831758d46175b0bdd9f73d6d05c6a38600879742e7616fb05838321c168e16c5051285fc4170209350e9c8580c17fa1df4d151c30042e4e08a70ead8236c16760d070a9d85b142d620c210bf87d28ef5520c9b0b79b38f3294715df47ac8c8057e4616c34c9182055b9ba5f1d0bad87d9416b6ad090b1d854ec12b608db0edd87bec3ff617871f6e91ec37e4716c90491b4c8c2b361d9b0b79827cc2d160b6b064d855ac11d60c93459187e343f9a1ed10b04bb8642c5216ed05b885b33164716c90be6858757179d323bd548326c15361e9b0b79827cc2fe61f4b062d85d2c2ed6161b0f65a548da61a17430fd1ad8332a470b930637824e4102a1f392f8e8576419caa904cc91c5f0c18dde923ef9eb848c3ffe0c77051f854fc13beff4360c17848ffc461777067fbfd0d8185fe238fffad88c11ee1ef70b3ba388d4f3a1636c711c75b43e22a5fcdb11c7ffd8c4609bf0b5fbfd0d5a79c6238fffaa88dc9baec230f47827fc3adaea82d511f888da4461d7f0536a41353505d223ffa1b52356845e2238fff827fc3bfe1d5f04bfbfd0c151e096d6d5e7b08e3b9ad823054187ab5c846b423d941a97f43e22158ef211c75b42b1e090f792aa12341732d882ec11c7ffc3bfe1d5f054782a0db57a0aad66ccaf664c0aec04d792aa123419360a9b0f4d85bcc13e617f30acc87c443e9615cb0fb5827ac2b360c5b0ba585f2c2ed6081b0b0d87b2d50ba1fff59e187a1505aacde104d76cf0e10021fff4ce1afa0d6a1a0ab9065ca31543ade09af0eac85fbc193e1f6542e182f742bb208fd0ee085f04124643bd24b96170e12ba0abd5e4685c85298599c3c0e182004158217390ec082a8543860cd905ee87b8cc46da1c38fffb4b0c2fdd81c3840087ce41942ca830660823042d8216c94d6182f742c7208fd0f5c8248c877a4973053c82c542aca675d3d7966b0e12ba7d3d049c8550c63421e530b11ab433a58708010fff87564158217390ec085c8411420aa1064fbc30c157a1f5904d787d95298692830eb76530e18020b93040ab58e4be3a95fd0ba085d6c3be20b070ab385b142c661762f861c2f742bb21ee37a50828b4111a36b8e061c5bfd43060abeffa1c7e242e4acf43066b8273c11fea79ce7a1c7ffd4e861edd04eb87d7c17fef2bd0f7f69d0e10021fff61a187e6410b20c5904a782d3c3b9e162f0fa782a0c17325b290ea6afc357706917ce1a1c7ffd7a8616d753ce6f50e1506904d040085b24152216910f488215c2cae1fd70aaba5834109ad9430b8cbea35969a0b56eca1c2e6577061f5705d6af90d7b320c9b054d85bcc13e6162b04f5874ac2c36c5832d826f90fb08660575ecc8326c1536169b0b79827cc3be609eb0acd85f2c1556f8436d21a2e0594861796ed21dfb842d0a159774de95a939487b4430acb95a95191ac2437e218c8051eb20b56e121e6e0c106655f6fe21c5794162a08d54e6e85e1c3d2e0b57046d854ecf185b44385c9989c4102a32012f8e83395191a8478fc21c7c54152a9b82ec21c2d852b82259d0f2d82d6c2b2e095b0bad85a142b0e15e71900af66419360a9b0f4d85bcc13e617f30b15827ac3a56161b0f65832e41872c58305cb85e5c102a40f1456e6ee0e14dac50d52fe66e0f7b320c9b054d85bcc13e6082b0b15827ac2b3617cb0e958586dc30615970b42933fc6402b9834ae08796c12b615870593b160c172ec98354c1823538b0708f10b319af152ce1b983a5d6a2e0593065f1d54c1c20542f2dc9838fb2a323416ae1e9754cc87d6414f1e1838be1927d343070cd743417060e12ae0c770f9fa3a0b7d071fff0eb6825b412fe1ead4c86b6a0b1d07c5bd0eb682c3b6d070b930af38205d461a15d30b2a8fe630d071fff0bbbbb7f43efdda83dbccaf6633507) (ReplayFast.packedGroup 5 0x3ffed7530bcc82a5c2a6e1e4f0ee787f3c2c5ed312eba9c5b243ffeeb5305d8830a4162e09370fbb82bdc2beed312f5a9c7ffd97261ea50fcb8315c3b6e154f0acf8767c12be155f05af85d7c11be0cdf56a9b7cf43f3dad538aba832143ae60a830592a9e4c3f12dbbd05ccaee0c2cbe0bad538aa7615321a46b767c9bb14c19720ab9061c8587c3e4ad453267f820546402aa532ede82004165e17590fac8587c3b020815456e85c85e732175b06498321c19c60a251a63877a42b623e5978a46a94f2b821ef50f2d8556c16b6095b0ead85d6c2b0e08070afd8317d301216150f18be433d8a70ccb0f6585bcc2fe609eb0f4d9dadba8a71faf18ae8587daf260b2f0fb28317c3ea2c8533c61a5705411aff92e429c79742c76252904ad875643bb20aa71540832f416fafc54ffc9e57043dea1e5b4c048256c182a78d8e7c9d3b842d0a1faf18aeb5e4f3cb2fdf90ae1bf1534f271e0f0eb6876654bfa868d05ad85d6c2bce3201643272e4f15260aad69c98325da925d393d1c985aa43caead12d1c9c30043ffed9930ea0832a41a2e0877047b85bdc3beef9930aba855b43ada16370eb985c94190a0a837f117e64e2cee1683769e7664fca261fff78c9828fc2a7e1f3f69897c64e3ffeea9350c987c8da62615fed0c9c7ffd7d261eff061fbd44b7d278f134689a1a4dad268e930b47a544b1d27951305ff8321537c5d6938642b784c3b7e158f0ab6a778b0d271d6d6f9e87afc3b7e0a835e017aa4e17061e3f0bffbd44b15271e5d0fffa6c4d19261d3d059e82e0c17ae1ef70f1f85ffc13fe85130f47a544dd50609bec649ed24c2b9ee512da49f924da927174f0f17b144bc927f893043b85bdc3beef512fc49c7ffdc1261eff0aff830fc147e85130547a544c3ffecdfd0f8885afbc1270c016789855043cae08374801abc4c2d068e230eab6bc4f26261f16e789fdc4d1e270b3f69897dc4e3cbad3130b9e87c8c17fe0c857ef185a0c3b7e8e2349898563b36271fff06488345c192e16d70aeb87f5da6270c856f0964c4e3ffe85130f2b821dc2e9e1fdf061f878fc167e0c856ff16b44e17ae0a8348016344e2dbed512fa89c2a0c190afde2ea89c3215cc2595138642b4f8bca270cff0642a844b8a270c8578896144e190a1fff7889a244d87c60b830eeb85bdd62258913867fa844be227082f60de6c44e3ebe093f05ffa6f8c3dfda1138fff82b5c2eee1f7f0b7fb784fcc260cd705bb8273c3fbe083f047f82bfdfbc616836ef17984e1002ba130ac085f3c145ec3e2dd09f004c13ba08a3065185f5c13ee0adf0b9fa484dbe7a15bec909c55d43ae6a4130556875b414da098f05bf85c9411260c9b04cd85bcc10160af305c58762c8d6ef6b0d209e97f416c20b25054187c4c1936099b0b798202c15e60b8b0ec5a404c3e22098ec809eaaf416fe1d4d5dc17004e1002dfe30b408275d87c5dfe3c9f185b7419ee1f5f049fa6f8c2d1e1d996f9e87afc3ada))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 65, 76, 79, 85, 90, 99, 113, 121, 123, 145, 155, 168, 193, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 54 ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h54, h65, h76, h79, h85, h90, h99, h113, h121, h123, h145, h155, h168, h193, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

end Packed33Bank.L0Data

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
theorem Packed33Bank.L0Proof : Packed33Bank.R5.H1 := by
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
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b32 b38 b39 b42 b45 b49 b56 b60 b61 b72 b77 b84 b96 b103 b106


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x63e).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 61 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 61) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 61)) (b61 : f 61 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [122] := by
    by_contra hno
    have : (pos 61).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 122).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 122/2=61 by decide, show 122%2=0 by decide] at ek; simp [b61] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R5.H2 := by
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
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
  have b61 : CertH5.Sinz.extAssign p w 61 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (60, true, false) (by decide)).mp ⟨i, (coord (q i) 60 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b61


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xe3e).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 77 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 77) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 77)) (b77 : f 77 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [154] := by
    by_contra hno
    have : (pos 77).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 154).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 154/2=77 by decide, show 154%2=0 by decide] at ek; simp [b77] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R4.H2 := by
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
  have result := Packed33Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L2Data.link m sz extraU0 extraU1)
  have b77 : CertH5.Sinz.extAssign p w 77 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (12, false, false) (by decide)).mp ⟨i, (coord (q i) 12 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b77


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x11f021f400f83f7b07de03de86ef02ef701de0ede836f016f619bc01bd075ee06bc1bfd05fe01fec3bf81bfa05fc19fdc3578157a02bc1cbd832f012f4117bc13f8017a1f3c0f3d81cf06cf41678067b807f074f41a780a7b049e009e878f7071e031e868f028f6023c1c3d061e021ee083c1efd077e001ec3fb81fba07ddf05ee0eee83770177619dc06fd0d7e0d6ee0adc02dd0e6e066ec09b801ba1f5dc1eb816ba035c1d5d83570157402b81cbb86970717418b815fb022e042e87e7781e706e741738073b0ece06ce826700bf700ce0f4e83a702a761c9c0c9d024ee0f1c071d058e018ec3a380a3a091c011dc3c381c3a061c1a1d828700874383bf060e020e8207000761cfc0cfd07f603f6e1bec0bed01f60ef6c0bd813da01edc35d805da0cec04ed823b003b43ed81edb81db013f436d816db01b602b6879b7819b069b414d804db0e360636811b021b700360fd683eb01eb61bac0bad0ed6e08fc00fd06d602d6c3358135a01ac1eadc1d58095a00ac032d874b034b40a5be092c1e2d07160316c1458045a1c2c042dc1058005a0fcc1f7d83df06f34179b80f3077341b980b9b00e6076681b307337066602668233003360f4c074d0da6f0ea604a68053079360e4c1a4d05260126e1c4c044d00260fc6c1f180f1a1b8dc1718071a1d8c0d8d816307a340d1b0d460146872303236048c088d0046fe1f0c0f0d0d860586c3a18121a1e0c060dc3418381a000c0ff586fd02fd43beb837d027d403e83deb077a037a82bd00bd70e7a027a823d07dd60f74077505baf01ba0eba835d015d6077c09750d3a063ae04740fb505da01dac1b68336a09b5c03683d6a06b41ab582ad00ad43968096b802d07cd41e680e6b0d9a019a874d7c0a68026a0e340a35808d070d40868106b800d07f541fa80fab01ea0eea8375702ea0cea8275007561ed40ed5036a0d6ae0ad402d50e6a0dbec16f809aa08d5e00d41f5507aa03aac36a816aa1d540d55c0aa812aa015406558215001543f2b83e501e543728172b01ca06ca806507a57074a034a80df06a560a941c95024afc1128012a1f140f1586c502c543a281a2b81450245402283c2b070a030a86857050a010a83050105600140fe503f205f2e03e41de506f202f2c33c813ca1ee5e0ee41d7d06be03b2c36c816ca1d640d65c0ac812ca01641e6583990199414cb87190319408c810cb00320fd283e901e970dd205d280e90769619a409a500d2f87a903a940d48354b06520252802903c970d92059280c90749609241e250712e0c24042504120012c1f88378a0bc40c7dc07883b8a0dc409c5807103b140d8bc3588158a02c40cc5813107d143688168b8751035140a88128b00a20f2283917032205228091015f60444004507c2c0f08370a0984018587a103a140d0bfc0508390a04840885802103c140e08360b82c100c143a080a0b048200828381703020d028281008161c040c0504be0202e08041ff907fc03fcc17f007f21df9e0df805f90cfc04fcc3df01df21af80af9c39f001f20f78077986de02de406f3875e035e40af012f300bc0f3c869e009e70e3c063c811e021e600781fb907dcf86ee02ee407703b7306dc0cdc826e006e70f5c075c81ae00ae61cb80cb9045ce00b81f39079c039cc367016721d380d39c0a70127201381e39838e018e43473c147004720c38003987f601f6407b01bb381760676413b03db3056c016c83367026c046c8036005f60b5803590eac04ace01581e59072c0d2cc14b008b20059f86e600e643b301b3304cc00cc87a603a67068c048c8046078660e180a19010ce1c180419040c000cc3fd03bd205e819e9c3dd01dd206e81ae982ba00ba419d3c09d011d21f680f6981da06da43cf806d3815a025a402d03cd30734033487ea707d403d482ea066a609a80e7d0f540e54e0ca800a90f940794c0e5016521d29f02940494804a038a60a2802290e140414e1fc80fc90de405e4c07903b920dc9c0b90339209c801c987b203b240d90359382b200b2439901993026404648032787d203d240e9016930ea406a481520252700a407248192069260a4802490e24e08481f8907c403c4c37101712038983620262403103d130744054487227f02440444802207c260f080d0902840484e01081e0907040304c141004121c09c18100812067c000987fc03fc417e007e3877c027c403e03de307780e78833c7813c003c43ee00ee30db805b8875c035c70d3e04b8839c019c61a700a710138e1c700c7102380038c3760176203b01db1c1b60336209b006b1872c032c40963e08b000b10f980798c0e6036620b300331c1a600a6201301e31838c068c43863820c03f4437a017a301e80ee88374017470ce804e8807407b460ed006d10d68f01680468803407d460f5007510da805a8e0350055104a80f28c1ca004a20a7dc38a00f221b900b9180e40364403203d23871f06a441520052302480f8883c47e07101b1101880688c0a2002221e100e11c3420142202101c11830401044102383f801f8437c017c301f00ef086780278700f0013e87380138608e000e105b0f01b00eb08358015860960016107300330e1a600a6104300030c3f401f4207a1c374003421ea00aa180a8072841940094382280248402403c430710031082887c044038420c2004218208000840f8017838770027043d80158301600e608330702600460803001d060b4003410ea002a0e094001410f200320c348014821c41e0c400841002003c0c370017021d800d81c0b000d020a800f0186c002c0406038740034040a00120300800f008380606001a0105000100c180010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a3049183cac19560d530669826ac08560ba306de8415232ab04010580836c432c9165584b5823ac1ad60ceb05fd82b1c22411055857e83ff23f2b040105848228c20d204090504838c41582196507e482ec4362a0ded06de87594212b09230dcc86b622e2b1cd905d146c5627ca04830b728388c382a0cfd07fe810ac342b0cd3073982e62382b08a305d18230c1b560f53059545f9615a6097305cc44f9608020923087283aac158209d30d3245b961e560cab06a98334c1356042b0ecc4439612460e1d045583d4c159513658c62828223acb0ded05de8581232cb0b09080c836223ccb09d50f988280a34cb093305044499615fa0e388e32c2bf42b3114658832846e42b3110658451833f42d421ba58d3082e8a274b0af306a585a841a7119a586a982f2a234b0f2b07558354c13a60d33049985892294b0b09045182914128a0e388b92c100416120b8105e883f441d120b57056b870e22c4b11690504468961c460a5d07958354c1d951825850086b8419d608eb05a08324413a20e1b058d835ac15d608c7050387382258b08eb05a04731611860e228a62c3ec4118518c5856082e62218b047305cc47d1611420e388ba2c37b4177a0fed049183a3c11560fb904c883d4c13a2040b070d8246c1ef20d6b07b583f3c19b60adb05e2872822b0b08a5067e83ff417960a2b06a982b4c1a660f0b08b482b92210b08a305b983dcc1aa60ad305e583eac28511905845183d8c138a1605849183e641e560d5305b94501615060ba28c02c594412351005878483ee4132209d1070d8246c1ad60f6b07cd8256c24f20e488d7cc228c1a6608b306a98274c17960f2b023583ff412460cfd07b182e8a32f31901070a445e61b1609d306b982e6234f30a95046a449e6171a0bc88e3cc2c241e4a0e6506c482d2419c517b987be846e41e560d53057982264127111b984518388c12460f9d06a1824e415e60ef306a983d4c3fb20dab0c3444ce61146095304698354c19a60f2b0fec82eac24d1123986a98254a387312e907f8450e622d204088c1cc2e8c1a8609128fecc2f2c1e560ffd074e8388a3bb308a30a6c83ff41d3a0d7d071186b6617460f2b0e6cc354c135514d9845182f2c08560d530669826ac19560ba306a18388a32b30fc9069c445661146095304698354c19a60bcb079582eac1ffa1f99871183f8c17451b998452833f42b311d9989148228a2b330d39057983bcc1aa60f5305e583cac16960ffd0c4cc248c21330ded07d647c6611460ded02418446417451d198748839222a330cd3021585062223308a5067e83ff41a720bcb0e0cc354c15e51419857e829d4080510198451834cc1e6608b306a98334c13a60bcb079583d2c08d616288d74c2d641f3112e9883483df429d308a30219828cc12660d5306698274c1356042b0755869a222d30b0905d4836a41b111a6987fe849a61c46092306a1861a616c60ba28834c10cc2692093308148274c1bda0eab0491466a6161208a306a482d2415ca08a505d18120c3da118a984518254c11a60ed306a98334c13a60bcb079582eac19961629849183eb424530ded0241850a61ffa0cfd05d1440a6114604330519824cc1aa60cd304e98352c1356042b075583eb41ffa0923067e8632609060ba28864c100411a60e730cd08290226930fad06a98352a2a930ffd0ca4c64c41955114987a183eb23c93042d071a824742261124986a983caa38930ca306fe8618230930a7d06f1441261ce60d988fc4c2c6c2da20aeb06c687626140e0fcc8ac4c28042c120b8d0d7083f3419d60ffb0503823ac1b360f6b05758256c16360bc9079882d0415c20cd106d0824222c130a01078486944177215f1057083784168208eb08d8833ac14b60e488af8c3c2436e2172105e68242417f60a0706b582bac1f360b1b0724834a419a11b71850083c243f620e4907cd8116c1ad60f6b070d83a6c14360cd104848368412a11fb18784832a41e520cd104848346c33630ceb06cd446c61946096b0475835ac19d60bfb05638544435c110b1876a87cc608560cd3074546cc616ca0b988998c2e64140615318739864c619a6042a8898c34d411691e318a10839222c630f0906518296c13760407056386b841c920bcd055483d341c2a09e304b1467461f9a11a1056d47b461b7a0ce28b68c3c2419460e1b058d835ac15d60f9b04638281c1c92096307a682f322aa30ed506cc8362c13a60d728b28c3dac16f51a5187848328c36220fcd05e68363435220e4907cd8396c1ad609eb055d83b1c1c2a169185498258a35230f09065183d3415520963070a8231c1ad60aba8d88c60441e11131186758101a3a231e11078445446179a0d8d0888c3d3412c51e11868d8296c080e0ad10724832a41799181185fd8281c1c0e0d6b0575827ac1f360b1b05dd8392415a208a9070a46b86080e0ac70e70c64041f9914e1821682c1c168e0eed0bb0c348c12ba0f2289b0c33ac12751d618451868843d420a0288b0c468416f51e6187a983bcc1c711a6187a58334c17551c618463851861ad60bfa8c30c2b8c12f9106186b18258a3f43042d048e822741e4513a184b8811941d5115a1849a836d233430f1906cc446861ed60ffa8f50c2e4c174516a1845182cf41efa0fac8e50c39641fb114a18784811a414d20e488f90c2bf408051721874d8366c1ad60ceb04638101c2243190105e64788617260dbd0501468861b260cfd0201470861ea60fca8a10c35ac1f35182187d682904199609d3076946f0615920fcc89e0c35ac19d6096b06cd82d0416e209088b60c2b1c32021f408960c280411d60d9b05a0835c412111f41868d8296c080e134184e883b441e120bcd07e6832a413920e488d20c3a1417ba0b988e20c280411d60d9b0484834241ae21b81865882d02270308a5067e82ce22b030e49022882d0223030f0906518296c1ab609bb0563864041c2a0ba507d28392412c60a91045883e34179119018c008328a220304010584810bc14820d8904698334c1e65180182298294c12c5) (ReplayFast.packedGroup 6 0xceb074d82fec14b60d090ab583f3234b70c9d073e4496e112209d08e2dc342433621ae08c2dc2804111a0d09048482f3408420ef1067a83f5233370dc107e0837623d370dc1070445a6e1e120ca304758595419d60d4d052d82b1c35c217b3072444c6e211604008e8dc100411c2136a8c8dc3ee41d1d111b873c83be23c370d3307998354c19a6047307a585cac1731101b85d58592a3fd70b5307a983eca37d70953046983b4c1aa60cd304e9811cc17960bab066582e642c960fad07f68280a3ed70f090aa58232413a1136b85b0829023ad70d3306c4455ae15920e488cb5c2ee41f720a8e8f35c100414820b5307a983bcc24c9146b85dc8273a30d70bb90567441ae3d5604008fd5c706408e517ab821683c341f9a0bcd08f9810f4147a0eec8f55c254c25660a408d55c3664080208990cd083eb432660a408f95c2ef41f59172b856e84d2a365709d30995c332c1f591d2b84518352c1e960d53066982f2c17561a2108be87582285719a105cc840ae17d20a408fe5c25cc331604088de5c2fb4133a0fac8ee5c2bf4129d15cb8b2587364151511cb86cc82e8c39b204728d65c3c44179112cb86668373239970ca304b5823ac1ad60ceb04e382b1c2719134b84ee83eb23a9708d305204552e1402042d047483ba41df1164b84518364c3d41124b886482fa41731144b86a9839aa30970db105204412e1a46040506fc45e2e1e120e49022d83dac143609508cc5c2b4c1c65118b822a829023d170efd079c45a2e11ba0ddd021a8287a391716c107ea833ac12f5108b87b08358423ea1339052044c2e15760dbb05dd835ac15d609eb07cd82c6c1c0e13408e05c3c2417120e51076882c6c2da20aeb08b944fce1a9a09628ef9c29d4172a13730201447ce19460f23059183b8c1e2609628e79c2ae41ca20d4f053a82e5415fa141909b9c2f2c1aa60b8b05258568222e70dbb0212838522ce70d090cd885b0224e70a010784825ac1f36107385a083c441c9117b387c68258a37670f09072883a941c920fc5070a446ce1f520ae48f59c22341ebd16b3874d835ac1a7512b382008228c15e60d4b07d685a841e7a1f45069c44cce11460d3d059e83ff232670e1905cc444ce21620a028f19c2bac140d163385c687e223467047306cc448ce140208c70563835ac19d60e1b04758274427a70c9105a04774e08020b0904518670c13520d6507b282ea41b5210230849836041c22091106888339c1c021f930d29828b41bda0dbd084a4694e114613a506a983cac12460b630a3247e4e292613a506a9836cc08e608f305e583cac15b20ffd04918419415061f748a49c28b438c918938e308258a21271169069982ccc1e6608b306a983d4c19a609d30219811cc15160bcb079583f4c1e96046b07118248c1e0615e30716876622bc7040107848228c19460fff082a834f416c60ba305f18350c34420b4307d6811d4195e0f1f068a82c541b4e089707378327c1d3e0b9f072f8340415020ad502388107c1fe2090d051882e641c3e09e906bc844041b0a122304b18231c1d8e0d6b04f5828ec17f60e5b07fc82f941f8a0bcd0d11c2d341c91122386c68109435c2136107fc4408e08020b6907b48249c22d20afd0f3082cca338704010e618240409020b2d065685932398708a30a8186a0c20861a03059e83cf41c5a0f2d07fe868741796042b06a98334c146604090504838c433591043820082c2412220d11067383804160218750b2683df42a9211b88d41c1004161208a3069e8680c12220d11070082c0430ea17b90b264540e08020d010540834b4115a108c8d01c100425d204090504849f41c6218750d0e83df426720a41065082a841e421a2506a1879f421fa0d53057984df4127110fd845183cac12460b630d3a44df611460b7304d583e6422fb0fbd05d1479f61ffa042b06698432224fb040104518767427ba1f3d0ec685614174614ad024184a3411820ac10bd682dcc1a960f990b5083b641ffa1c21067947cf608020b090c8286be43bb2115908428362432aa0f9905d8829041ab20ec10d8a841941f5a0ffd0cd28352a27bb08a30eb28437411c60b590d7482dcc1aa60a0b07958371412f20922886ec2c2411461d8d094e8354c1a660b7305798352c1cd60d8907cc83eb42d420f2507e4810a41f7a0b3905d183e7412251d9d8ef685c743b1a129d06a9866b41b7a121c894ec228c12160f2b05728248c114a18688b8ec228c11c6121d06a9838ac1e56092304bc837b413051a1d8f16847d2243b0b090451834cc135619ad06c482e8c145a0fc90dcc477b608020b090d3686be41b120db107e482ec422321d6d06a98254c335a0a41051683b043f291d6d845183cac3fb20e23049183d8c38291a6d8451876342b0a0ba30a568120c335a17ad86a98242c3fb20ae5079286592335b0b09069982bcc1a960d890b5083c9432b114ad849183cac11560cab06a983d4c19a60d33053582c2c38f20ae48f16c100411460481054086b341a7a0b3d075183ff41796042b06a98334c1a560a33065581024298a0e228d66c10041f5a12e906a582d2c08120d5307a9832841f620f21079583bcc165613810e624593615ee108c8d26c354c2189124d851d838ec1ad60f6b07cd8231c1d7614a10cbc44e361bc609628ec6c2c241356046b06a98274c121608b30f3a44a3611460f63054185dd41661108d820082c24114619f506c0824441a220ce7044483eb425d21b9906a583d2c14120d5306698374c1e560bab049182e8c15060b308cfac347c23eb040104518290412a618a906a9834f4167a0bcb07fe47dd612320b988bbac2c241ba60bd306a983d4c1a660d0b0f3ac36241e4a0ae48d3ac10cc1c560a0904988260a30eb0a2d0716824b41a5a0b2d0b92841a4315204090504840d408020b09058083ec432aa0d490d1a8248c1e5608ab06558354c1ea60cd304d5829ac161619a88d1ac120c1bda16e50ac2870541c451035820082c241482091106888222437321cd5074187c64166209ab06a98374a39ab)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe2291d0c228c1afa0fe307d68c2841c4539a18e8d82864173131a1820c829024343131b0ee94fa8608f20d890498823e24d4308a306a5826ac235d32a1820082c2417a20431047c4d2861592196704e84e2861a860ba29450c12141c4530a189248352a414309330a748274c1d3a0eab07114ec86114604330519824cc1aa60cd304e98352c08560eab0e278388a42431fbf068f888825c431b37048d87e241ed60b8d07488665a444322c1049183cac11560cab07558354c1ea60cd304e9834cc13e6040b0215824cc7b8209b909994f7065d8229c104dc8399c55023f8094e0c100416120bd107e882fc25d830f651d60875fc7e813ac1823c845a41ef228809160c1004161209b910a082f441fa2043105ab8dd047e830d1706c282c5a6e8308a30541879fc16f20f6505f8810cc12660d5304e98352c13560eab08d74850608022a41099985bfc08560d210d0a4a9060802208114408aa047f02116907998786c19a60d2107b08752a7f03040115c08348419421fcb05cc4ae060802318106a9811cc34820f61098d829043fd60a9898c0c100412a60bb3052082a641ec21cc29d40c7ffc08012a81820083e7426720c9907118290415560f610bf24a206154e0d8506534820608020a83074185afc34820d2107b08b40426720e6705204b40608020b09045183eb416960f4b066583d4c19a609d307d982eac1da60a9905d18290420ca08a50488834442b31280187b2837c416f120018c378228a3fff0f2b05558354c15a6095304b986dfa33ff08a306a5826ac2a1d16ff82008339c26660bcb02158354c19a60953073986dfe14820f610d20475fe08020b0905e8810c416f11e7f845183fcc08160d5307a98352c135608ab08d747efe08020b090d9f83e0408620b570b9f86b3c2d9e16bf8451811cc12e60d5305698352c13560aab08d745cfe292e1ace8d9fc10042bbe0d8106738228c359e09b904cc811cc12e60d530569827cc1a9609ab0555811e4376e149705d14577e2dbe09b904cc854c4266516df85848228c359e129f0696826e4133204730539839cc12e60d5307a98334c15a60d3304f9826ac1b960b0b021582aac22d2047907118419c292e0d8905d1832941fc60ae507fe8331408f9129f84518587c22d20d330799822cc2d1e0d5306698274c292e0f2b07a5811ac235d161f820082c241146166f049183cac11560eab06a983d4c13a60953069982acc13e609ab0205824cc08f2149707bc8779c17460e650562834c41b120a4106d8810241242094d0494459be11460a83074187abc08f2186f84f9837cc17e60d53066982b4c1e560bab0465846be376e0ba28f57c2c241146102f071183cac1d560d5304e9834cc1a9609ab0735824cc1f5a0ba306be8643c1cca0ac504bc8244c1b12042905f8440be279e0d4307d68473c1a9513cf8ae78228a3b9f146107cd4573e174609ab08e7c354c08e616cf84dc82662359f08a309c7826e4133204730739825cc1aa60cd305698352c1356042b05558248c1c46104f05d18713e1fc60d43084c83ff2209f08a305b18120c234e0ffc89c7c32bc1b0a042e8ac7c24341ebd198f86518231c1f8e14d68b47c3ccc19a60df3023c4723e2d360b4d0b2a4623e11460f3304598334c13a60f4b02358543e31920fac8c87c100416120e230795822ac1d560d5307a98274c12a60d3306a583b2c0816093307bc82de41d060931069883eb41b120a4106be836c414ba0b21020445dde08020b0904518284c08260d43057283eb4158a0e8306c48779c1a620a4106d881024124209288ddbc248c1c460e8306a183eb2336f0f8d06f1446de3c620aba8f5bc228c1a6608b306a98274c17960f2b023587e64080517378c6b8228a366f0a0107688274414a213d28c9bc669408051137858483cac234a0d530498875aa386f08a305d1826ac1b560d5307a98242c1c160aa505724575e14020ed1092d82944168116d785d2839441c2a11db07684535e1d2609628c6bc2f2c1e560a0305b18248a36af0de1057082d023aaf0ac70aabc5ecc35c1195786e48385222af08a30239839cc12e60d53066982b4c1356042b05558100c14060923071183f8c30d1199784ad82f22232f0f09065183724124a13f306e64725e1ca20e488a4bc2a0c26ce19e7049147c5e11460b95046a82a2c1d160d530669826ac08560ba3047e8100a242f08c7056383b1c1ad60ceb04f58386c11d60e5b0f734779e12460cf90cf3c22ac1ea6040a8f73c28041e120ed104e8829441ca210728c73c28041da209d106d08370416811367824282a0c1d8a0f788cb3c2c6c3c660fcc8f33c3434111a09cd0d534499e140209090684829c437011067845181214158a0923071182b9415060a1305d14469e1d3a0fac8f53c2e8c34c20fac8d53c264c14a609e505f281054142a0453076682b343a4d132785ca85b6a3a4f0a0107848328c3ff61ac70de38258c118e0d6b070d83a6c1da209d1069487a6a378f042d0651822f4157a0d3f0648832d4300a09d08d63c10b43c8e0f6d0476824f415ce0b9f053f8277c26f60ddd05c8839442ef60ece8f23c28041e12042d06518258c249a08c70563835ac19d60e1b078d83a6c1cf60b87047583b44172204510694839441c120eb10a8382d0411d20ee904b68110c13f115078500810b4122a0f15044a8269c1f3e0d4f050f8227c2d161cf28ffdc10b419460ced05768118c1bce0e5f06ff829b41cfe0bdf06ee849ec26f60b9107288373c2ef70afd055c877ca26f70a0107688386c1ad6096b05ad82d0414e20ea8893dc37f42d760f3f0648827441c36091b06b583dac1af60b7b0743825f41a6a0cb48b5dc496c1c36091b068d835ac1ed60ceb05ad8336c15b60d9b089d8394434760ea8889dc396431b60e090d1dc39c408dd123b87218538238770f090b18833ac1b360909079482ca4179a0e150703827ac177511db86dd82bac163516db846a854641d1512db821683f541aba0e348c6dc666c140110db85558248a3eb70f0904b5823ac1ad6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe9d06be82e8c16c6347891bcc10041f2a0b7d13ac8100c11aa0bcb07a08354c66320b8b049a4d9e674f226799c1c8746a74f308a3123c836f41bda0ba307f18d1e658b20422923cc3eb4199609d307698746a40f335d9105c8a6e41f5a0d4b06a982a2c17960e2b079583b54080621d905ca88ce2537308a3155c89d6408060ed507e5810ac173a28d8955cc228c133a0e9d06be83b541746098b05b182b4c15560422905cc26ac17560d53066982a2c17960f4b188c8100a467308a305518c6625a7325390e8d8c0e24a73095304698354c19a60bcb080d8280a5c730bab06658f0624c730a8b074589d641aa60cd306a5826ac08563c18921cc746c1da9383984a98ab6411a53039820083e4c140611330f3282f2c1aa6095306a583e541f5a0c9508c54d7661b7a0bed06f6827544932275890ecc228c1746286107f18121413060422956cc354c19a60bcb05d58b56259b30fad07a58334c17563860946cc3d4c19a6092b06558108c51422b1893acc2a2c1d160d530669826ac08562d598b258100a6ab30f9318ac84ce43a3529598a6c8c9a262b308a31dcc8916415463259132cc3eb450c2193706a54c96668b20ded04918b16670d20f2a9a2cc45643a352459845182e8c2e6e0d5306a5867fc1f5a09230ca487882773309ab05d58354c19a60bcb079583d2c31320a029cccc7d043362090898ccc228c79320fad05a583d2c1ea60cd3059582eac11863b189e4cc36f41bda1c1502114926611460a8b04c58354c15a609ab055582e8c1fc604229d8cc61a408452b1985b18260a66330401020182f2c1aa6095305258290412420db4988cc275437960ed49f0cc3cac19560d5306698352c1356042b02018f066114608fd05be82e8c3c420fac940cc6f041a11301987848232413920d0907e684c441b353be986948392257d30b951ef44cfa61e1208c91a504f7a655d21f1696f4c35ac1c3618e692f4c3c242ce6090906648639c7dd30ca3058d85b4415d609e30ec44aba62b9608d49974c25ac1f3615809e74c3e3c178a0e2e9a74c10041f260a0305e583f2c08560d5307a98334c12a60b7306a5833cc1d160cab11348248c1c46041d1f3483454162a08d49f34c3eb4173a0f4308998115c1ace1d1a9934ca18408052269820082c241db20cd907088116270d312390e8d4a1a61ed60b6a9834c2804085a0ca30b6084c2c6da20ceb0475810ec12760fbb053d825ec160e0a8702238251c168e3b491d948256441520fa31558838941282096d05b683ddc1c2a0ea511b88e0a45de120a986518258c1f4a0e1505e28f9c276530a010784810b419462fc914948258c1f4a3049070a4a4a6085a0ca307d18109417060e15079183a9470520fcd07c68cf2429c20e79078e827e270530a0715b082bac67920b1b0fb54bf2641922e09067b8ad842f560b5e99e4c28041e12042d067482ba41282096d05b683ddc659216d7070a839241d4a0f9b0a3088dc265930ca306fe83b9413c60fcd05fd835ac13b609870f45483261e120ca304b183e9472920e149da4c3c24194628091f448258c1f4a0e151a248e52654920ffb050383dac15d608bb058d834941d9209d09524c3c241f9a0bcd06e483d3443613449850083c24085a0ca31824c702c1f8a0e490b6883e6c08b60d6b07b583bec17f60ddb07e682f3419260a4d0d9b833a415d20f389f44c280419460d631704833dc56c20fcd04f1885841dc60f8d070a83e6c1d4a0d6b073c83fac1c3609d106c88370417820bf90b3982f746f620eb90717836fc1f260e1f067783afc6aa12e098784836341f9a0bfb0503835ac15d60f9b058d83b4413a20e510e8c4a0261402042d06518f4c455620e25047482ba41dd22eb104fc82b8c1dc619d105ec497c61ed60ce9057482db41bb60d870f454bbc614020f0902168328c261636d11bd8881c47ce20fa315588389411d20ae904a0825b416da0f770b6b838541d4a283111b8c328c1f9a0bcd06c683b8c1b2a0d230e45823d417853e718500810b41946096307d283854144a16d104e88575c13b20ce904b68b34460e30e430691481c6176e0b8f15b085eaa6f630f0906518bac4176e2b6107e682f347d62096307d283d341c2a0dc910d8cfd441c913eb186c683e3a5d633d3107128aac469620f769558cad842bae0fcd070d8508442c134b18500810b41bfa094104b682db414860e3d071a836541b1a184907e6846841b8d3d3182168328c1bfa096315e883e941c2a0a250b6883b4413a215d7092d829441322096d05b683ddc1b2a0e3d05aa810d250630bfb07fd835ac1ed60f9b056d8392415220dd895e8c3c241946096307d2835341c2a0bcd051282fec2da20d6b076883e6c392d36d1846383b1c1ad609eb070d82fec1cb613409668c328c1f4a0b13078983ce4179a146104ed4fd461f360d2506b583cea4ea3235104918388c1d06114891a8c3b7419ba0fac96a8c563c117d35519000879fc54c208a314888354c12a60d3305598352c13560e6b135082e8c11560cab075583d4c19a609d306598252c1b960b0b0215824cc1ffa3f11073382c24166e11691548811f41d060fed1cb082b94158a0d8904a68244c08f217769548c2c241ffe0cc505728329408f20d8904c6824c41e920f5905bc4fc4608020b0905e883f4408620fe714e083fc41eca28011950810741bd2047c9488c23cc121609cb05e583cac1ffa0923071183a0c08fa0cc512088ff841bd21d7e9208c100416120e110688837a411b13fe185848228c166e2ce105d1836ac17560fab023583d4c19a60ad304e98392c1e96044b045983eb4126a116905ce82b94386e0e29051483ed259c308a30ddb8284c1e960ae5066983ccc22d13f618200846940812113706988612a56c30bfb0503835ac15d60f9b058d87b9a4ac30bfb07e64e58616120e6506528fa8242c30f09065183e3413c616d707244e986124a19b69530c228c50c20e83049183cac68c30d5304d58e18611fa0ba29430c228c47420ba304d582eac1aa60cd3079583d2c234e) (ReplayFast.packedGroup 6 0xd09074d8266c1b360d6b07b5833ac118e095b06e3826ec1c2a0e85057b8f3b419460fff19768258c4dda044d071f49bb61ffe0bc90748838fa65db0fff06d282eba79db31cd023a826e40802376d068a82c5414de0d9f052f8deb26edb3b6d06ba82cfa76db336d15b6c35d41edd336d92b682d5c4e8a0edf1ab6c39d4127d256d86518d9b41f1a096305f188be4145a2d2c9b36c2f24774a3c6d059a8378c1e0633049e36c265c4e8a3e2505af491b61e12042d06fe83e34139231ad0d2d837626f5b0e1f073a82e34083e0bc91dd282354166a0d631d3089d641e06249898d6c3c2419460f8d04e48258c1fb20fa5072c4aab611460d4b04d5839ac30720fac9a56c3c241ffe0f31045882b24157e0af7075f836fc1a3e342d1896833bc4a5a09b91696c2e5c701a36c49296c26e4125e0e8319824c4b611ca048507e78345c179e27450960828bc19d61ae1073a838ba585b274505af4d0b608ea33e89216c100c641a171505e54c0b61e120ca306e68372415920f8d070a894341c860963068c83694223535cd8500835c41f4208b905324c73619460e9b06cd85c841ad60ceb05498231c2aad32cd850083c24085a0ca30684824241e6208b1056482d041f9a1ae106b882fec19d60d6b054d8111c168e22c507cd8276c19760b231ac683974761a0fa305324d9361e1209bb05dd833ac13d60d9b07038a062589b0f0906648372438b5384d87848f63419d63ba505648342413360b9b07b5827ac1f0e0f4718384f636088e0b4718384d636085a318d0691811b41c85318d878488b14794a0ceb068482b2477493a8d87848351c168e0f4706b5833ac13d6096b07cd827ec080e0b9b0684824241592270d959284b2a761b0a01068482424564a2ea51d06836841171250d87848266c1b360f6b067582b6c080e0fd904e483732741b0a0107d083bc2641b040304898512c17952c0d84b583e6c24ce0e489c06c250c6f8a2d2504df8b3d27feb0d6b07b582fec1bf612ca9dfac28041e120abb075d826ec1ad60f6b0675825ac1f360f8706cd82d1c1a12090906918fa9416820a710724822c41c852cf59c1a82794526a30f49c7ac34246b6a0908987ac3c24194620a51cba82a341d1a325506d78fbe41e860fbf07b882424618a09f49cbac2804085a0fff1e3a833a41dd2040f0c808331c1ed60477059d8381278eb2f3512da86404118e0ac70763835ac19d609eb074d823ac1cb60d0904848ac946b6a3ef907a1826ba6b6b3f350784496d61ffe0baf1f7c8228c19460fff07a18350c08fe0ba307b88358c12120e9b06b583dec19f608c704b18344c416b0f7504fa4fcd6764a12c0979acfbe41d3a0b9d07a189d644a6a088d06868237c1ace2438929ac3ffc11ce3154949ac10b419460fff0581827fc08de323506868ca541cfd32359f7c83d0c1cfe0f71048485acc1209383582168328c1ffe275505818298c1bce09ff17aa8fbe416120f09074e83e7408060bcb06a9834cc15e60f430237839fc1ee20909074d835ac1f360d3b048282c94134a0ea507248373c12920b3907c8836225eab088d13a282f7a4eab3455192a83ffc6caa08e707ff8fbe41d3a0b9d07a189d6462ab047f058682b7c46f20ed49b2ac22341a1a2745194a8237a64ab0fff04bf83434652a0fbe9a2ac3c2419460fff14ca83234151a0bf704bf83734080e0ceb06cd824241b5e0f710e2083efc1a5e04851d624a6561402042d164a833a41dd20477114a83dc413ee329587428eb12452b09090b5983412592b0f0904518328c1ffe0dfd147282ebc402a0909074d8366c1ad60ceb07cd82d6c1fb60d3b04c38231c13763ef9054e83d0c1a86047f05d18358c12c60da504828385414f20fc507248233427421bb304fe8663a402b0f0907ff839c41ee2047f07a18eb14090a0b2f0e20833ac14b609bb05638392411460ca307ff83eb44d8a0d4b02428354c165e0bcb07e28100c1c2a0fe306d28f49251cb3ef9054e89d1411460f4306a182e8c1ac6316512b28d5947c4a0b751fd24d59672ca090892b2c342472cb0d9b06758f89262cb0a01065182abc11be0f71048483a6c1ad60d3b023d833ec118e096306a68369417ea0b050530835527f4b33e90b688de9619d608eb0c734ee96194609bb020382b1c1c2a169106e64d696080208e104ea82704173131a586848ac9412113ea586588390a5d4b0a010784839241de20f31064d8a1a416813ca5821683a6c17360d6b04f58241c1e8e34c49052c3b4c707209d3074e84caa4e4b0975071f4ec961ce23fc49592c28041e120b7118124f49620c20ba29692c26ac17560d53066982f2c1e9611a702014f89616ea16c09712c28041e1208c7056383b1c1ad60ceb04f583a6c11d60e5b068482424604b0b4104b88ff161e620e4897e2c11541da937c5878282e141f0a26c5074e8100c1796042b06a98334c13560cab04518350c1246140505e74db167c320e229362cbd1411453ac587a182d0c45f132c585b882d02458b042d058382d1c698b0eed0591834741a4528c586ba8265a618b0cfb06b583a6a7e8b1f890c734bd1645f20aa3132c49d161e120ca316c283514168a0f450753837bc1c2a0f93075d83dac15b60e851322828b468892645845188be41546265916228d56460712c4586f68cc12688b0e8514ac8de14137a0fbd04778263c13220fd89bc2c280c08560cd306558388c173a355908994b61608020b091e7c82444162209a7067382b9c1bce0e0107c988c14145a3705050183f2c08560f5306698322c1d160cab07428388c173a1a789b82c228c1d0a295905b18cc167c3209229182ca81414060bcb02158354c19a60a4b065583a14114622f9071183f8c08260bb49502c26f47df20bed06de837b4177a0a670453835d4132209d1070d8246c1ad60f6b06bd82dec7c321f17069a8248c1ace0cb504c282e341c4e0d0d0fc44fbe61f5a0d4b06a982f2c08060e850b9b8a18245f33b99122c4f3e61d7e0f93169c881e47ef20bab06698234c3a353f799b3c8228c4cf2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b8b87848328c120e0b0706b5833ac17f60a5b056386b84179a218b85c68363422220e489b45c3b844d170be105a04ea2e14820c9907d64ca2e08020d6107b08290259170b370506822fa49173cf31c85811d42c620ceb04758366c1a120909168583c244bd20e150e1d846da5a170f0905948b7cc1c91390b85cb8842c70160b3e9085c2bdc1372220a9705c228c12460e2313a882a0c16861ba49105c33bc5fe63833068f8b0b470170d750b188e6642ce61f891bd24bfce4be616310e47833ac1b360d0904848ac945be72de907cd4d7ce13da0eec92f9c35d41fbd39f3878482dd47c4a16731ccc833ac11d60d9b0c73897a41c361c3b0f184f3ce16ea16310675823ac15360d9b07dd829ec12f60d0904848fd145ae60a01021682d0408c233d296b9c28041c820421096d83f5416aa097107b88ac943b9e185a9339cb0341e113a73878482e241f2630729139c100473421d1b07d68366417320c9918d04c1ce1e1222330462833241f8a0a250764834241d360d9b06b5833ac118e0d1b020389acc7d660b7516264face1ffe0e3f04ba827424d672ab308cb8e10a556738431626811d4706609b9020082c244e662e33074082604131209e716c283e9a4e670401068a82eb414de0d9f052f83c7c083e0d8f021784c9c57d2048507de8d3a25c672b6d06ba836fc11ee0b971e7c82d7a4467281d1aa18e74c708630331c19c22fc081a0f5e9819c974c6c9a0e1507848d74c1a1208c916e983f7a67a70a3507ea82c741b292dd3873a856226ba731cd12e9c39d41fbd39d387ff8d90c7bc6305305b88ed4c1c2a0b25055f8834c1e620d0904cd83dac12b60ca316a98da0c112609629069c328c5b863ae304b183e345dc53b5384dd8970c19d60f3106cd834225aa73a5307d28b70c1e620d09074d8366c1ad60ceb020d8346c47c53a53865183ffc12c63ae307988342413360f6b04ad8da0c157d30538651824241d36099b06cd835ac1ed60ceb04b582fac19760f7b067d8291c12b60f8706e3826ec080e0e1505928e10c639a04751c498924c12c63ae307c68cc4a49272cc306514e24e1946094304498258c1ac60f8d06e68393411ea23131989c3cc435952313850082d0411460cef075f836fc402608b111098290c1bc609bd04dc8c04c1406346105e54884e085a046d06e183a94119e0ab9057e8c04e485a08a29009c10b4179233e302368370c140a0b5107304cf8e53c6042c91f1c3c4464f93de384638b8941ad60b71074d8242253c70eed04e183d746d3a0a649771c280416e20af51e3e4eb8e14020ca311d1824241d36099b06cd835ac1ed60ceb04b58336c13b60fdb065d8261c118e0e3b06e38346c1682096307ff82afc14020f8d17318950c174208d09731c28041e12042d06fe8232415220a5912a18255417420a61077683bf411720a65114a829e41f060de3064e83fe257470b7d07ca83ad247470a0107848328c1ffe0b7107b882d045c4a096b04758258c1ad60ceb06b183a6c17f60b8704e38342411620ac905d78373435c20e4d023a82dd45645372384518240c1a060a229591c3afc19de0dbf068f82bdc1372382305218e984137a0a03129c82f2c08560d53066989f0c1ce60e8507af82e5c1cce39a104974e08e13da08a313e18354c1796040305be8b3624f8708a306a5826ac1f5a0ba306be8aab25b870ca304498c70a4b870a01055d84f04137531c386518d30c12120e9b06cd835ac19d60f7b067d826ec1c2a2cc38549882d269870a01078482dc41682096b05b5835ac1ed60e1b074d82aec14360d09070a823241f4a327c9aa1ca10c708525438500825ac1ef60cfb05a083dd416e20df49b21c241c160e0f0706b5833ac13d60e9b052d83bac6349244387ff89c9270870fff055f4a10e14020ca31dbe89a0c1c820f31068483a6c13360d9b06b583dac19d6041b04638256c1a3609bb070a8f9f412c6368387c686b2a4d070ca31c1e8f00c1f4626dd06618efd4709a0e15045883e9415260d09074d8266c1b360b9b06b583dac19d609eb066d83f6c118e0f5b056d838ec1d0e0f8702038ee941e8e0e59120e82e3448da1c4918164f00e61fa0f8d169e8328c757a3a8d113e82b8c1aea28fd050083c2449fa0b4116be8232415220d09074d8266c1b360d6b07b5833ac19b60fdb04fd8231c1eb60e3b07c3826ec080e0a5906668c0b249fb096b1ffa82daa51fb0f7107574c3f619460963178e82b1c48fa277d867584b0276fb364d1bae838541e6231cd06844b5f614020d7105b88368448fa3dbd07c68bc727cfb0f09065183e8c1f4a3ba504e48c9f612a208d0913ec5d8408593c7d85a08373428c2096a923ec328c11620d09074d8266c1ad60f6b07ed8231c1c760e7904b182e0c1bf13dbd84688386c16360d6b0575827ec140e12ca90dec2dd47d7b0d7505af4baf608020a19020c86082757b0a010651824241d360d9b06b5833ac12d60f7b067d827ec118e040705a08258c1f1a0dcd066683dd41586095506fa4b4f6085a0eed128e8241c1a0e0b07078383e341ad60f6b0675827ac1d360bfb06fd8296c1dd60d09138682422707b042d023689b744a3a0d8307c68ef74751a0d229deecaa743f420de30e658271c1b8e0bc706b583dac19d60f9b05238266c71ea269d068449b761e120ca307d18c63411260f13070a826ec17760ceb04f58366c1c0e0d090564837326ebb0a010784810b4194630191b2687d6c1c2a0b4118e683424121208b10564836841ae20b710d7083f3419d60bfb07fd8236c160e044704a3835ac1ed60cdb04ed832ec15b6339d023688b1411260bc299cec10b419460eed0a7082c6424760ae3021c83e8c14b235cd05ae8cb326d3b0a51073049a7612122b2505e14aa7614020d4707a3835ac13d6096b052382e6c1682090905b8835c417852f1d82168328c12c6251d046382b1c08da0d6b067582e1c2475251d85008328c12c608c7066382b1c1ad60f6b067583a6c1c8e08eb096088b14121232c505e1490761bf2104b073c4a076695a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4b073986aaa5fcf0aaf1aa382d7a4fcf34cb16554ef9e1ebe0b7516f38946c5d360fde96f3c2c24114625670222829141c8a0945077783e4c63b60a391eb38fd9c3b960ffd04de83dbc7db6174510738ca2c1ac23cda9073cc61c420d3f6785e5810ac1aa60cd304a98352c1ce6328b0d554f59e146e3beb1ed383dba4acf0f931b3384ccc770e0ab71df58f69c127d366799d38a99c43b608ce9533c8684166d3267821682f3413ea0ef505fd83fec15e20cf106ae837541ad60f6b093983bb41af60b7b0f244ce9e77d60fdf1ed3cba6c74b60ceb044d8366c12f6243a98d3c2e341e6a0c910fc48856c1fa926a784518240c1a0609a304af8377c16ea26271de382584137225c707dc8393c1d0a0faf07c98108c1e5608ab06a983d4c12a6040b1945826dc5b8e0d9b0e20834241e5e0a31141d4989e1e0a09b907c98108c1e560aab07558354c15a609d304a9834cc12e60933101d826dc4f8f0b8507d74ef1e137225c707dc851ac7e8e0e4e96e3c33ac74b60b3e92e3c3e4c08460e85079582aac1d560d5305698274c12a60d3304b9824cc40763e1b04db4d31e1146278704818279c15ae31469063c35d474b53f47820083e4c1d0a0423079582aac1aa60ad304a9825cc2855354786ba8562474b60c9113be4c51e1d0a09b907c98248c1e560aab06a982b4c12a6097304c58746c08020a7518234e11e1aea2e9b19ed4c11e6b4a2d3b05204fe1e1aea099118034de1e78960b3e93c3c3afc7e0d3b8785e5810ac1aa60cd304a98d1ea5b0f398708648259420d5398785f486cc46a753187844c83c641f5a3cfb0d268352a4d0f09730b5f82b4c150610da9143c228c08e60e7306a98334c1a96042b08278e2841f593f0787428b41a5e0f0f0905fd8281c1ad60aeb07cd82c6c59760e489683c399c13720cef16034e41e142a2e070c804c41e170a08ae9083c36643f5614a49703c3c24118e0ec70919835ac13d60e1b072d89cea580f33fb15fd4d01e194633db04b183534199d300784e8858cc69753ffb85fd8281c1ad60aeb058d8a3ea57f70a7517f54cfee172e3e7b0e8d4f7ee4bf60ed3099c86caa4bf7095307698354c13a60bcb07958332c1c4609230827837b422b132fb85dc86aac129d3cfb820082fa41fd21820927dc10046776277a947dc3b4413a20c9107488280465d20f0893bdc290412a60b53099c8e1aa46f70fb1064c8366408e6097306a982b4c1a660e330a1c4f9ee12a608d307698354c19a609d305e582eac19960a7517cd4d1ee1a660a330739880ea50f70ce50b25826ac17560d530669810cc08e608d3148d4ceee667609231f5d8388a5b770e3d05ea4d6ee1402042d06fe8331c4be229ea90ddc774c169d3ebb820083d0c168619ff0c478354c22d20433023984d9259770e9106684d2ee1e120fcd0c1282fec140e0d6b057583e6c1636273b87688274408a21d18999dc1004234a0ac11d404b4ee14ea2fc49a9dc100415b20cc1066c4a4ee1e560eab089b8354c13a60da904a9824cc7ec12a3b9f12833ac1b3635db1a1d4b0ee5d36043e9a1dcbf6c5a35243b850a8379451b5283b8662837a415f1203b88b48a46a7fb72e9b128d4bf6e082a19010b39824245bd208c699edc976c56c21b37172d8fba26bb70b8507574976e366e2e2119f487e2263b7094f10edc2ee460d13edb87848646c1d1e099111f586944171233e908024f36e1ec20ed30f358274c1132132a946dc280412120d090ac483a4419220b410758811844ce60fd506b583cd44ac1355b8500824242b120b7109e94c56e1266291a90adc3b4417420b40972dc2e341f99365b86a5826ac78313a5b85638c16a54b72d9b174d86404118e0ac706b5833ac1cf60b07114d4c16e32022b1a902dc228c6f36117c97cdcf0647071379b82018280c1afa1f2a95cdc3c2414b604071fc583f325b370e751dc58ac6c5d360ceb04bd88a6a43370fcd08b082ad25d3708eb0b2a833ac14b60ac7192586b8245370a010216838d4146a0e9504ca8b12c1dd9309b869987adc1aa61736978dc812c1cea08eb06758ac6e14b6040705638b5ac35c12d1b85ba8b52c73e5251b9b458280272373d4b0b184a46e65160d99170d82e627c3704111df54b86e0802040905048328415820a40990dc28041e1209d10768811441b420e4904648382260370edb1aa58289446952feb87c988bac41d527eb9d398922a77d73a731e794afae19d608eb115548fae14020a250712874442da20ceb13754a7ae14020ac7090b833ac17c20ee1096249bae11d60ad104e8826844d1522eb9c758280c3cca042b050e8685271d70bed07f6845e413a920eb936289dac133a0d9d0aa849dae08062759021583b5419a6045d08244b5ae64960bcc9ab5c228c1b3a0d7d074e8366408e6097306a982b4c13560aab05d182d8c1445226b85018100c47960fbd070987a9a70d70d5307a9811cc1f660a9906cc4beae161208a315558262413ce25ab05018100c47960fbd166c496ae1796042b06a98334c14960d4b073983eb41b320d9d13a54aaae7c560dbf1e5548aae36ae0a009e55c92ac59570bcb14e584d224957040305be810041f5a0d4b05a583d2c19960d5307a98334c13a60473072583e2c1da60d9905cc824d417d222cb05204f8ae08020b09074482b5c1e023fcb06a582d2c3a560d5307a9811cc17960fb306cc88f2c15313fcb87d688f2c17960d5305c58292c126a2ba291e5c228c1406040307de836741afa11ca94e5c10041796042b06a98334c12a60e7306cc82e641932102a9165c100411420ea104da4d32e177a0fe909984e32e1796042b06a98334c1a960e7311394dd2e16ea0a1e93a5c100416120911058882ed246970a9107ec4f52e3aae0ca296a5ccfa42ce5354b87848296c17b60e4905d28394419713e4b9ef1864025c97043b049d839e413f13a4b87c7836e41e9d324b87848862c19453c4b9d398e02a58970e5505a04d12e16821825064882e343f1209d09025cde2c14013f8b85e682e343445378b84f083f841681) (ReplayFast.packedGroup 6 0x3f0707fa83bdc137e344f15bf8bafae8030fa7049b8277c1d2e0f77050f82f7c16de046707348affc142a237f07fa889bc45560f511bbf4affe1e1230ff020a86404118e0cc7056383b1c1ad60f6b0675827ac1c360e9b050d823ac1cb622ab149b827341da21217190d8254417121e66987fcb85c46fe0ff51f5e89dfa6eff1c8f1c1949dfe4fd62beb1d6b4adfe320232bf158f48dfe7ebe344e9ebfce9fc141a28d715ab8f7ec12460e23148d82d0c1e86047306a9867fa74ff11690506834cc1aa60f2b04918388c16860f430c474a1fe1f260bdd065f8347c15ee0b1f07428eefe15de2bbf877b8cefe6b7e0f970733825a4757d35bf87cb896fe12d23fda9cdfc86fc111a0d0d046f486fe126e090d079b4bafe1bba344f070688afa757f28af1a274aafe1bba30de995fcafac158d22bf9a638f37c12c20e85139f839dc13de0a371155823ac19d620c707b749cfe085a0ca3121f823b4117a0cbd075e83d5c1d6e22ab07c98103411d60a7f06758a8fc08ea2b9b069f4a8fe6b5e34df052783ee46036326f0767490fe6fbe0e1707f3810344556045714628723a6fbf0f93077b82cdc455608eb06758e77c1f0a20c7053a88fba73bf0a7512eb8c9bc69be196b1e8f8eb5c1aea23ef07a78f3a423020f8e9e6fc3bdc49bd2cdf86ba833da69bf2e37106f4937e1d0a09bf07c98bd7a61bf0e0d13c34837e3a3620ee9fafc7acc166d2f5f85cb82c2411463faf19cf81114148a0eef05f78322415120d6f051b8ac7c620e205f06a88c17c1aa6095306a58917c15a60973197d8f12c1edd245f87ff826cc1e1611b2982fc3ffc773d205f87ff8746c19c2095306a98ee7e1d66090b08d94ce7e5d3e0ddf04db8ac7c433e1d1b04a98354c1e56372290cfc9f1c655e3786974fc228c1ebe331f069e83cf41c5a0f2d099982adc435e0bcb07e5810ac1aa60f5306698254c19e61d1b17d78ac7e589e3832998fc9dbc743e0b369e8fc29d44c7225d70e8d8e32c14060403136b8abbc6ad60d531b7783352743f201f06ba8ba6c74b60ceb06cd8e07c68de38329c0fc37941fca355b1c194807e14ea2bef12eb8746c41de326f1d254afbe4fd60f8511f7c98e44bae1d1b07178e32c4dae2aef02018354c19aa0b7d1b77c11cc08aa2ebd05cc4abbe08020a03020189b5c17da0b7d06a9886bc11162daf05cc483be114627e71a65889ac5f55276f850a86404118e0ac706b5833ac1d3608eb0206829d44bae1d1b19378e9bc1aea0d371627810fa74df121717ed810da64df24170a0c489be5c2e27eb06f28bf9a68df0ca31b688ffec69760bcd06c684fca7f5f0e0d07af4bebe575e186b05678e11c127d2baf96c38113c1f723f87049f4b6be13820a949ad7c254c70721beb06a983674346521af8239839cc1aa60cd306a5810ac26660fac9957c51ac1f7214190727810ac19a60e7309254a2be1372372f1ab6824fc720e302e9b97cf4bc16ea332f181782cfa665f0a151bbb864027a5f0b971c1781054142a1901046382b1c1ad60ceb074d823ac645e0475170383f7a645f0b7514f58b81c666e0f4f1a2b834da705f0b7507ef8c0be1402042d1d2d8a96c5d363b8b0675837ac1136097b047d82bec672e0f7506f283f9417723da716458bd3c1dda12db04ae83574132a0df505a0823c41b422f0707e683634171a0f350b68833425e9f0a0102168328c1a3a091d058e83c741faa0a5505a08324443360a2106c682e342da20ab106688b92c2f160b4d193382f341d8618929627c10547c95344f94ab8264c13ca0415050a864041ca6045304638331c158e0ec706b583dac19d609eb070d83a6c1cf60487059d823ac160e0e5b13bb811d4651e34c7101b4ca3e691e0e17123b8b81c132d348f84dc83c24721e0e7704878223c698e0f771add83edc696e09d1076883a14716e167304848232477d1390f9007825846c1e3a0f1a638946c1bbd360f9a638946c1dbd3a0f9a638946c45560d6f049b83a1443763dfb15ab8e85c7bee0aae9007cdddc5c0e2fdb07b7834dc130a23f71dc384cca47ef0985187b4f7de7dee116906998786c1aa604730795890dc1b313ef782168a35c0812291b07118248c1362047304a18354c160a09ab074c8d7cc450d30f797038485c1ede21a107a74ddde5c0e0b3e93bbc228c68ee090306818268c15ae088f04af8108c1e560d5306998d31c1d0a0ddf128d8ccdc16ea121704db8273c22d20ab9146b4d1de172e2876923bcd31c4a360a96943bc228c756e0d3d059e8368c121e0f9f05fe82f2c08560d5306698254c1a660a3307398d31c1dbe251b199b82adc130a09b9101d4eade13720cef165b8d31c6e962036965bc3bdc516d34b7820883a14716f21a107eb4a2de6e6e251b13c388aac726e09369b9bc8cdc13e234c7149b8ccde16ea343a919bce4dc698e093705ba8b81c1a6d393784c288f5a526f0f77049b8e3d4155d3e37978d824fa5c6f0953046983b4c4a720d5306698274c17960bab06658816a486f09230711810741f3a0fac901bc2804085a0dfd078a822541cda0d6d16dd8287a47af3dfb08ab8ad5c6136203a92ebc254c11a60ed31c1c8354c19a609d305e58b8e24daf365b02014eb5e137604070d7082f341e120ca31c8d858c415261956946bc3cac15560eab06a982b4c13a6095304b98c56a56af04330499882841aa609d307558248c764219fe94abcd31c1dee0b97135382c7c6c2e0f0507f283d7c16ea0f93075f833bc48ad34579fb387c8248af2d971fcb8946c08222e9b069b4fe5e7c4a0ceb0475825ec672e2a3b069b4ce5e1402300718d38d2ea5b2f0a0104dc8f45c7c4a36d10675823ac42423dfb10d08ca2c742e20971a4b893ec762e0e211a254d25e422e3ffb1a5d83634680e0bcc904bc10044d0e0419050c8ea2c1b313b17927d88dec1f5a0a19108b4f45e12c2251b0e478ba6c422e293b17058b0ea422f0eaf06c2838ba5c2f0b8505574d85e1d0a09b91df34e85e1a960f4b06a98334c086604730799880ea482f0bcb02158354c19a6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9b927d05218613726fa0b830c26e4df4242a1049e83b9c11ae6aa0b7d0c243ccd014fa187ff83d9c1cae097f047f9ee8687420a5706fb8327c153e0d7f07bf99482874304013ad081104141e0b0f21505d6861b7e04012cd08360419ce42a0acd0dca84155a0b5706f783e7cd5420ab70734924041dbe088d32a08812c11d60ceb0563864047c6d6aa1a4809a70295430fdd2e505ca8608027ca107c090a8617ba5ca0be50c2f74d9415ca184b39d282d9430e8507c998882e9430f9307ff97c841ba20f17052b8255c1eae4901054b95f04f2420a8507f357c8614020f0907ff9f4841a820a4902138245c1aae0cd7248083a5caf820417054298882fa430ca326908398c8a414d21a290837dc153e6521a480920828a430e853c90c3ffc9c425221050b825dc1fee0e0f248082ddcaf8269c105eb5388608020fff07408269c11ce0ae724809a7049a0257c1071354886172e622187e18347c9202782107ff8325c133e045f050f9a70495817821b8108395c16fe4821b4e09e702e0430fff23e08355c19ae0e9705ba95f04082e5741266055f06111a041132a051f061ffe73c104ef82b7cd3827400b9e0d0f047afe09bf26e050f06708609bf34e08e6fcab814dc19c218fd7cab8350c132a0810441b6d79c1847f9ab0419bd69c184c2832fc1ffe4ec107568339c1bde0dff2c40833fa9d830af71c2182f741cce60c107fa82efca1816ac185b39f30295830ba7064b8357cd302088d071b5f3061ffe0e5721a0825fa99830a01078483ffc1a82044905248355c1bae0d9719df83a5aa183698137c05830650f6384305df99d041eaa574134c091e02ae833d7f16a859d067e0e0a1f04ef8337c1eee0fa723c083fd4698e0f5ea1a0c22dc111a6f80aea0c3ffc15fe09ff04bf9150415bd654185df91506bf020fff3720826b41b5a09e705f38275c1fde0eff04b49e402dc830fff232083b9c19fe287f049f519061f26040107ff9b10413020d8105088239c1d0a0bdd1ddf8299ad8830f0907ff9c1041f120917044b8355c1d0a0bdd1ddf8365ae0830af71c218259cdf02287f070f57e0616ea2442b7c0d1e0419be6781143f828facf030e75051f51e06d7020b6f3280823bad7030f9310de93604fb02096905ee9b402fb036d8104b496402db0325bf07ef5360612d279812c809e20408220d36bcc0c3f0c17ba7600b4c0c3ffc12de0a9f04cf8dd2c12d2091f1063833ac12f60a8707e1880dacd030fff07938103c1a1e0c8f2a4082f741d0a0f93248083ddc111a090d07eb8f5fc13ed5481966f924048a020f76bc40c39d44b7d58818451834f4167a0f9f071683cb4127e0f93248082f741ffa0edf10d782f2c08560e7515df8354c19a60ff504468254c1a660a33101d82adada033faf1a275340608020d81248083e9aca030e75143f5140650fe0cf6bc80c3e4cb2030e8505ee8eafa92030f5507e18377415ee0dbf075f8aafc197e38433b00dd00412d20aef04dc82cdc12ce0f9705df8399c163e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7020a770c3a5c1fba3f06ab70c3ffce1c26ae10701929841dfd6ae187ff98b8419fe0e9f323058b86f2c244e13a7093384156e7860a670c26e4d54174e184dc9ee84d3820db6a270c223492020edf05ef82f74ce8170e1849e82e7c17fe6460a070dd984137e4f6105fb961829ec367613bb0c35dc111e4860b3b0dad84112e08d704eb99182d6c30fff32b0833fc1dfe0e9f04cf9c184196e786107ff9750408220adeb2b0c259cb2c27961872f92982b2c3042d2530833b41c060dff04dc972841fba0bdf2be09c9841b6d766187ff82844084e0d27047382b9c1bce4a6184dc9ee82e4c30fff38308369c112e0d77064f83a7c173e0e5f04dc96682c8c30bdd04dc97282f0c309b925505618616fe) (ReplayFast.packedGroup 2 0x7ff900441ad20b27048b829dc1fee0e0f07879298280230b0907ff96f841ba20e8905138385c12ae0f57076b92982b7c30cef207083fd4c7c20d273bb058f8612ce0a01078483ffcadc20d4105248109c112e0d57046b8275c9dc20f55078682234082e0f9304c2826e417ba)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 65, 76, 79, 84, 90, 99, 113, 121, 145, 168, 193, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 54 ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h54, h65, h76, h79, h84, h90, h99, h113, h121, h145, h168, h193, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R3.H2 := by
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
  have result := Packed33Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L3Data.link m sz extraU0 extraU1)
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b32 b38 b39 b42 b45 b49 b56 b60 b72 b84 b96 b103 b106


namespace Packed33Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 49 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 49) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 49)) (b49 : f 49 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [98] := by
    by_contra hno
    have : (pos 49).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 98).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 98/2=49 by decide, show 98%2=0 by decide] at ek; simp [b49] at ek

end Packed33Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L4Proof : Packed33Bank.R2.H2 := by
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
  have result := Packed33Bank.L4Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L4Data.link m sz extraU0 extraU1)
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b49


namespace Packed33Bank.L5Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 96) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 96)) (b96 : f 96 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [192] := by
    by_contra hno
    have : (pos 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 192).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 192/2=96 by decide, show 192%2=0 by decide] at ek; simp [b96] at ek

end Packed33Bank.L5Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L5Proof : Packed33Bank.R1.H2 := by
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
  have result := Packed33Bank.L5Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L5Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L5Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed33Bank.L6Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 32) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 32)) (b32 : f 32 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [64] := by
    by_contra hno
    have : (pos 32).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 64).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 64/2=32 by decide, show 64%2=0 by decide] at ek; simp [b32] at ek

end Packed33Bank.L6Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L6Proof : Packed33Bank.R0.H2 := by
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
  have result := Packed33Bank.L6Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L6Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L6Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main (Packed33Bank.R3.main (Packed33Bank.R4.main (Packed33Bank.R5.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof) Packed33Bank.L4Proof) Packed33Bank.L5Proof) Packed33Bank.L6Proof)
