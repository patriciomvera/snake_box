import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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


namespace Packed32Bank.R0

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,true,true),(11,true,true),(11,false,false),(21,true,false),(25,false,false),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,true,false),(11,true,true),(11,false,false),(21,true,false),(25,false,false),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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

end Packed32Bank.R0


namespace Packed32Bank.R1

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(35,true,true),(31,true,true),(11,true,true),(11,false,false),(21,true,false),(25,false,false),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(35,true,false),(31,true,true),(11,true,true),(11,false,false),(21,true,false),(25,false,false),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R1

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 20342374506501) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 21442020368391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 40134926082057) (.fork (leaf 92918464454791) (leaf 110512261111943))) (.fork (leaf 92918464454789) (.fork (leaf 110512261111941) (leaf 118482109704489460334379140)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (.fork (leaf 42332338626565) (leaf 42333143965709))) (.fork (leaf 42333143932933) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 113809185431687) (leaf 113810124972175)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 1187857) (leaf 44531361898505))))) (.fork (.fork (.fork (leaf 44531361882121) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114909770817673) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980840616371454885892))))) (.fork (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 47832447049751))) (.fork (leaf 100615985488007) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 103914386186389))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 122606352326811) (.fork (leaf 122606218076311) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 125905424130181) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 1384489))) (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (leaf 101716168319113) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 35737416622097) (.fork (leaf 35737416572945) (leaf 106114751766697)))))) (.fork (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 131177380490087439629828242))) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 65424633258007))) (.fork (leaf 65425170161703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 136902151184553)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 134804600693310393056346270))) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575921))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 12953559225))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125908377182341) (leaf 136617030286623793684693124)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665))))) (.fork (.fork (.fork (leaf 57729259987013) (.fork (leaf 57729796874249) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 51132458639373)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 139035177109791426989342916) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232104501263))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751)))) (.fork (.fork (leaf 114912858267791) (.fork (leaf 131405666967695) (leaf 139639713815582235803828366))) (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 53331750412361)))))) (.fork (.fork (.fork (.fork (leaf 53331750395977) (leaf 53331750395921)) (.fork (leaf 53331750363153) (.fork (leaf 132505178595533) (leaf 132505178595529)))) (.fork (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995625029))))) (.fork (.fork (.fork (leaf 51132995510293) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510599237829) (leaf 134704470204565))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641470535) (leaf 52232641470487)) (.fork (leaf 47834326425623) (.fork (leaf 65427317907527) (leaf 52232641372183)))) (.fork (.fork (leaf 65427317907479) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348809))) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 53332287332425)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 136903762026697) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)))) (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 140202699514015) (.fork (leaf 1843297) (leaf 53332690051153)))) (.fork (.fork (leaf 70925010329693) (.fork (leaf 70925010329681) (leaf 70925010313297))) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 15772475619) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 134706081079523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 110621361578709332567834702))))) (.fork (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))))) (.fork (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528305913909) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440148023)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 140204310323383))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833435))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599019) (leaf 17114816747))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084829))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243728959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578824383) (leaf 2105473)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358904001) (.fork (leaf 141304224686273) (leaf 141303956250817))))) (.fork (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4260201))) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4424081))) (.fork (leaf 4538769) (.fork (leaf 4440469) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4440477))) (.fork (leaf 4407711) (.fork (leaf 4424101) (leaf 4440485))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4522423) (leaf 4407743))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (.fork (leaf 4440517) (leaf 4407751))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759))) (.fork (leaf 4407763) (.fork (leaf 4440533) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4506087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 1204235) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 11274616843) (leaf 11543085067))) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 13690830859) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 16643981323) (leaf 286739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 12080021523) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))))) (.fork (.fork (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 11275034664)))))) (.fork (.fork (.fork (.fork (leaf 14698217512) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 11677425710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 12080078900) (.fork (leaf 12080341044) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 12214689846) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 16107044923) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14227824724)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 16107044955))))) (.fork (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 16107044971) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))))) (.fork (.fork (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 9060786307)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835))) (.fork (leaf 81923079708803) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 21441080778755) (leaf 91819355463811))) (.fork (leaf 22541666164743) (.fork (leaf 22541666164741) (leaf 110510650499207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261177481)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 112709673787525))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 112710479093893) (.fork (leaf 119690002524450360552145028) (leaf 43433863553039))) (.fork (leaf 87420906365063) (.fork (leaf 120294539230241169366663302) (leaf 44531361898509)))) (.fork (.fork (leaf 44533509398543) (.fork (leaf 44533509398541) (leaf 44533509398537))) (.fork (leaf 85222151577731) (.fork (leaf 116008879808643) (leaf 117108525670533)))))) (.fork (.fork (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011296305306026116) (leaf 30238650343447))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 48929945346069)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 2080595987) (leaf 10537361555))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283))))) (.fork (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 33537051025429)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (leaf 34636696870935) (.fork (leaf 88521357615255) (leaf 88521357615247)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076303)) (.fork (leaf 125736550106432867944038544) (.fork (leaf 55528894275589) (leaf 125905692565637)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 127005875364007) (leaf 127005338427527))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 22542605918217) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 128104984289417) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 132504104607919) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)))))) (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 33538661834789)) (.fork (leaf 29140480991253) (.fork (leaf 64324987297813) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 1499191) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 65424633258023) (.fork (leaf 34638307581975) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 101717107859607) (leaf 135801968320663)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901670706190794902) (leaf 136902151184567))) (.fork (leaf 132990990575935767857922200) (.fork (leaf 138001394393243) (leaf 138001528610971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 68723839311925) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 96114251522628260181950494))) (.fork (leaf 140200686117023) (.fork (leaf 17248559295) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 55531042021381) (leaf 97926681115943860034904130))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 127007083520135))) (.fork (leaf 119310502125765) (.fork (leaf 110514274869385) (leaf 119310502125705)))) (.fork (.fork (leaf 119310502109321) (.fork (leaf 138430640403998419151503498) (leaf 59928820162629))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 121509793849485) (.fork (leaf 130305886822541) (leaf 139034586759936223286427788))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 61028197523471) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (leaf 122609439694991) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 53331750412305) (.fork (leaf 114912858317001) (leaf 132505178579089)))) (.fork (.fork (leaf 64327672045651) (.fork (leaf 64327135043605) (leaf 134705007239381))) (.fork (leaf 121510599237781) (.fork (leaf 134704738771093) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 65427317907539))) (.fork (leaf 65426780905495) (.fork (leaf 66526963769429) (leaf 142662397308512430458568856)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 53332690018385) (leaf 70925010280529)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 6913024067) (leaf 6644326435))) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 128108608643239) (leaf 108807751488355205487820872))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404873) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 132506789388489))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 136904835670185)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 68726792429645) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 131407143362735))))) (.fork (.fork (.fork (leaf 140203773255855) (.fork (leaf 141303419363565) (leaf 141303419363561))) (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))))) (.fork (.fork (.fork (.fork (leaf 112434528969722038816768052) (.fork (leaf 139104664461525) (leaf 151125025727869210456785076))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 136905775554777))))) (.fork (.fork (.fork (leaf 136905775554745) (.fork (leaf 141303956299993) (leaf 136905641107641))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152333840858011647692439736) (leaf 8389615707)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 17114833147) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315755))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084797) (leaf 68727732019261))) (.fork (leaf 139105067245789) (.fork (leaf 69827243729007) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))) (.fork (leaf 141304224751809) (.fork (leaf 4309251) (leaf 4260135)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4260143))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4276535)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4276549)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4276551))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4276565))))) (.fork (.fork (.fork (leaf 4276567) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4260207) (.fork (leaf 4325755) (leaf 4227453)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4440453) (leaf 4473225))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4522395)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4456863) (leaf 4424097))) (.fork (leaf 4489633) (.fork (leaf 4522401) (leaf 4473253))))) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4555177))) (.fork (leaf 4506027) (.fork (leaf 4506029) (leaf 4456879)))) (.fork (.fork (leaf 4473273) (.fork (leaf 4456905) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489677) (leaf 4456911)))))) (.fork (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4473301))) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4424169))) (.fork (leaf 4424181) (.fork (leaf 4522491) (leaf 4522493))))) (.fork (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1138707))) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11678081070)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 1532043))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13691347020)) (.fork (leaf 14228217940) (.fork (leaf 1794187) (leaf 16107266160)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16644137080))) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 1532051) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 1794195) (leaf 16107331696))) (.fork (leaf 1990803) (.fork (leaf 11544059948) (leaf 12215148598)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 109962437656616) (leaf 116559507521576)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 116559775957036) (leaf 136350985551916))) (.fork (leaf 98967723868206) (.fork (leaf 12550783022) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 131953073193006))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 116560312827956))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 16308928564)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 14698332214))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 136351656640566) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13691740236) (.fork (leaf 14228611156) (leaf 1925307)))) (.fork (.fork (leaf 16107659376) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 16644595832))) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 13691150412))) (.fork (leaf 14698578004) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 1925339))) (.fork (leaf 1990875) (.fork (leaf 16108052592) (leaf 64))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x32d012d4316a08b400b587cd03cd40e68366b82cd00cd43a681a6b029a0c9a824d004d7878d038d40c68346b051a011a870d030d7021a041a800d07f560fd407d50dea05eaf80f5077541baa05d419d58275007543da81dab81b506b5415a805ab0e6a066a8135063578235003543ea81eab03aa0daa82d500d570eaa06aa815506556095401550f2a072afc0ca834aa0a55012a0e2ac18a808aa08540055c3f281f2a07941b9582e500e543b281b2bc0b28332a0994019587a503a540d28352b82a500a543928192b024a044a802507c57c1e280e2a1b15058a018ac3a281a2a05141915c1228022a1e140e158185068541428042bc3828182a04140815800507f941fc80fcb86f902f9407c83bcb06f202f2867902797f00f20f7283b940dc835cb0572017287390339702720c728239003961f640f6503b20db2f05b201b28759035960564196504b200b2e1e640e6503320d32c14c804ca1c640c65f02320432801943f481f4b03d20dd282e900e970ed206d281690669609a401a50f520752f03520d5282a900a961ca40ca502520c52e08a400a50f920792c0e48364a0b240325f8749034940a4a192409258049078941c480c4b8689028940448384b0612021282090009787f103f140f88378b05e201e287710371702e20ce28271007161ec40ec503620d62f82b100b14398a0cc404c586310231401883e8b83d101d143688168b01a20ea283510151786510251402883c8b0722032286910291701220e22831101116084400450fc207c2ff03c20dc282e1407083b0b06c202c286610261700c20f4283a101a161a840a8501420e42f064202428221002161f040f0503820d82e0b0403050e820682c0a08320a09040105f0f020702818143408140b01020e028301010170402000287fe03fe607f81bf905fc01fcf0efc06fc817e067e609f801f90f7c077ce06f81af9057c017cc39f019f204f818f9f823e003e43ef20f78077986de02de406f03af3835e015e432f012f300bc0f3c839e019e7869e029e404f038f3063c023c821e001e70fdc07dc81ee06ee60bb803b90edc06dcf816e066e4137201b81eb983ae01ae43570157380ae072e4197009730c5c045c802e07ce783ce01ce436701673019c0e9c834e014e70c9c049c804e078e60e3806390d1c051cfe02381c39061c810e020e600381fd907ec03ece1bd80bd901ec0eecc1bb00bb219d809d9e01d81ed9076c036cc35b015b202d81cd9c19b009b218d808d9803607d641eb00eb3e1b580b5901ac8756035660558195904ac00ace1e580e59032c0d2cc14b004b21c580c59e04580859002c0fccc1f300f321b980b99c07303b320d98059986660266403303d33f074c034c86a64153005330e4c064c812602267004c0f8c83c601c661b180b19018c0e8cf068c028c86460246601181e19070c030ce1a180a19010c0e0cc1830083208180019f0ff407f481fa437d017d301f40ef4837a017a70cf404f4807a07ba60ee806e90d740574f01740e74833a013a618e808e900740fb4e0f6807690db405b4c06d03ad20d680569ff0cb404b4805a43cd01cd303340d34829a009a70e340634811a021a600681fa907d403d4f0dd405d480ea076a60da805a90cd404d4e01a81ea907540354c3550155202a81ca9f06540254862a4115001530f94079481ca06ca705940194874a034a60528192904940094f0f140714818a068a60a2802290e140614e0428082900140fe4c1f900f921bc80bc9f80f2077241b9205c819c98272007243d901d9381b206b24159005930e6406648132063278232003243e901e9303a40da482d200d270ea406a4815206526094801490f240724f819206924149202481c498312011241090009387e203e240f10371305c401c4876203627816206624131003130f44074481a206a27054401448722032260488088900440f84fe0f0807090d8482c200c261d080d0902840c84e090801090f040704c0c1034120a080209e1c080c0902040404c00103fe20ff007f1c37e017e203f01df1837c017c433e013e3e01f01ef1077881bc06bc60af002f10e780678e04f018f104780078c3ee01ee207701b71e0b7003710eb806b8c0ae032e209700171c3ce01ce206701a71829c009c438e018e3f02380438801c43f601f6303d80dd882ec00ec70ed806d8816c066c609b001b10f580758f03580d5882ac00ac61cb00cb102580c58e08b000b10f980798c0e6036620b300331f0e980698814c43260126300980f18838c018c70d180518808c070c60c30043104180018f0fe807e881f406f460bd003d10ee806e8e05d019d104e800e8c3da01da206d01ad1fe0ad002d10e6883340134618d008d100680fa8e0f5007510da805a8c06a03aa20d500551e1950095100a80f28c1ca00ca21a500a51c04a038a20c5004518214001443f201f23e07901b9105c880e4076460d9005910cc804c8e01901e9107480348c3520152202901c91e0c90049104480048c3e201e2207101b11c162006221d100d1181440644412200223f0f080708818443420142301080e088304010470408000887f803f8607e01be105f001f0f0ef006f081780678609e001e10f700770e06e01ae105700170c39c019c204e018e1f0470007087d841ec00ec30db005b080d80758706b002b086580258601601e6107300330f0d3005308098071860c60046104300030e1fa00fa103d00dd0c174007421da00da1fc0b40334209a100d00f50c1d400d421aa00aa1c054039420ca004a186280228401403e43c1e400e421b200b2180c8074841a400a4386480248402403c4307100310868802887c044038420c2102100410c00403f820fc007c1c3780178203c01dc183700170433801383c03803d820ec006c186b002b04058039838330013043180118300600fa083d001d07e1b400b4101a08750035060540194104a000a0e1e400e4103200d20c148004821c400c41e0440084100200fc0c1f000f021b800b81c07003b020d80058186600260403003d03e0e8006810d4082a000a061c800c8102400440e00801f0107800380c3600160203001d01e0d0005010c800480c02003c020e000601c3400140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdc105a58222c17153ca98451825f41c7134a986858322c16160a8b077582aec5e913f29871c8374c11260e989394c3974124e0d2707dd831ec15ce0ce704e98380c1aa5392997d88259a52530c01073c8298418f13e29867c839ba5c530b0b07754d8a61082262985858342a74530dd304e983c4c14a60fb29e14c3d2c58530a8b07d54d0a617ce1fe707dd839ec15ce0b271c244ff261cba0dd304e98e70411260be7079e83eec1e060a071ed04d72614ba099b046d82234107a08d510204fb2660420e5a9764c2f4c1a9608cb058583a2c11760beb1cd8826cc3f8a0b649264c36ac1f560b0b0545822ec1bd62f499cd882d926e930e7b059349d2612220a409da4c329416460bc5055c48d2610223d4985448fa4419613549842e834745291394987c18962252930c5d16f0821724293080104c483b4419a2084106858322c16160a8b06a5828ac15620c5107644e1261cba09d31bc48374a4093088b0595838a25f1332c105b14de2611262789872983cf27713090907d44ae2614ce096707dd839ec17ce09e71ce0496261306083c9cc4c20041cb60b5b058583a2c1a1608cb0458832c410a208e1042048a2613120bd305a283d1416c92489854582f2a71130f0d15d84a226138e0bc707dd825ec17ce0de71ce049c261002082b051582c2c15160d4b0645832c44a1308e106f08210252130d4b07a582c2c1516082b05e58c2424c13098905e9828747ec224090585820ac117623109204c262417a609cb062d838ec15120e8906e687f24674208d295f8c262417a60f6d047689bc41d9229710415833cc161609cb071d83a241b1a08d29378c262417a60ea9058e82a241366302104e54d3c610020989072d8356c16b60b0b054583a2c1a16082b05e58232c15120e89075483b241ce217c918984e5c616fa0f3c94b8c262454e20bd290b8c31ec150d3e719ed0886c41c713671872883cc24ce30c5105584e9c66f6209669538c3db411da23609138c271c1b8e0fbb073d82f9c12ce27b09438c20c41481307185858272a40e30a891fd8c302410812fb1873d8371a6f630e7b048349ec61ec6298105b14aec61b2a0ab499d8c30041cba0ed504ea83cf44b630c9905204e6c617a61ff30405826ca43630c01072e822641e320f3d07ac8290255630d4b046582c2c1d1608bb05ad89c4418b938b1860083c441a220a409058c26b44dc13f31840082ac419620b4105908210256630d4b04e58c84246630a5d0fff8386c17b60935051a83af414853131842082c841e613e3187458246c12693631840082974108a0f791e688cb4416160d0b11e882f2c2f960a8b074583d2c10d60cb105588376417b20f2107a08d54247a3080104c4829741d120a891ac883aa41e960ec90545839c41f560dd904f483284108132d186a58272c6b213cd184008297410560a2b058582a2c1a9609cb06d58322c19620ab1074482a241bb20bd904d0827046aa309e904204954610020a5d0ff282e5c1e6e08df05ef82da44ca32d111a284e9461836091b058583a2c105617cb18484d14640a2085d06ad82a2c1c360a349028cba4414693f9185dd83eec11f537919cc8831741ab60b5b054583a2c7b230bcb04658d646108a0f7919084e646108a0f7918488ab847d2325c105e54ba4618360e1b048d82c2c15160e8b041583d2c1ab617cb062e8c24410ca2ae09848c26241d120a890fe483aa41d91271184c482f4c1a3a091d1188c3b241dda09b29688c2f4c3fe6080b05328259413662111845d83aec16160d8b06a58272c1256321187448bf8415113c1185dd829ec1af60fbb073d82dec14ce1fe704538da025fc30989065882ac4155217c907644cf861a860e43079e4f7861ef20bce96f0c24744ec135e1860d8386c73c30b0b0545820ac43c30f4b06ad8bb8618ba36e19570821724dc30d7b12808f38255c3098906588c38415613ce185dd829ec1f760e7b057387f9c738130e186d4830a41d913f61870e828744ec13761857c82f3a4ec3098905e982bb419da23618764826cc12560d8b075d4958612a20dc89cb0c30041cba3da104b083d646b8208b49b30c2844146a0c1b070d8246c16160a8b0745822ec1ab60b3b062e8217440c30bd306228808418860cd31dd0c31cc57430cf304d94ce8618e609ec91d0c2844179d3da1865282be4147135a1865a82ad416c60f630481839f41e793ea1860e8d2847502085c9350c299c12ce0fbb073d8249c17ce09e71a604d286183a0cf49250c262417a60c1b070d82c2c1516082b045d8356c4a420c5d042e88c8611da0f6d1690c3b24163a09b29290c262412d20d6907644c486123a09b29090c30041e1a0a6305338259c1f760e7b05dd8371c14820f95055a4d08616da0c5d043a8f60412b530218585822ea40430c450621830d415a6091b074582cea578308a505f24cf0611160b9a91e0c2a2c1ab53dc187dd82f9a5b830f1307b94d70610aa0f3c92e0c2a2c1e9539c1872e85f4c1ba609d307898224c60820fb29360c5f4c1e260d7307a64cb061cba0dd304e98224c648134c190a085f4a498317d3049382c9c1f760e7b053382b9c3fce0e6306e98274c1e262e4091a0c5f4c14ce096707dd839ec124e0be704f388902428309d31b208b9061be60fb29b20c39741ba609d305898c9061c060f3c9120c374c6882097307d94d1061cba0dd304e9829f460830c53079e4810617a60f9b045d82f344f030a1d04d94ee0619060f3c95c0c222c17360f8c91c0c2c2c1cb53d8184458326a5b030b0b06a54d60615620c9b044582d2a53030e5d0be98388c1a462b009740c38741d91368187b18ca0416c53a81872d82c2c1535328186d1839742fa60f3d051183e8c1f65388187d18348c1f653081851183eca41030e5d0be983d8c16c6092305918ac061e7a330184d183eca46030c01072e83c64113238009280c2dec114d3901842083b24191621018545828aa7c030ca50be98282c1c160fb29d00c30041cba0e39051c83c6411320e5904ac8e0061e7a0a41045382dec1af5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe891c8282a2257ab080105608265247ab080d05aa824d25bab0c6b06c58346a4bab3091042e4e75619a60ad3074988756102609b29f6acf8046d012ed5872e85f4c178617c304b14ab5618020b1113a448b5617760a7b06bd83eec1cf60b7b053387f9c114e20809faac317410ba37558576833b472a93b558400829741cb60d5b058582a2c1a160e1b16324e55613120bd30415822ec5a413e5584008262414ba0bd30fff88c54482a0f8106eb832041dba3f651cf28396c12b60d5b05ad82c2c11160a8b07458392c1056099b07cd87f6c117609bb05e58232c4c2a0a45074482a245fc21ff105d282de41d920aed0628835c41e62088d06e883554146a093505e68264c1ea609b30751839cc176a3ea0918ac200414ba0a8107408260473ca2be51fd2820f46f4a0e83058a834d24c2b0989060e838741d920c5105588b0561e620b7906e84905610020a5d197282e0473ca3fa515f2820f41d063be5846a824d257cb0bd3046d82b6c16160a8b072d82aec4dc939e585e98306c1c3621e5858582a2c11760d5b1372c317410ba2ae5867689e0265cb23251bb28200414ba1fe5040a828d41c360a8b06ad8fd9618ba3f61042e4dd9614ba2a65043289294107a0e831cb2824d41a6a089514b24e596784a0bd294b2c200414ba0ad50ffe8210419a60d0b0585838ea54cb0801052e886946bc22c659fd2820f41d063865849a834d415aa089504204fe961e2a0b83069a4de9614ba083d0741823541b260935060d8386c16160a8b1ae48356c19da0c5c90d2c342c19160b0b05458352c1cb60a2b17704ca9610020a5d0ff2820546cc20bce9252c3c54744938a584008297416da0b151a1083174182a09b5072d82c2c16353325852287fba464b098905e98236c15b60b0b05458396c14560abb1f12c317410ba0aed06768b482744b0bd3060582e0c1a6a3c25860d8386c12360b0b054583a2c11760d5b059d8317410ba0cd306768ae82578b3bb904204cf161086248491e2c302c12ca0a5f05ff833fc497139c5840089e14156208511f62c21041a160c8b058582a2c145632d09962c29ec458b3b991f004f31612563f449662c396c1ab60b0b05458342c105620c585e58fd1610020989074482a241ae20f711f024cd1614260b1891a2c29f41e793d458592825e25a8b3e9107444d5164bb20bca92a2c26241cb60b5b07ad82c2c1d160d8b04158232c2fd60ab1062883b24139e084511444d11618020ca50be98218417423ab9053c83c946cf20d3893c2c232c68720e8b11b44ce1610020989046d82b6c1db60b0b05458362c1a960a2b04c5832c41d9208d104204ea161b96088b06b54ca161d9209b304e28b216144a0b649a42c31f417b12485870c82f62710b0ca504a2882c47161208584008262417a609b31a54822ec1d76084105858362c1a96092b1e3c832c2720b080104c482dc412e23e05842085fc41d913605852e8d1e417b13a05849b8387c45120eeb06f582fac16160a8b07458342c179608cb1ffcc3a247e620a889bfcc3cc42f9209f09dfcc200414ba09e91f7c48fe614ba0dd9076c826f4163125f984f883a2273f30f7904174a7e61ef20cf698fcc32c415a229b89f7cc200414ba0ee9076c833da75f30fb3157cc3cf46e921fe6917cc318c75713cf986528218c1e4a0e6305f28359c12f60cc6907cc243416e93f7985e283eca5ef30f0b06458222c15160e9b078d83ad419e93d7987dd8249c44e135798592837224af309c707dd8249c17ce3e0111384f9e618c60e62973cc398c6cf30b2307d9499e612b20f3c9d3cc2e1c188e3279877c8341244f30f1905204f1e611a20ec8963cc2c2c1055347991dc881e248f326291fdc4e1e615623c2905ec4c1e658520dd8903cc3e0c10793fb99284820025f730801047083b6477730f2106584aee6161608db041e48ee65b720a5c9edcc37b41b912db985ec837f41db125b9855d8e6c273730bc5045c4a6e6100209890558832c410a20c5104e88e40275730c0105d08218412f122b9969c82902797309d510904b2e67b823e009a5cc2aa4111124b9853288444736128b98400826241cb60b5b058583a2c1a16082b0465821041d920f9105584b4e61aa20d749a9cc287410b92539842e8e4e6139a0a34949cc21741112213992448356a7c7308cb074582d6c4c730e1d042e4e8e67b820ae6951cc2ac41962085110a44f0e6161608bb1cd84d0e61196290907458a0e616b6085c981cc3ea4144a09b29fecc3de4159d2fd98400829741a960b4b05858222c11b60c9b041e8305418e925d991e08317273b32d8107354a7661cba17d3044983c4c56012ed986c4832941a520f2905f24ab6613120e5d05e98ae6476320d4505a283d14118a0cc5064f83e7c1466385905738379c1f76097b04938341c1c723da1060c826641ab20d03072c8207c1e7a0f6f04c2822f417720aef073582c2c12d6083b070982fe270b317d306e98274c65820f1306f982c9c1f663b99873d87f9a57330e5d0be98aa64463209d31960837cc1c060927069383eec18f60a0706738f6841ab20d52954cce2641bce097b06838f6841cb2249985bc822ba71330dd319608224c124e0fbb04038281c1d320e389d8cc5f4c7c322919118cc2b9c1bce0fbb04bd82eec124e25a8948cc274c65820df31cd44f8666432092707dd8201c140e0ae71f944c8661cba32c1057383b9c13ce0de707dd831ec1cf6097b04fd8351c17ce0efb05138231c12ce0d07071c8f6841ab20d03072c83cf41126097d07be83d8c2fea0fa311d4835bc10de0c37044b829bc1dee0daf06c485f4c135e0fb304398bea41e9a0ded06e4832a47ad20cae91b4c2d6c18b93d6985578200413120a8511348210413c2326905588352c5d920b0b0562820ac1d913269842883eba44d3098905e98322c15160a2b055d83b2413660ac50fe28d2a25f530d890652837c413920b2904948af0247530d890be9829b41cda0d4c92d4c341c7ce139a9849383eec140e3da106ac89ca25d530851044a82f841562) (ReplayFast.packedGroup 6 0x801052e8be8c11ba30630432886941962286384508210260c708011d3a8a3d415112fa384008ba8c74ea0a89055082104171e094f1fb28396c1ab60b0b0545820ac17b635911de14ba8e10021fff043282914108a21a5065882ac4148608a106288276c10823b43058582e3c129e3f549b91c200414ba0ebd0fea8a9f44e860b15044a8d70c1cb6095b06ad82c2c11160a8b0685820ac15960bcb05ed8d6447786084118118219419620ab106288ed0a6047080104c483a24151227d505908dfe277870a5d0fff82e3c129e0edd1f2a8290a6b87080104c48317410ba0fb5057682ac41e62086505bc836a474ea0ec90415830ac1616088b04e58252c15120b21042083744171e094f1aa449d0e6dfa22429da1c200413120a5d0fff8396c1ab60b0b0545820ac17960bdb07648d64411a20aa9042082a241dba0a4505214890e10020989052e8fc0c10ca0a4504228869419620ab119418c60c12b60d5b044582a2c18962331072883b742f92084105908222263070989062e8217418522ae10728820ac1616084a9941c372c1796088b05458312c10360d5b07288265411da0c5c9f81c200474ea2a030585820ac4806084105c78253c4c060dcb05e58222c1516081b06ad826545c070c5d1d5e821724c070e891e6682a22540709cb0ff58396c1d12099504c6831724807080104c48eff41d120a890bf882c841d9217c907984eff613120dcb05e58222c15160c4b040d8356c132a0c5d047683b241ca208d107984dbf610020989050082b0411820ab107988219416f20e8904e582f2c16160a8b07258356c10ba0da907ba8374256fb0d89065283974177609fb04c38249c1b9221b1079e82c9417460978973ec297417a60ce305718234a54fb0989052e8352c16960f4b046589e141616088b054583a2c148a084504158206c17960b5b11988317410ba0cdd056e83b741dfa3abd1baa8af5411120ea9076483bb46b913abd847683db472a932bd840082624126a0d3504aa83454493a3c3d126e832541d2a2a3d06a582d2c1e9608cb13c282c2c11160a8b074582e141a160acb05e582d6c10820c5d0550822243f9209f0951ecc67410ca3a7513ba4f0f610020b15044a88f74633a08651d3a8efd410820bcb045082a2c1e620d5b19eec3ed418b923dd84008352c16960f4b046589e141616088b054583a2c170a0d0b056582f2c16b60841062e82a8415da09f104444937610023e9d172e8352c1e9608cb13c282c2c15160e8b04328342c17960b5b042e8c57410823eed05508222262bb080105608f976139a0888972ec2004633a086505bc8e9d4636a3bf505858372c17960e4b044582a2c1896081b06ad8317410ba30f516ce8280411820f31070e837425b3b0801042082654114208ed1b384c676100221a5164e4fa761002082b051582c2c15160d4b18da8322c10ca2c9d86588e0341561249d84008297417a61fff0574827a41bd20be9058b85f5c181e090f074782e3c1f1e0a4f04a78353c1a020c81046e83b745f9a23ad043283a94148a0b8519368efb41056092b05858362c3fd60e5b075d826545fdb0c5d1bf6c3db46a7209b29df6c8bb47dda095b05ad8222c1d160c4b040d8232c57aa0ab106b8839427ddb0c5d042e8263455c2099505a58222c103522ed84448d3b4139a085c9a76c262417a61fff072d8256c16b60b0b044583a2c1c960e6b0fed8206c17360c3b04658265419620aa90764823b41aaa0acd06e882134177209130fe982a8a64db0989058a8fd941cb6095b05ad82c2c11160e8b041582b2c11960cb10558831441d9209f11a5c48eb6194a2785074482a241dee2acd067c8cab47eca3ecd072d827dc16160b7904158bf82655b0c010652833e4559a3e551fb28233c1cb6090b072182c2c10560b6b195a8bf8419ee09a505bc8251413ee0ba304ac880b4190609a706d382e9c1f760c7b073d8281c14ce087b078385f9c1b0e3a01041c8398c1e3234450520480b615260e531e864bf36131209cb06e582f2c1616088b0545820ac10360d5b062e821747eca099510e6c23b45d013ecd874482a24709a274d06da8ab36636a0b0b04158f336499a088b04ad8acd2499b098906258206c132a0d7107648394415520f3093a6c3294161e3e55058a8fd94119e088f072d8242c1616082b195a833dc1e863e79072e8299c1cce0fbb063d8249c154e0f3d044c89136112608fc9c26c32941cba0bd30be98308c12460f23059183cf4161e092705938f9541f760e7b046782b9c3fce090b07d9823cc7eca0e5b04ad82c2c1116082b05b5822ec137632b517f0826cc19ee09a505d2833b41e860945073985f8c1da60a9305298f4361c0a1ff69686c38347c1a250d86858322c16160a8b05158acc27c1b0801140682f2c2f960a8b074583d2c12360cb10558824d41a6a380d84508ddd2501b0e8905448fcc41e960a8b070d8afd24feb0f15069a4efd647ea2bf5849a8b3d41a6923f5860d8386c16160a8b04158356c566929f5849382c9c1f760e7b053387f9c7c020d629d7ac25e418620a40997ac21041ce23cf58ff883b2259eb0801074482a24158228f585508210261eb0801047a83d541e6237758460821024eeb080104c483a541e2a084105508228415120f3106e582f2c11160a8b06258356c1ca2267586148317274eb0d0b064582c2c15160a2b139a4b1d61c362e9105458356c10b92875840082624179617cb054583a2c1ab6091b042e88f54126a0d35056a8210411820f3114dac36a41ba131b584e587fac18360e5b0744834d418ba098d15ea4cad66c6235911e5ac84e410b92cb5872e8358c12c63e0105a18abe2616b0c6306b1482d61b120ca504fd8d5e46669273584e58396c566b25d5062e4ccd618020bbb05838261c14820d3914944e4d61b120ca50474833a41b913e35859c82ae25c6b0e7107644d8d610020c0d1c324e8d610120840951ac2e1c188e0ef905824f0d61f760cfa961ac396c76aa243585858236a706b0e3b079d82c2c1b160d0b041587f2c4fab))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26fb84d68e70275f70863063c4abee107a09b3056d82a2c15752cfb852e8396c6a560d5a9c7dc21e418b128fb84008297417a6339b1bdd85f7419c60ee3056b825dc16ba0add173e8b2ac1c76093b069d82f641bb20b0b044582a2c1a16082b062582aac17360f4b06f58356c76d62f6b047682db410820e51079082cc26f77080104c48297417a6393b05c083ec418e20a7104808c8ec1c76093b059d82c2c11160e8b046d822ec1b760aab06b582e6c10d6091b05ec8376454760c4d0426831f41eda083d058c826cc180608030bfe85fe4126a0aa5064e827ca7277080104c48f0ec15220e9107008c8ec1a760a8b10e54a8ee18263344991dc2b4c1826341a9e1dc297469362fdb0585836ac1c760dd906698200c42d52fdb85e98342c105608db045d8d56c6bb60ad31dcd887526bb70801052e824ec1a760b3b044582a2c1d160c4b05cd83d2c1ab6086b07ce82f641bb23b5b042083e641e4227ab041e8304c18fa0a4d121982cc276b7080105e9833041d820a4d040989e026ab7080104c48297417a608ed07b683b2413660a251dcd824ec1a760b3b044582a2c1d160ceb06f5821ac16ca0bd906ec827141c320a191395820f277370cd30749885aa67370bd304a78efe41b560bab07d5821ac1616088b054583a2c11760ceb06f58356c16760cd305698204c142622ea9a4dc200413120a5d05e987f94142a0bdf058083d7468360e3b049d834ec16760b0b044582a2c1d16082b045d82aac17360deb043582f6416320a13062682e343f9209f907b68beaa68370bd3066982b4c10260a131cf582c6417b20dab05d583eac1616088b0545822ec19d60deb06ad88baa73d70bd3065582aac1d560b0b044582a2c117609eb04ad82bac45d709b30579833cc16ca0f9d04768271251d70c7d048c838d47ed70ea104204bdae10020cc107608313276d7080104c483e74109a0b8d056082c6415e209f9076482ea416c9216b84c48297417a60ad315d58304c10260a130476820f411b60adb058582a2c11d60eeb051582aec65092fab87648b214136527ab85b6898ac57570a5d05e98334c15a60c130409820f411b60adb058582a2c1cb60abb15d083e724d57090d049f4eaae1d4230789555c3834431532ab85b68303418b93cab87068869259570a5d06d5821ac16160e8b046d82cec5cfa083c9795c20ac2f963f449395c3e6410813b2b852e83a7c1f3e22890775837ac6a570b0b05458236c1f560d3b041e8b0ac1bb12e2b860982b4c4c570e3b079d82c2c1b160d0b041588d2a5857080306694d0ae13120a5d05e982eb41f5a09bf063f83e74107a27cb921a8396a77970a5d1b6582c2c13960e3b173e820f415b60edb05458362c7d9521cb87a582cc27d970a2b04c58fd126d970a5d0685820ac11b63f45041e87f2c5cfa0d8b079d4932e12be08df05ef8c62c187d20cb870689e2a7e9735e110054bd2e1312082b073583b24104a0ed1043c48d2e3f963f449ea5c2a2c19152d4b90248372a6a970da307298320a72970d25176c4a52e18023889063082cd27c9738b11f384b92e16a208a89b25c5f4c16a20bed142583eca64972101056d4892e60e20b6a9e25c39742fa60fa306d18ebe270970e6105fa4a12e79f2238b063d83c1c150e3e349bc5c273c4f17080f07bc828447409338b8ff08210247170ca50be983d1c1cce0be505f98398a531709ed062e4c62e1c1a32a490c5cd784126a319d069a4da2e2fa60bbb053d83eec1cf60a670ff38cc041cc5348b86a58232c16160e8b041582d6c5562085c9785c2d846a15370b85038381c1f760c7b058382a1c167208b89685c30446a170e0d1285cb1d44015390b879183c341ec5310b84c482ac41e620b7914da4d82e10020e89054482d04582a3f309105c297417a60ac304e1829d24817080107448c9cc16820f309005c200413120a5d195e8dc8c146a09fd1b598280470e63af307a58232c15160e8b05e582d6c10ba09cd070e8b8d411113af384008262441e60865065882ac416820f91076482aa41b5229389079c9cd416160e4b19b983cc464e621731aa24cdce1002098905a083e441d120ec905e582a2c1ab6263890b9cc9cc17960a8b06ad8984c10ba0b7912394c9ce13120e890544839c415520ec89239c9a4c1311387384008262410560c2b05858222c1a9609cb072d8252c10ba21b3043282de41d120a8905a083aa475260f3090d9c200415620b411f2e4dace6fc628d30400829743ffe2833062e8396c12b60d5b05ad82c2c11160a8b07458342c1c960c4b05e582f6c11963591109982194148a0cb105218228411ba08409099c200413123063074482a2419022fe105bc890cc1e620aa906aa83742486709890be4839425067080104c4829744f26265313c28e9d44e6a09b91e0982c2c171e094f0640823741c9608bb196983cc418520e5106258222c1b96095b12ea4cb4e1312205305c487f241ba20e8913888f2d251a70801052e87ffc10560a2b1dc982c2c15160b7906a58272c1cb609db0645832c410ba08a1154982104148a0845046e8290a4ca70989052e89e4c4f0a3a751e098237413ee0b79065882ac41852205384c48ed0c1d920da9042e49e4e108a32929dc9c20041312082b061582c2c11160d4b04e58396c1296085d154982194196208a11349c36a4752708f506e84aa4e139a0a889949c200413120a5d0fff82194148a0b8510d28984c15160ecb05e582f6c14860d5d05ae8237410820aa104508222419621fc906a58232c13e20b0b07458eaf45071261387a58356c6dc12a1386c4837243fa22b7c9e09c20041312306304208372c1142088b07988312c18520e509bf1c29743ffe2ae306a583d2c11962785058582a2c1d160a45042282f6c16b60a43062e821741aba0b5d1baa4ab8e13122a6304e582f2c59c70b0b0545820ac1ab60c5d042e82bb45d013f6386008208411223f9105204ed8e194a256307dd8321c14ce0eb904f28398a4ac70d890652827ec17ce0dc91f00837141cc60eb910b88399a54c7) (ReplayFast.packedGroup 6 0x336f1a5749dbe60de266f045d8cdbe112a0b0b060d834d25adf0a5d072d8356c16160a8b06858386c7cdf36351737c34d46cdf0f15041e499be1002306f045d82aec16160a8b06d587fac18360c8b19d78210260df098905e98e6c47c492faf856d88c944f5f0a8b12dc4eebe1312232105e94cebe10020989052e82f4c1a6a0935056a83a841bb209d90532831f410ba0c5d041e82b6c464a0a8b04ca82aec464134af84008297410560a2b058582a2c1b560c1b064582b6c10823817069a824d415aa0ea1115b4d4be73620c5d1cd889c4410b9312f841e83a5410813e2f96e78342c19160b0b05458396c145632d11e17c262417a60bad07d682e72705f080105e9832cc19fe0c0b06228310c555635e112e783d2c126a3aab04204b73e611e3ccf13a74973e100226cf05588e1e41e963ecf876082a2c1c360d349367c20041e8208c105ec8b7541a693ccf9a678dd3c156134cf85a58222c19363f4f13554c33e1db20905062c4fd3e10a2089511054dd3e10a226aa93a7c853c76ee3817046d82b6c16160a8b072d828ac1576294f9cd88984c18b9214f84008262417a6304f05d683eb4173a0d5b05ad82a2c1d160e1b0465834d411820ab09827c200414ba3e8f05328aaac6bc20d4b07a58c89c126a0b0b054583a541d8208db07d5820f4180609d89f47c2004551e3227046083b0470f12a8f840082ac455560f4106d283e9449920bd89c47c352c7872348a9847c2004561e08409f87cf3dc7a6e0b0b046d822ec4b6d2b0f852e82f4c4aee3b771e7b82b0c13863bf706a582d2c1e9608cb05858222c15160e8b04158326c17960b5b048682624127e37f707648ffdc6f22085c9ffbc29942fe20a889bfbc314415da0e749dfbc200413120cb1055882284164208d10486824fc18a20ec9041582c2c13960c1b072d8ebde146a0fb5062e8299415113cf784c48e05c11b60adb19c282c2c15160d4b072d82aec156239b1133a4edde13120bd305d683eb4137e0b9d13e58e05a4aef080104c482f4c7a6e0b0b046d822ec121a307712db82eb41f5a0a3f05ce8356c73120a8b04508386c1269307785e9832cc6f6e0cd5049a4dede10020e1b068d8d78415160d8b053283d2c18d627a692dbc200414ba39b115558d7841e963227049a82a2c1d420ad507d588ade107a0c7d04ec4b2de13120bd305a282314126e080f070f83a7c1f3e0c4907248885c1b6a3067149b48cde17fa08529e9bc20041a960c1b129bc32c411420934949bcd8dc57ad313786cc83344196239d906dc4d8de702e08db05858212c1a96096b0400838347bae0ab105a083d041bf20aee901bc2dc415dd3fd786058f05c16ca2e29046d4ef5e7af209c695ebc2cb446ad33d786bd89404798d3dd7872882ac25baf0c0b05b283bac1bd60b0b05458236c1f560d3b160b8d8124daf0801052e82f641bb23757060d8386c16160a8b046d83d2c107a0f99042083d04156137578400824d41a6a0ea1054a8210246af0e0d1b2b4f55e15120e89065083304108139578435831ac1d160d8b0be58346c57e9365784008c65c5b2e0b0b06858de5c1f560c6b05458362c1e960d1b0658834d4126a0e9514314de5e10020a5d05ec8376418fa091919138af125b2f0a5d06d58306c732f0bd9063e834d2632f0a5d184b8342c1e16098b05858222c1b160d4b06d58306c7f4e094b076d832c4574e083c984bc2004462e0b0b06a5836ac7f4e0ab105ec83d041081231784008297411b6083d130b82f641bb20f99042083d041d82322705584985e18d60d8b068d8b29a642f3fc706524885e70ce0f1e9e0bce52414b92c17852e8ecac10fa0ad29c0bcc09c14b9281784e58306c57e92017840082db4162a21a7137382c2c18360d9b072d820ec146a0d3505ce83354108608cd042083e34171a0ef1048949b9e14ba0b1b046d88d9c107a0843069a8286c1c360d1b044582a2c1b160c9b06ad831ac5f8e0bd904da82ef410e9236784008360c6c6a08d5050d8386c1a3628a7044582a2c1b160f99064d8356c18d6084117e382f641e8209b5063a4919e6a0e0a5c9c33c28345b4e306786c282bba40cf0b391da44fe9e10020d4b06d589e9e19620f2106ec4ae9e1b0623d506ec82e641ba12da784968ac9c15620cb104288d29c434f0a5d06858262c16160d8b060d83b6c654f2ca7041e8210c4fe92ca786c18ef92694f0801042082c84414d28a786ec8b754126920a7852e82a247c1a09cb04218360c57712b27852e8352c1e963227058582a2c1e2a0d0b046d8386c107a0d831b1a4b89e5a8e33fb05b188204747238589913c29741a960f4b058582a2c11b60e1b069a8c09e10860d83041e4ff1e19f20eae97e3c2db44e8d37c7840083a2415120f711fd84cf1e1412090491e3c276c2fb60b0b07458bcaa4b8f0c011b6383622538f080104c483a2415120c09197a4db1e726a0db104d882f442fa2256105204f31e17760a7b07dd839ec14ce1fe713d84c31e14ce2b469063c3004172a0c99112383cd24e8f1ff5060e82e72568f0b631dfd83d8a468f0b631c4083d8a5a8f34470be94d51e46820e2306918f12c16c5314785c78253c49923bf89723c2824151136479d4285fe24c8f0e5d05b183d8c1c0623449123c258414813c478be98ce1c688f0927059383eec1cf60a67057387f9c5f0f0b6307b18374c13a6097317204ce1e1cba2c8707dd82f9c5d0e09e706f3839ec12f6096705e38d6825d0f0dd304e98d304650e392905b14ca1e1cba0ab51f83832d2590f0e5d04e382b9c156a0cb506e98274c7e0f0d7d058183cf26e0f33fb05b18e16415ce0fbb049382f9c41020eae9a83c3bf41bfa0e049c83c20041d120a8905b88e8d27c0f0b0b07354b81e10020f6104f082102740f33fb05b18e16415ce0fbb049382f9c41020d6e9c03ccfec16c63859057383eec124e0be71b4049fee1c3a1fcc9dfdc348c1c463c4a99fdc8d04571226a114fa4b7ee1dfa083c9afdc26b4685125fb86c9820f273f70bd304d9822ec1616083b071d8344c15a5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8b074582aac1ad60fab179f8232c15622fb9041485f2415b217f911fc5684610020c4305698b2ac1bb20b3b07508f8c2f82308010500826241f2228b905588317416961fc905148222c1ad671e0b808c3e9414ca61e13ef091f8413125c610585820ac1d9208d12ac051f86100249e12f7082c2ccec14be184e58306c1cb60a893470828d2fbc30aed32f09a78414a20e7116a583a22cbc30801050097184161674e0b4f0c200493c3250d04205c7862ff217eea8f0c3354146961e1b15091d8491c266e0af70c262410560f9b2bb083b22adc33647074459b86131274e105858272c3fd60c5b072d83a2415120995051a82734173a1fc904f65d38610020d0b07cd8210418120cd504165a386139a0b9ca470c2624cec20b0b041583e6caec20ec907c8839c4eec32d45055855d863fe227fab3b0d58041001476184009918414020a95051a83554d2c24d6105858352c1b3654a10558535863ffe082b04d5829ac1f361fdb05519f982d2c30f910476833c415620f8d19e082d2afcc309890764838743f9a0aa90484832c416960f4b044582a2c17360fab17b583b6418b2093917a55718610020d4b04e59d18619620b210544591861002098932d082c2c1a960d9b065882ac49b426ba10764830ac1456088b05458216c19160841066a82c8410596ba18400826241b5208d1055487f341082085b36d0c222c1e154da184c4830a42f92084cb2d0c200413120d0b041583e6c10820cd5041682f3416420ca1070482a7419620ec905a583d2c11160a8b055582e6c1f56084d057888fe2c5430c1b048d82c2c1d160d0b041585f2c538d54a1840082a5416820c4cbc50cf8bcee8242c0b450c2994ca4148a1842297b04b8426521062e8217474a27b2133e082c2c1b567fc1192589cd2f64308011a57821044e6a309105858372c2f9608db044583a2c702e081b04358cebaca430da507d28e6c4499208bb055d82c2c15160c1b056d9ff02fc430d0b064582c2c15160e5b055d83174775e085cbd10c22ec1ab64a20b510c2aec94430c5d042e8262417a60a1d070e88c42b8430d0b04c582c2c1b160dab060d83b6cff817821852e8286c1a36088b06c58206c18d6348504ca5ff0614ba381716cb83764126a57c18601820f2cf83080104c482f4c105608db045d8e05c73620c5d042e997041d920eed0514826cc1de651c0b2e0c200413120bd305c482ea472aa0a7328e0c2d9449920deb1f6782f62bd830801072d8356c16160a8b06858236c1f560e1b1c0b834d45e7e0bd93160c3b04108142c1840089d3cc1823b771e178396c1ab60b5b058582a2c1d160d0b070d8232c4a6e0840b060cb3bc100140c194778eddc785e0e5b121a8b5baee830a5d05e98330c15860ec304e18370c19660f57063b8367c177e0d5d066e830cc12667981040099604fc820e5b05858342c1056084104c48e624e8823c78bf20c20041312784110a499104e8820ec90415830ac1616088b06a58272c1836094b18fc82ac41ba208a105908ebdae88337f706288d602c883080104688fb12f0837041067f8302c90833cab1c175c1061002098905a989c2419620d4b05a582c2c11160d0b07c583cac1f360a3b064d821046fee0ec9066a838741c120c2d07d483684180a0852aac0c5fc44691658184288d6047e9d79818600824fc517e0e411c5f8cf5c14823bdf12e78310c19fe4a81072d8356c16b60b0b054583a2c10563d90a540c2004a20279010585820ac1e56688107c882ac41e960a8b05e58386c146a0ac107445a20613122f4b0764823bc19520c6305b18299c1cce0fbb063d82b1c3f8e730119df826241b522dff05ce5cc0613120a8d054a828d41c360a8b07a582ac4196237ff06d4835b41739790184008352c18360ab10460828d2a203080104aa87f5465fe31ff2d00820ac1616560186a58272c15620b4107445680613120ec9065483b441b5208ef05ce8318c1ada0b6305338399c1f760c7b056387f1c5bfe0a8d1bff82ac41a960f4b058582a2c1a1620c49bffc397417220a6f07918958c16ea0f7d072a4b7fe13da0a5b044582d2c1b96359098ffc3e4415620d4b07a582c2c1516082b05e58c9ca65ff09891384832c41a960b4b05858222c1e560e6b05c582e6c677e0bc907c88f2fc157e317f0477821e41f720da5056c831743f920dc098bfc3624194a17d30631830c416c60a67073383eec18f609fb041382f9c416a0a1706e482fd41e46081d078e82e741f660d6d05e28b702677f0989065283b245e960e1d04778217418c60c3106d282d8c77120a67050f83eec1c4a08d904c3825e2797f08ed067882e74119a0f8c9c5fc82fc194928bf86528fcfc417f0cf905374fcfe67ae333e979fc20041f560e1b06ec83a841269333f8400890fc10560a2b058582a2c10960d4b0ff58306c1cb60c8b04208388410020ab1065882284146a0995186f83942487f08011fef821041a160b0b19684ff7e18020e2105208af7c77bf0d8504f74af7e663e0b0b07cd8335453be0d5b054582f2c5ddd29df84c48e97c19620b4b07a58222c1516081b070d828d4132a30df0764838741c120b9d074685f3261bf0d89065283974179208ed05ce83174103a0da5189b823bc18c60b63053383eec13f6098707638209c1b920a3105928efba74bf080104c483624194a089d07a882c8411a20cd10764823bc17920c6305b18299c1cce0fbb063d827ec160e0987054387f1c1c4e0dc90592839e41a720f2306a882a241b960bcb0be58222c15160e8b040d83d2c10d6091b17dc828d418320d1504ca83ae416ea0a8d05e285fb2663f09890652839741a960dab072d8bee415620cb1060c82e441ea208d1066883b2411de0c290631829bc173a0b6307918207414ce3b6307dd82c94130e0ec704138efbe12f20bf5044182f5247df08010415828ac16160a8b06d58306c19160dd91fb5824d25ddf0c0905444dbbe10020c450621834d41d820bd89177c20044e9e2cef9f8782104191627af1e554a3be5f5e381716b789dbc1056) (ReplayFast.packedGroup 6 0xdad072b836dc193e0d5f05df839fc185e0f690608831bce8520aad07068b4445e156329872e8281c10ce3ca8ae94d18a416c20f6934949e4a4e2520d451b835e4a61a6e2e27061b5a4a6132e2e27044b5c4a6fc525e2906cf8b89c14dd7e29862f8e81abc533807068f82a7c1c1a0aad3314cb4444a1546299c038373c1ed2742904d7528a61cba32c1079e8379c1a06097b0683828e2d8530aad125c8fd2ae8530e5d118c8374c13a647c9049383eec140e0a67051c838e41ec60b63068183c641e460ca311808388455b147c993238e9c47ce15bc985dd835ec1f760b7b053382b9c114e2f88bee4c383485815dc9870692282db930a0d151c5372616b6306ebae4c29ec458a3c10b2e4c29ec458a22d4bce4c3034818159c987708ce2ad3931fc105205272618f61fc704ba547266f8e09ecb0e4c304c4bf541c991a385f4afd930a5d05e9825741d2609b31cfd822ec15760ebb058582a2c1b1609cb06458f312c5933bcb05c18b8aaf99364093df8903247daa0be71e1a90022c9930ca5048583d0c1da558c9852e82e0c1d06083cb864c5f1c98121fc6b064c35b441f140c9872e8250cebe15f49860083624194a0e5d0be98299c1cce0d6707dd831ec12f60bbb07bd827ec160e0827049382f9c150e0cc705208372416723e0120a48368c1f460f3d07d982264737141498600832942fa65a49077283d94178a0fb33eb883c7470955a4986c4832941cba08b9044c886c41e7a0dd505fa829a410d20c6905f287f641ac14449860083624194a0c632bc48299c1f760bbb04fd8261c14820dc90418839647a89578984b18250c59694789bac495fc4fbe20d6307b183eec164e0c6305a18321c1cf63c4b04438819aeb130c010652839742fa60a67073383eec18f60bbb04fd82c1c130e0ec704138249c17ce17fb054382b1c3f8e0a172d0492424e6120c63204483ae41e32089910d8829041e7a2a1304bc8250c11ca0f251b2583ecc16ea0f731725825341ca9408986c4832942fa60f6506e282f1412f20dc907d98396412b20f1d05ea82fd2e6130c01072e85f4c167278f11da4832e41f660f19044c83e8c1e3a0a41079e8375417e94909860097824167278f1065c820c444f15e09860083624194a0c310518829041b920f193bb85682618020ca5067283b9415720eb9059c83c6443620c631d7a530261f760c7b073395fc2c813092705938229c1f760e7b05bd833ec1bf60d7b21f8500263fce0817073d82dec14f60bfb21f855fc6124e0be71f009f7c2f7e30a6705b383eec16f60bbb04fd82bec87e32ad512e35f7c61cba0d6307b18280cebe30b43079e557c610020a5d05748345c17ae0a0f06878263c109e0b4f1290820ac14560e2b058582a2c1d160dab060d8322c15b6381705ec83764aee2083d24b889caaf9e3098905e9828741c3a2360ba78c27ecaae20fbb07218c31af1e30d8906528299c1cce0fbb063d827ec160e0a8706e482ce41b8a0ab8bbb8c37141d71577184008a3ac14b9477186658272c4bf15b71854582b6c702d4b7186c485f4c113a0f2905b985fb2fae317d30ffd82f9c1cd20f1d07d9555c613f60dfb07dd839ec14ce0b272738525c610020a5d04358246c1bb20bd9060183b041c694e71872e8ad1c1a860f3cb338c262417a60c9d047683db460720ec8b938cf55c1001527186528297417a658b10bf98242ca0e217dd0fee8338c1666097705ae82b7417fe0c453a28541c614ba0bd33bd88377417ba0cb307db92102ef6371b13cd88932c976209b7054797b04785d4bb1840082974bb620dd7068082374a6a15db184008262414ba22ef048083e24f6620f76bcd8c3114187e0f77046790b02e3636eb10622825fc187e0f7704678a3badd630801052e92ac43fca081504af830fc146a0c431cb252ac6c56209b7054790302c56308012a58932c41bae0d0129a8532c651de3e5507bb552c614ba08dd125283ddc51dd58b1840082624d9a20d8105c083ec41f6e7f3184bb9bb42be6332ab05b682c545702095aab98c352c1cb633dd05585ecc6188628fb3d188b3ec18ba085d38988306c12360d1b3c1082c2c1d160d8b046d822ec16760c6b041e918c440c17131852e834d4126a09950ff58206c1616088b046d82eac107a4631860183762f4630a5d29e882a2c1ab60c5d3ee882b4c16760e8b04358246c732d4c31bfe88317410ba0f6d301882c2c18360a5d05e98b29c143a2afab018c2f4c11762780bfe8c256c16b6088b07458312c11963dd6b3e8c210c192a53d1191382a2c15620a4b072854f4614ba0fab070d8e65afba30a5d05e983ef418e60d3504f68286c11160a5abce8c396c12b60d5b05858222c151608db040d8386c702e5e50b768c2974108a0e8904e585f2c16160e8b046d821ac1236381705ec837641a6a0935063e95f02d9a30801052e903443fca081504af8237c17be68d1851a8306c161608bb1cd88d78281a36e51054782e3c129e575106c282fdaaea33bf906d583eac16160a8b0415822ec1ab6294ea9a8c233c18160c4506218a3ec77f20dab05d583eac18d60b0b044582a2c1b16082b045d8206c1ab60d1b183797946132a0d34b728d994411c60a7f07bf88bbacca30a5d05e99e28419c60ae307718278c16660f3305ae82b7410660e33380895142e8a35a1123c85514688a20d850bf751146100209893f889d244db2221a504208214415620d4b046582c2c1d16082b05ad898e41d91479184008310c15a62cab071d82cec16160e8b06858246c6dde0840b6c8c20047956084104c497a441d9228b904158317416160d4b06cd8316c156254a104f657a4610020989131c8396c1ab60b5b058582a2c1d1609ab05b583eac11960ab1065883d0413520ed105548c33ae923449104688f8e4196144918400826241d920c2b13848222c11420b21042d820b2fe23098905c49f044b6220aed062e82d6c1d1608cb133856c46100209891e55821046bc24511062e823b418520ab105a58222c1036099528f0514461312095b06ad82d6c1116)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x801052e87ffc3fba0ad7056e8942c14ca0965168689434888b0a4304ed8376c17b617db05858222c15160e8b041582b2c1e9617cb3bc2c902c60460840b3c2c3004194a0e5d05f385f9c3fce35fb07dd831ec1cf608fb05038291c1f0e0b27051c820e41df25a050fe0822441f420f0506828394c1c4a0f3d044c89264f4094e85ad02830dc1ade6a99128582594c4095a8586a58232c16160e8b0415822ec9b9142858556997e2f90b0e5d2c42828e4140e0d0707dd825ec124e0de72d2c56216910a0fbb39825221618020e5d05dd82e1c188e0927079e8394cc9920de704bd8341c10721fc1052083e841df20f04b982c30041cba17d304038281c15ce0c17041c83b4c3f820e53052983cf41f660d27059383c9c114e0c7b073d825ec16f60a4706fd8211c1af60a4107d09f9e2f40b0d6f29025681610020a5d040a8257c4aa15205b54c9881614de6c28a102c3004194a17d307898224c1f660a5306928a8d41f7608fb04038281c168e0a39041c8e2143f820e9935fc829041122230132e483ac46d160f3905f25afe618020e5d063083e84110a0a4704a3831ec12f60d2707d38a764770165f9840082624194a0bd30be982d141e8a08c5074b824dc101e0e1f074f83e7cd1f217e3078982bbc1f660a5306928a8d41f760a07041c83064170a56e126dc82dc412d60d6b05858222c1a160dcb10385a3e69ef20a3905038341c1f76097b04938379c4df66a78a7bcc30042fa638853a8c969e41f7608fb04038281c15ce0c17041c83b4c3f820a53044883ecc1f426a79069382c9c1e4e0c7b073d825ec148e0dfb042399b64fcf30d89065283be41d320d05059182f14124a3db907b9569e6124e5a38b53cc300414ba0e5d3a8c97ae4103e0985050496e6413960dcb0be582c2c11160e8b05b58236c1ad6091b05028241413320a9307c9820f4117a0f3d06d1956e414720839060c87f049b7264c9057383eec177609a705208318419054db98bf19d6e617f20aeeaadcc281c120e0fbb073d8269c12ce0c831f6a82554121a0a35078a83c7abd730e5d2d1c8296416b20d59079e8224c917266d9060085f4c1c720a0707038341c1f760c7b04bd82eec154e0de7052083b4c14aa0a531840823f291730c010be985f647ec67d3907698294c1f660a23047e8329c1d4e0fbb073d82eec160e0e87052082ce417823b4907575f4e618020ca50be98227415ce0ee704f383eec18f60e7b05dd8309c144e0e2705538231c14820c8d342c823f42f820a2305a683ecc72961fecad1cc39748db20f3d04499b0e41bce097b068399b6410716c398be98e7041da60a5307d98288ccbb20a3905038381c120e0fbb063d839ec17760f7b04fd82a9c142e09671f6a8398c1bea0ef539ec99b6411f973d9860083624194a0e4d052a83dcc148217c506b0834241b9165d9860083294cdb2083905038381c1f760c7b05538285c11fa0e4d1fb183dcc1f420f651d3c59b6611320eaea36cc200418020ca50be98394cdeb20ed30bf183c4c15de0fb305c283494adc22a3505b883eec11f60a07051c820e43f820c19044882fe41c42362904b55bd6618020ae706f383eec12f60bbb04d38341c6a960a39041c83754d3916359852e82354126a0efd05e65b56614ba080d06aa8f0bc1cb60b0b054d83e6c14760cf5119b82f32a2b308011d3a88fd415120e8914e38302410560841058582b041cb62538ad2cc9e241da56a5986d283e9414ca09651cd88d2a411760ebb05858362c1396092b14e35916612820840a22cc329414b20e25063c5a1661c46244ca42cc342c19160b0b05458396c14560abb30cc5be661a9608cb058583a2c105608bb05ad92882b733098517235ae66fb320c63072e8398c12f20923133c5f666194a17d307928318c5cf1759985f083384108165998558899c410a22084acccc272c17964999858582a2c10567a20b0ccce6c49441419986a58232c16160e8b045d82fac5e91569999f083972cd333afb07d951a661ba609d307818e5c2d533080104c483a0413020c91054883a4413220cc907cb8355c1c020f0104249f8641e86092d258c8215c112e60998791830041b12090d3a788ad1ce232478919eb82d441aa20dc9143897d2296330bd307988352c11960b0b0745822ec16b639b113725d466161a7cc8aa8cc352c11960b0b0745822ec16b626e4a48cc3c8ce233090d23c482d441aa24448bf0cc3c5ca0320f2d270cc3de4ec335a1907985586617a60c5d042e83db462415a19852e8352c16960f4b191382c2c11160a8b064a8236c15560fab070d820f4702e093506018376413b20d85058c5406618ae4de90516821141ef265213ef4822c41a960b4b07a58c89c1616088b05458236c1036381729e882652fbd30a5d1cf28af94654d4de9872e99da415060d43072183cf4124e0fbb05339fba4125a596906c282a5afdd30857048683de4125a64e91cd896ba41ac60f23044b56ba617a60ca31e258318cb1d20873064b83174136609ed06128316c7c0e0878b274c22ec16160d4b0798563a614ba0e5b06ad9e74416160a8b04ae826ac1cd60fab070d94f44f6d20d34b3b4d36a4121a7368bdb4c31f41d4a0e851c7d82762e6d30a5d042b83de411620d4b07a582c2c151608db070d824b4594e366f1913565a614ba0f7904588352c1e963227058582a2c1e2a08db07d58386c107a38172318824d2f4d30e110697569a61c2209ceb534c30041cba7da907dd8249c51123fc907738379c18f6097b05138319c1a0e0e391cb0825f4148208a30510831544d81406986008930451122b891fe48398c1dce0de72514831ec12f60855044982a9c1a0e08fd1cb0896c2fb530ae7319483c4c1ba54da9ade4982a419b20d890be983da41ef208112254836b414da096d072b836dc1d1e0c9f06af82efc1cfe0c6f32548211485520e3f07918e42c1b2a49c9073350aa6141a0b2d16888fd94738a254504688e622c9530e0d2454512a62faa0e0d34948b2dc9153092d29385c2a61df20e250682582a6ba52) (ReplayFast.packedGroup 6 0xe9f0624828ccc66a17f306058299412ca0a5f2f5a833641e860945375a8227caeea3e0d068582c2c10960d4b04e5832ac12d60c1b041d99d8415620e89069a91dc448660f1534ba55dd614ba717506858262c16160d8b0655825ac1836083b076d99d848ee27975051a827f4107a0abd04de82fe2f2eb0a5d075e9a5d61c260d1905fc5c5d6bf6a0801052e9b2d4d8ea0841044a99d8410a20a35058582ac413fa0b1b046d82d2c107a088b065e8326c14ea0d5504da5b1d614ba5c61259a82c2c146a0e6b05b58236c1d7a083d1233837f415fa789505dc83dbabf6b0801052e9b2d4bb6a0a35075e98ed410820995040d8222c16960dcb3a3058ed6100208c105609dd82bb6b0801052e92cd413fa084133b082c2c11b6083d055e826f4fd6a0dcb0445835aceb717eb5901b83a22bd6b2cb704e75bad61e8642b5068582c2c10960d4b04e583a241ee20ab1121982db4162a4be0a15ade2d41e3e609907575b2d61c36091b054583a2c1e9617cb1ffc5e2d616da0b151f069fcd4146a091b074585f2c6f8d7f35852e827f410020a5d259a821041ee20851175482ac4137a2fd8a59ac200411420aa11ea458cd68a6a0b853b725f4d6100261d5069a8236c152a0b0b1e9b821028a6b66d5078f998d41a160b0b04e58306c18b60e5b054483a2418ba085d04f68263472716635bbea8de2c19b27055261a8afd46f8e0a1b070d8222c15160a5b06ad8a62a986b0a831d0282de41ede4035052f9632411b60b0b062d8396ca3920c5ca01ac3294121637c7044f9cc54f12977d586528272c1b960bcb0be582c2c11160a8b07458236c14b60deb06ad8246c45120c5d04f698754b1923817052f8273c12160b7907b7924641d5d61d58400829741a6a0935054a8325410820ad5041e59b56194a0a5d284a8227c1c62378b10658e81416f20f6f39ca9555416a6090b07a182514f12a6e9516b78317410ba4755140b9cc5416160bcb0be58392c15160e8b07a58246c50ea2e6ea3aac342c1e160b0b04458352c13960c1b04a582a241a6a0935040483ed448e60f30aaaac297cb1923b55062e82174bcaa0d0b05858272c18360a8904e6824d2bcab0ca5140b82c2c1c966f95054482fc4e0aa605520648349c18f60a47398a8207c1c4a0a59044282a4c19a60d3b059d82a2c1d160f4b048d9a2541a69705586528391496296055a58a82964ed4a3e0135ca5be5614ba0bcb0be582a2c1d160f4b048d8a1d48ac96b95852c9da94f2c9739584008236c19b60edb05858222c1b160d4b04e58306c1cb6094b04c582a2418ba085d344a828d4154224730420821441e616e9586528297c121609453c4a9aa54161609cb2dcc5aa5614ba09ab05b58236c48ce083d078a96e64141217cb050283a2c10b2091b28f05e256103e0a5934525a2561002089507da8c4c2a12b0801058a8caac1cb60d5b058582a2c1a160bcb070d82a241d120a3507b88a3d2962b081f398ace41c15dd531586529f45412165564be8ad5594ba2b0b53320a964548fca5015054196f94f22b0b8f33145645619b26629052e87ffc17ba0d5d066e82afcbc2b250b0532825944a1a2d0d11e38290a8c2b0d1d14b85e85613960bcb058582a2c11760d5b1cd88b80a842b082b049582c2c1b160e5b075d8e6c410b9641585469ff94a02a0cd93314829741aba5e44a80ad2f948fca0f792c585ff9615060f4323f282114b7ca0b8f14fc95d428fcb7b653df2c25944a155be5842283de45a194be5848782b7c2f9e0f79216050f9615ce09e72ef2c3eec1cf60be704b390722abcb08011cab82f641bb272710be583a2c12360935069a83a84c5817ee58bf082b8410816ee584c482324d53176e5b37282bbc5a1566e58400829743fca0815070f8d14295cb09fd041e5cb9610020a5d04209d38419aa0efd11985b39616160a8b0415822ec1ab6306ea272cd8d4107978e58400826dc151e095f1e178396c2fc20ae11b145fd961a160c8b058582a2c1cb60a2b055d8c1ba8ecb0b8519925ed961a5e0a2f041782f3c3fae6c28a9b2c26dc151e09bf063f825fc785e2c35051f5d596b3325158aab2c8f144a15656587c282bba8acb3fa5041e5e596194a0ead05228e81416f20eaf07b783894aa8a6665051c9d19471620d0d32e4599961cba17d305038241c1f760e7b04c38249c134e0967079e88204174657a535cc5d1961cba17d322d283eec1776098704938269c1e7a0ba304bc9ae9414720907073d8259c410257a5873182c8c13ea0fb304a98320ad74b0c010be98eae414821fc1041c8241c1cf60967073182c8c1f660953151a51696180208fb0503828e410721fc1044883e84dd4a0e7b06c388be2dd4b0f8707238c9e2ed4b0c01065282f9c2fce1fe707dd831ec1cf60a070523829ec1f0e0a39041c87f0414820cad052283e84740a0b79385483dbad14b0c01072e82d4cea327525214282f9c2fce1fe707dd831ec1cf60a070523829ec1f0e0b27051c820e43f820a41077c83e841e0a0e53336c83cf2ea4b0989052e82f4ce44a420504969f2148b8a08bd07d6821b4151e095f04df831fc785e0e5b06ad82c2c15160f9b046d8386cc6b2083cb912c20041802098905e982f9c3fce342907dd839ec145a0a07053d917141472083907d6821b418da0a5704db82a3c12be0c7f04a4834cc785e1fc136ac8396c1ab60b5b052083bbc16160a8b074583884170a0d0b072582f2c1196360b04205171610020989206283ec410e20c7107db825dc111209cb06e582f2c1616088b0545822ec1ad60d5b1cd88217418ba5cc521029f214aa8a434538625731617a60be707dd8281c10720a1d060c826cc1c6e0a73063987fe2e18b42053e42955149d0940c5840082974cf0a42053e42822f4aa8a434529a287f94102a0b97046f82f7c4ca15345b9229aa64bc89434584d68e21441623c4707869a9a480d15545865285f4c11320923041c8241c1cf6096707318318c1f463f791b855791610020a5d0fff8942c14ca096516888943417ba0cdd22228b432e48b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8f04af831fc785e082f072d8356c16160a8b06858236c1c364d9caaaec3294128a6a5ca2aec2c2c1a1648ecacaece6c4bfe9695d852e87ffc162a445d069a823741dba0a4304ed9b39417b5765d84009e97414b9665d860d8f0e449417a5d8ff28205414696a5dadce989741822785ca92ed43b491d9625d852e82f4c2fba1fdd045982b5c12ee0b5d056e99a7288bb40ed2ab65e1761002098905e99ee741f62087105a483edc11125f9d84e582f2c16160a8b045d8356c73622fecbdcedbb94dc195b9d852b826dc18fe6d9cb9ced567414ae09b7063f83cb41c1a6d9dbc729f6329b3b3b77387698752ab3b0e0d052e82f4cb53a17dd0fee822cc15ae097705ae82b741e5a6e9caf4edf3b41a5d6e9db34e834bcf4d27be5293859a7619b20c110fff97852b53b080104c483294115a43ed3c4e8360417020fb107db95274128a651caa4ec7f5c1c220f7937685e276ea3a589d840082624ee3a0e8104c082a441d220d57070083c5c1c224e18bb8ed2c7414ba0bd306ee82acc145e0e112e8a52c76fb1a5a692876820042fc20ae10708833dc179e0840ba8ec3294128a7fecb28ec200413127fed07d8821c414e20d4905a4834dc1f6e08813f7696bb416c20ab704448272c1b960bcb05858222c15160e4b045d82e6c1e960d5b1cd89586418ba085d1885835b4121a0b911aa39c32487ca0b7506e9834542fc60c4cbff6c2004b7da0e170beb82cdc196e0c7728769fb94bcd95bedbcf682d84fb1a73ed84c482324132e6a98a1f6c20041cae0db707478327c1abe0bbf3314943b4fdc979edbf768262483da08c904cb83044d53161ed86089d13283db0c113ec65fbb61002098907d8829c416920d3707db96bb4d9da0ab6ad76c2db4162a5f3107c68e6c460420d9aa176c7f5cf9db0f790508962c2d9db090d3616838e4121a6c2d16a390f947b424699072e523b6eb320800b876d6724100150ed864589ebc8be940ed840082974fa5a4b2d1c4783554183a4e2d051a824d4192a0a95041e82bf45ef208410568832c415ea0965054d88e04ebe9556dad42985b43fe6080b06d283e9414ca096532cc545b61ef27dc8b0b6cbebcbc59416daffa96dc4cc195e6d855694532dcdb17d3059a8271c1b8e0bc72336c3eec1cf6097b05f38259c1bce2f86a936c32943ffe0e4f04858333ab8db0f2d3ee45b1b61e1a33d6a636d12b41cdd746d865287ffccb5a08e305a787f7c1dfe77ad37d682ffc121617d5055683834cca16fad87568e0d45cf977ad854182ab45a1967ad84008262411760abb075d82c2c15160d8b06a58322c12560cb1133882ac4a15a0ec8aad6ce8a42fa565ad8556977228b5b0c0106e98324c1b2a294b115c5c6b61c1a6c28a8d6c5f4c130e0be7334c5fab61d8a0e28af56d6e641726224b19e35dab6aa320bd2ab56cb7ec15a566ad85069fd928d5b0a5d05e98264c1b2609b30ff1820f2a55b09cb367282f2a855b0bcb20565f2b63ffe0a4506ff5b2b617a60c5d1dd082172a95b09cf07bc8b2da895b0c01060382a1c157208b9061082a62a15b08d1042882102815b0b2d14e35fcb61002095b06ad8d3c4598a088b05459085415960bcb3bc25acb61506452ca596c306c1c360b0b05458356ccc597d2d846d82b6c16160a8b072d828ac1576352ea296c29745f5e7f6516b78317410ba375505858306c7cdd7e2d9af09c732bc5b24a12726987529c5b0b1506aa828d2ac5b0bdf2316598b6101a5a4ca316c3834c1997a2d8609820f2b45b0e972f5a5a8b6e85a0988a516c28ac43c1722d8593838e47b423e712ee65f0b61ec60f2305b75b0b6140e5de504835d0b61a9608cb058583a2c10560b5b062e8873410b9702d84229bf32a05b0d4b046582c2c1d160b5b17015bf364f0a3ff8a7e6d573477ae2b4705338399c12ce0fbb063d839ec124e0c0704838f6841c725dcd90638cec41d320f95079a5573672160a6704b383eec1cf6092704838f92ae39b080104c49bb34b50a0cb1133899b32dd9b0801042082144df320ab0b366c228411a20a3507648b1e4ae614acd973e9cb361f0a17eea966c297413ba514ca166cbcfc11a20a8b07a5832c2999b0ca52aa682be419f270cd05e983acc151e095f33c65c336642e6f4d3066c200414ba1fe5040a9a342de9b4be52da6836941f4a0a6518a399484159d5b4d840082974ea9a0ee904f4833dc81a20a832ea6c27641b5639e107d55d53685820aceaaa6c32943ffe0a4f05cf8277c8582092f047c825baa29b1fff252682e7c13be0fbf05bf998a29c9b0a5d17d782c54714a0a35065e92b92b49b082b045d8d4ba949b704d3c269d134d89a6629066f85f7cfb196c4d866183dfcfb19744d86a28267c10be558ca226c2e141bdd784d84c782a7c1b7e0a7f30c65c136194a0bd306bc82be419f2478d075982a3c12be09bf33c6d0b04105d478da5c68387c11be2d11337252e36a71a080f3c8a54e3614de5eb5245091f92fb1b558d06a28347c153e0d9f331455636c31a0ae905078343c131e084f352c9c636eaca0b850bfb5863613120bd33706836b41f5a086d04ab82edc151e095f05af826fc785e0e5b04ad8356c16b60b0b044582a2c1d160d0b07cd8236c17360bcb070d82f6c11967e0d2a86832fcbe1a2bf505c283bbabe1b0ca505418eddcb192082f04bf8251412160c01072e96e64e5ca6359060f9a2941c82342b06ac82d64117a3800aa86d875476ee58c931ac970344661690d840082a241d120f713086c210416423670bf06c299412ca3ff8b706d5fd4193e0d5f05df998a2cc1b0801052e93fd4bfea0d35049a82a2c11aa0cd5064582b6c625d5c0d8400829743ffe1fd504fe8335414860841055e83dc411120acd06265403618ba085d07b6823b4f9e15ff585158356cd4414ff5860d926641c3557f5840082974bbea1fe5040a8387c11be0a35060d82c2c117639b13372577d6b3ea0b37063b998a2ebeb0c5d042e824748c2945f5864588404fc4159f584c48329417a6531505a283d14118a0cc506cb8203c123e) (ReplayFast.packedGroup 6 0xc8f05bc956b41e260df706a983c94a3596ce3b781831944a4278e305158f52ce1d978e38732957c2b1c717f50606907241e1d70e387b49d58aa1c70af73071c2ab4de0540e38fff9d58c19ae0e7706089358aeec717d52f3655d8e5c0e093106988342c1e160c8b05858222c15160d2b072d822ac14560abb22115358e2faa5a42bab1c3004194a0e5d04859e18c2fca0e15048a83e5c116e090f048f82c7c16be0f5f056f83b7c3fbe083f07069118c94c60d0d2f515298e194a56230be783d0c128a6c63373697a8ad8c70a2d242c8b81ccc515463bfb29c3b4d1054463867c82ebaf0c70ca5072e85f4cbc46093d066182f0c2f861fc3041182d5c11ae0877053b83e3c133e0cdf06df823fc187a0a3d06d982eccd3460de50572825141c5e59a30bfa8358c1cce0c7b26365668e2faa71a2b4d1d468c1e864122b8d1c3844bcd951a3bd51828b41c1a6ea32f51c3044bcd96ea384d683afccc4650ed1703911346f8d7aa386528f8a41cc60a6707338259c1f760c7b073d82eec130e08e70fe383d9c1b8e09e704e98374cf6460b610706979b4716267230717834fc108a0f7932e19d1b41bdd67238786916b41cdd7b23b99182ab418220e0d25265cc8eba4617f50506832d479720d3eae91dd48c1a7e388906495d48e165a66ad295696a145c0e414316888354c19de7623222c838ba82470e2f04969bc0abc4717d538e15b88e1ef2081132d65d88e1ef2702cab11c2044e7856623afce82f4a8c47262917035e88ed4b20f9d072d8356c16160a8b0685820ac85597c2386b883222b8470801069082c24199a084106a083e328847098905e98e6c4bf860f9d070e828741d9209b306b89fab2bf87098904768f3d4cce177c3840082e7452e21ff107d48322412426458a5e1d43b45c0d73c387bc9c6b2a78708ad3fb28b81ccb860b6d045683174feca5a853f965970e3fe6080b06d283e9412ca419932cc5c70e9e060b2d3f2183044bd857ec3855d96572bd870ca5356182e5c1e6e0bdf0bef82f3c15f20e0d3ec65ab0e1002098929a183ec410e20d4905a483d241f6e09770480822041f120e0d04448272c1b960bcb05858222c15160e4b045d8312c1e960d5b1cd88317410ba0bd3060e82874621609b3067683942a6870a5d05e99d50c1e6608b305ae83834e4897543ad21832941c2e0e57076b83c5c128a0af907069cfb2a2877e2d33d68e6c282870b7936e45f90e19b2764306ab83edc92f97643b52183a5c126e0f9f05089690e1c1a5e6cb521df10c1cae0db707478357c1cfe6f02be21c200414ba7f830774827a4122e0dd705478253c14220e0d07bc992f4aea20a83053297532ff070e0d33c18265c1a6e0d1f062f9bc0acf07608306529760c1af20cf90508830dc87060b9734c150e0e1ade089737815760e1ef20a113cc19260c11c60ed706bb9bc0af3070b97079b9a60e12be562ca4c1c20041312418307d89fcc283070bd3234183ccc15ae6e510541821144a1a55e4a341c200413126f03054883a441c026ee507988321416960f4b1913965a4152e088b05458206c1f5633c504ca5a20ef3922faf04b28e05c8a59608385d88385c196e0b773781c2844a2d94f03872e85f4c151a6e0304718378c17c60ed706bb8353c10be17df053f83dfc1e5a627d0652945b4165e0f4304a282be41da60e0d04f3943b41cf60967222e83cfc121a7c2cb701c262417a653bd054183d0cad32092707dd8299c8ffa0ac9074b824dc101e0e1f074f83e7c18920a3304e783cb414220f79070697ff4162a2017069a829941c3623c1195557ff660ce25cf2e1099f44fa6a2dd5136b51ff614ba0bd3257e85f743fba0ce3057183b8c1e660ad704bb834bc1e5a0a11070683de4b3fa6a2d1555567f61002098905328973c47de66fd076490b3410820d0b05858352cd7420cb0b37edebf4161665a0bd7ec352c1b364da1055852bf61002098939be8360417020fb10538835241e920fb7048083e243fae0f2d2d76828441c1a0f7934509fdf4192a4c30bfbec2f4c1a6a0c1b050d8386c1616088b0545822ec17360d5b1bf683e32e6fb080104c49e5f41d020981054883a441aae0e01078b83cb41ef26abcbcbed45f4145e0f2d24bec3834142252cca8bed09f41af209651cfc83cb47bc20f79067b989f41c1a6b2d1fec87f3c16f20f2304868c2d41d9d627d87069497284fb787d05e7820bc19ee0f2d0706943b4ccba48ed3e9a5e1f61c5a707d05478257ce779707d840082974977a73bd0774827a4142209d906d583eac16160a8b045d8e6c41c1a4a2ca5dec28448c5973bd8508971b2a77b0ca52c5e835e419f20af904c483cb4d37a71bd06a487f5c1c1a0a1129385a6f6139e0a112d165c6f6fd7a0ad706978383489797ebd840082624e57a0e8104c082a441d220d57070083c5cd57b0e0d05089d862e57b42bd04df83834f6b942bd853783834a1da665d325e9e2f44742765cb25ec33dc897b0a1136685e2f691da4cccac5edce74145a40bd06d6839fc1c1a43eca05ec3834b67a0d4504cb834dc181e0d1f054f8367c18be7f5cad9ec3004bdba0bb1070b85f5c166e0cb705db831dc16ee0c41332e943b491da493d066c9b34412ca416ca49ec2004106e695d075b82434568e0a67073383eec18f60927054382b1c3f8e0e273bee828d41a6a08d5066a82104d87a0b0b30ee5b0f63ffe0d4b06cd8396c13b6500d1e5f8290c101609653e78822f415620a3705ce8395417220f2330645df7610020e5d0fff83454192a0a95042083354126a61dd05858352c1cb609db28068290c12ca0cfd0558828dc1e7a0b9107918226441f24b71075c58776117639b116855fb76fdca0800af6ec2f4caaba6add216e82acc1f6e0a2f050883de4d9a16add84008262415020cc9056b9627285bb7b5d226e83cdc1c3e0bdf05e7999741422765ca26ec2624d1ba0b4921765a376deba675d206e82844a95a516ca06ec273cfebb50ed2faed23b4bcd96f5d8407833dc142229f9366859d7617a608b32f4e5ed76136e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe5040a82e5c19be09df35599e52aaa977cb304009402c1311794b86529f12cc4960c431bb05c52e14ba0e5b06ad82c2c151608db069d95ab29c970e5d0fff834f411c60ed706a785f7c1efe09ff23499712ccd65624b854183834e5157c4b9250830d2b897744b32259fb74bf15744b841a83a0cc591644b852e8342c1916098b058582a2c1b160e3b055d83b6c8be60ad2afc5c98ac5c560cd305698ef2c10260a133f645ee2e1c1a56b2adc5c38348d656b8b84c482f4c168a0f45046283a5c166e080f05078247c133e085f2b199662c9c660f1eacc5d9594194a668b04e7838349fe60e45040f82e4c678e5ead07b59b6845c0d668b87bc88a247fae2dd7123c83baa95170e0d33f95ca2e18020e5d35059822c15d217e90ff482f5c1c1e0d0f04c78363ca116488b04869c22a91176e23057b5c22e95e60c38a845d28cc1e1d608baf859e82c1dde6e0aaf85c2624f4166e0b04db82a3c14923c2f072d8256c1ab60b5b05858222c15160e8b06858312c179608cb3285928cc147d650b86da9442a8a170935069a8334c15a61ffd07de8d0aaa2170801170382a241d120b7130865b82e100246b306c09582e8c160db531f95182e94660ab6bd05c3cdc12be46b2b505c200413120e8104c082a441d220cc920055702e1396096b071d832242ff2080504695102e1002098927f991acc1d0209812805c2a441d22400b860883cc41a9679f323f953fce1d2e61ed04619d2cacfe70b61317951fce1a960f4b046582c2c15160e8b045d96bcac7e7080104c483ec410e20d490480822041f120c1134f9517cec7267a2cbcf9c2c2c11b658c8b4f9c29141e1209cb06e582f2c1616088b05458392c18960f4b06ad82174183a0e51188556bce1a760b5b329952bce140e2cb9361654bce121a41c8b179c2f4c3ffe54f30799822cc15ae46b3077f553ce3ffe5573054183ab4e1e60e97275982e7ae1e71fff2d0293dcc19ae0a4f07df82dfccc194f7384618200413125e6d054883a4419920d5707988352c1e9608cb058582a2c1d1608bb069d82d6cff655573b739834b4e2e6080f070f83a7c94660f1eb8b9c2004b40a776307408355c94660856b739dd9cc1a5a6a72bb39c3514132e0c0f068f82a7c1b3e76b2b539c200413125fb307408260415220e910464833241aae0f3106a583d2c11960b0b054583a2c11b608bb069d82d6cb1927fb38522994cabf671fff39d98293c173e09df07df82dfcf95a27851d3a9f2cce56573b3865282be4936665b32359836b412ae0bb7053f9b2ccb73965b386cb82cdc193e085f3659979b2936708d7053b9bacc17760fbb0533824345da96eb39c58979b29d6708c32f365dace1a5a56b3852299ace2faa4732a359d2acc17be17d52a995aace16c22550a559c2cb4ee6572b3bf968217418ba0e1d13045f2ce8bea7a152a595b2ce716232c536365d2ce1e1a68b2aa59cb81c7e8a2cc5210a8afc418b968b392bc9d7249f9a3e0105f387f9c1f760e7b04038281ce45977338bea934cc18162d0aa399d7d741a160c8b04c582c2c15160d8b072d838ec15760edb2c64994ca9a67756305ff954ce155a5932b299de84c15a54533b7c9832b4d2655933860892932d2670c112966524ce148a0b8523b287ffc17de17f73ab1578ceeac60e5eb719dd58c1eed4e338506928caec670f850777558ce3ffe7ad2b319dd58c187d46338fff82ba4149e75630467528ce100209890bea9c0cc15220e9106c88232419920d17056b9bc4c57ca76ad2c649cc4c10ca08b0b819c262417a656d32ce99e74c188a0c432de982d141e8a0f9f050883de45bad5bd385e99574c1e660977173e838ec1e760b0b06c58342c3f9670ed1dfa5574ee12609b724298f0baf3a75ed338e95674e141e098f05a796c4ae3a71fff077f839dc173e0fbf304957b4eff265f933ab18297cf52556d38fff97d4c95a67ad3850782e7ceac60a5ea569d734c17ae098f05a79fd94fdba718cae69c7ffc89a60eff073b83efcfeca5f5ca269d1a4cff2675632fc995a4ccf260f77047b835fc1cbe5b92afa9c200413120b532aa9821c414e20b4907a4825dc73ca591315f296324faa60f85071b5f54ee2260ad3252991ab47d92085caaa9d654c141e098f05a790e4ab2a71fff30a983bfc173e0fbf37495854efca6099f37295f94ef0a67c5321c95b94e194a7c533c2990e4c1a8a0c9f042f8273c15f24452a529c29741b260ecd041e83c5418697c5385e983ccc11664acd04c4838ec59c60d3aa229c3044bbe978539e1794d948aba0e5aa429c396c16160d0b046d9c3b476a97f93bab1825fabf27756305ff5be4eeac60cfea7c9c363c10fe5793bab1835facf270ca53ab182be41e5d5b93855683034bb2659f4b9c9c26f41a315393850694f0ac72739d505e950e4e181a4d932ec9c2da4feca7edca6c9c3034f3262521229688c94b1917993852e820ac14560b0b05458306c19160adb1fd29632489c96e9387b499ab491da3e54ab49dd58c15fd669386569bc0a8d2775630bff5ea4e912617f3060594a4c181a5b12a949c200413121fff378983034a8c60fb10538822dc1b6e0877073b83ddcb5da7f82a449c2834e1277f1325899824eb6266f132a315fc4e3ffe7713073b5bc4e3ffe4613066b5dc4eb6264b133ab19184c1eee5462ad89c345c17ae5462a589c28447ca97313852e8af94b2260ad306698364c8d5a083d045d83c541b7a0b0b044d829d2b2270bd3071d887941a75711385e98334c1c760d3b058582a2c1f3608bb06ad87f3455ca0c5ca309dd58c13ad7a13b6568334ab4270b5320099204cc4260d1738715884ee1c60c01072e82ba42fd21fe905eb8283c1a1e084f05a7820e416d250e2a409c5f4c140e090723368341a802717f533f19c38abfc70d9d072d97b0416160d0b387659f8e18020e5d057485fa43fd20819068b82f5c141e0d0f04c78213c169e0e3d04969b38c15ee083905038341c1f76097b047382f9c1bce0dd304e983da4194a7ec305458322c91da090d078791174a286) (ReplayFast.packedGroup 5 0x7beb06059626c5cfa0e3b0585820ac4a425b8aac4ddcb34f7d5689b84c482f4cf7d6561b05d683eb414ae09b704c7836fc14fe763306529efac1816531b06bc82be4f456082ea98ddb46cd0367beb060583994f4556d1b841783da414ba7beb05a98302cd8360f9d25458396c1ab6624b058582a2c1a160e1b069d8383491da450aab0ddefac16d20a452d0d5e86e1ed25a1b840082624903667eb054883a44f7d60c0b07069002ad8370e5d0fff82cf41f2e08b7048f82d7cafd60ddeb40dd9a4cf7d5481b84c487ffc1a920bd7073b9efac1d5a7beb060583834dc1557eb87b496e2acfd77beb06059ee2af7d71fff05b4958cc8c6666cb27c987ffc83d655eb077f839dc13be0b7f3071557aed3d60bd706878213c169e60e2b4f5db8ccff265f9333199be4cac4541ebabb583004194a0e5d0fff92dac2fd21fe905eb8383c1a1e098f04278313c1c9e0b4f07a78333c191e526d057b83d0c15f209452d09820e4165a09ad05038241c1f760e7b05f38259cb1c652f32fae9fd941e1d576b8fff96dac1dfe40e306ff56daedc667f932dc552dae1c5a47ab0ff98202c18160da507d28299412ca0d65231999b2cac66726b05eb8343c131e084f05a78d2a4736208bb065d82c2c111609cb06cd8396c11566fab074e8267494567a22b935c7ffc84d66f9305bf509ae1c1a4c6b37199fe4c8d654c6b8fff83bfc1cee09df07df943b473627a15045d832ec1616088b06cd8396c11566fabb52c9df0c153a5c233e119f3c28f57098905e987ffcb6560ac906a282d141e8a08c5074b8365c126e0b3704078283c1c3e091f064f83a7c133e0b9f07cf8217cf6560b5307b483834194a656533458273ccfe60af9265582db41e3e440b07228207c15de0a1304789702c8c4656e0a655c297418ba0e5b04ad8356c1616088b05458236c15560d6b069d95cac15de0a130bfc82fe41de27392ab95c297415a661c906695ecae1ed25632ad95c262417a61fff2d1582eb41f5a086d05478263c12be09bf07df831fcfc560f6907ce8256c1ab6088b054582e6c1a765e2b07775f8ae1ed27f92af15c29741f0a0a13046982e3415a60ebd38a55e8ae1c1a5fe2ad15d48ac18ca4932a515d5d8c9785722b87c282fbaa4570f69040087ffcf0560d8105c082f5c1f6e0e77371983834ac15782b8fff9392cc0560ad705a796e2c1dfd602b8fff93f2c15d209172dc58293a9f971fff37a599b2cf39609df05bf9972c1b6a0e0d2876940b4f42a2e071fa283a2410560d7105858212cd21965cb8fff94e4c167d79cbb0e58383c1a1e0d8f04279db2cf19561cbb7c99d58ccc665e332bc995b2ced97090d236555b2e9c6608beb365c345cde2546cbac659fd2c18020ca5072e85fa43fd20d1706878213c189e0ccf3c659222c15f20f432579820e2f197539307875632e194a7f4b068b8343c109e0ccf04a29222afe976f13331996d2ade970a5d0fff9ad2c1bba0d57042782dfcb6970e0d25595ad2e1c1a0801052e87ffcaa96)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbdf0bea838341ed25532a02dc262417a61fff3df59466c1a8a0b4507a283a5c1b2e093705078327c1d3e0b9f07cf9d66c188a7beb060583da4cd15759b86529efac16a60c0b360d8273c15f20b6925459ae2aa3371fff3df59da6c1dfe0fbf05bf9c8acf435769ba54d8355c1f6e084f0bea83da41c1a4532a54dc2f4cd1360f33056b825dc169e) (ReplayFast.packedGroup 1 0xf7d60d2d0fff9916c15d2091706eb8203c151e57eb05275916e3ffe405b05cb83cdc13be)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b43 : f 43 = true) (b48 : f 48 = true) (b76 : f 76 = false) (b90 : f 90 = false) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 44, 65, 73, 87, 97, 152, 180, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 152 ||| 2 ^ 180 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h44, h65, h73, h87, h97, h152, h180, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed32Bank.L0Data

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
theorem Packed32Bank.L0Proof : Packed32Bank.R1.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b32 b36 b43 b48 b76 b90 b103 b107


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x65a025a862d41168016a1f3583cd01cd4366a0b340ffdc06683a6a0d3503fe029a864d6093401350f1a86ff038d7818d068d417fa03fc1dfd06fec1468046a05fd0e1a061ae043419fd041a800d07f541fab03ea04fe807f43df81dfbe06fc1afd057e80bf073f419fb027e0c7e86f5417a807ab8775037540baa19d409d500eac3da81daa06d50d6a056af016a047e803f43ef81efa077d86df0735419aa0b7c04d5c31a811aa037d006a0ebe87d560f5407550daa82d5035f7e0354057d0eaa865f025f41aab02aa0caa8255402f83cfb839f019f402aa1a7c1e55053ec04f838fa0c7d023e072af032a043e8695414a804aa1c55801f031543f7a0fbc07bdc3778177a03bd022a0ede836f605bc19bd042a8015026f7c03783d7a0ebd0fca035e86af60f9407950dca82e500e570eca06ca82af40b28057a19958265006543d2a0e940695e1a940a95014a872503254092b044a004a87c5439781e2b832f01c54362a0b140315812f062f43a2a0d140515fc3228122a01150f0a070a818561a140a15010a870503057020a040a800543fc81fca07e586f902f94117a00bc03e5e1de40de502f28679027943e7b00f20f7283b940dc835cb83cf02b9405ca1ce40ce50272c0e7831ca08e500720d9ef87d903d940eca1b640b65059ec06c83aca0d65019e0e9ee05641965069e814f064f412cb00b20f32824f41cc80ccbc34c8027a1e3d071e0532818f602641c65063281190219700320fd2868f41f48147a023d81e906e94387a0ba403a5f8769036940b4a0c3c19a504d2c0348087a1ea5041e0752e003c1fdd07ee81f701a94354b0dee055280a94394817bbc07b8194a1ddd025206ee8629605dc08a5005287c903c970cee03928277403b83dba1b2582c900c941dba1d240d25f02920c928249402483c4a0e258189068940dba0a240225c3848184a04250412001286b761fc407c50de280f107717837101714338a09c401c5056ec05b83d8a1cdd066e026ee18dc0ec5046e803701b161f5c1ac507ae82b100b17f81d706d74398a0cc40b5d0262c3188118a00c50fa207a2e07441b4501ae82d100d143a8b06a202a2865141288028bc3ab83c8a0d5d03220d22815760a4402450e22865703117022204228011412b802ba1e5d87e103e141cba065c1a5df052e03c286e1404b8170a1c5d80e10761418ba045c0d85c10b80b0a005d0cc20fce83e76079c1b9d04c2806102e7787a103a140d0a1a840a850142c3908190a0485044201cee00841d9d0f82836703c140e0b0d82058280c143a081a0bf02820c828241402080b3a1e058667026741c0a06040a05c0408380a0c0502020402800161ff80ff903fc86fe02fe7806700fe43bf21e9c0df902fcc1d380d3a19f904fc0f7ce0ef81af90d4e82a700a74393b0c7c047c803e43ef01ef3e07781b79064e812702de406f30ebc044e835e40af0013b865e025e43e3a0f1c071d0d8ec02f0163a031d0f3c033cf0d3c053c809e43a3838f20c79811e021e400f21fb80fb9c0f70377203b90edc06dcc0b70337209b900dc0f5cfe0eb806b90d5c82ae00ae43973065c025c862e401703e7383ce01ce436720b380339068ec3a701a7205390c9c049cf009c0f1c838e40a380c72191d868e028e404721c38091dc1870023a1e1d021c041c800e61fd80fd9070e81f606f67c17b007b2061d0eec06ec817661a1c0a1d0cec80870276700ec0e0e830740838103a001d87fb03fb43db207ec1bede0ed80bed036c86b600b6439b3066c026c80fb431b011b387d6077b41eb21b580b5980d6075641ab20dec0559f817b067b413da01ec1eed0cacc12b002b20eed03760f2ce0e5806590d7682bb0696414b3012c0e2c8316408b005dbc39d810b20ced002c027687e660f9807990dcc863b023b705cc01cc876641b3001da0599866607db41eda076c0999f0db600cc82db43d301d32069980db075b435320a980299c393019320499044c004c87c660f1807190d8c82c6035b7815b065b412da016c1e6d018cc3a301a3205190c8c048ce0e6c1e1903368386018661a6c0a6d0d0c828600867fc38301832041901360e36831b6081800190ff483fa01fa70df405f480fa43bd01bd2046d821b017a433d2006c1fade0fac07ad04f486eb007a4175b01d60ed687ba41b581dd3816b066b405d204e808e90074c3ed01ed207690db405b4f80da026b43ad20568196904b4c3cd01cd206690d340534e02681c690634811a021a400d30fd400d683ea40f503753c17503d5a1da906d402d4866a609a801a90f5483aa03ab703560d5681aa41558055a0aa9872b032b4055204ac1ca9f862b032a4095218a808a90054c3e50115a0f2903940d94e0b2803290e94834a014a4325304940094802b43c501c53c3e5834520a2907960114870a60c28072d0214820a000a70fe407e481f243790179203c98772037240b921b2c0b2df0ce404e4807243d901d9206c986b202b2405921cc8032dc1990099218c90464006487d261d2c0f4903a480d2034b7835201524129201481e490724c0c9034920a4902960124e1c4808490c9687e203e26092c012d0f1681e206e27f07160316868b407103b120d89816206624145a0988022dc3d101d1206890d440e1682a2602881c890644830b02227810b01c243612082c002d0fe6c1f980f9a1bcd05e601e6e03081dcd06e68242004240b9b0f040ce6838241398039be1ecc0ecd036681820282404130d66020482b3410103fe383fc01fc437e20bf002cd0e66c1998099a0ef103780c66f0d78057882334019801e21f7187d301dc436e20b700371c3ae01e9a074d0da605a6c06983a9a067106a602a6fc34e014e202710e380638811c6087000710ca68253005370f260fd883ec40f6037620e4d82ec00ec43b620db005b1e19b001b10f5883ac01ac4356305580658812c431600c9b822c002c43e620f3007310d26c3660166203310e980526f8093071341a62053019310498c0260189a1e3102260426e004c1f8d07c6838c018c434630518011881e343860371bc18600862083100180fe883f4607d01bd101e8877402e3706e802e880e3433a013a30ec606c681634331803a3fc3da01da2098d0d6800c687a360e8c068d0d4682a300a3705680e4680b4439a019a20c8d813401234111a18d0008de1f0c0f0d0468803407d440e1b0d86058683d440ea036a382d400d443aa20d5005510ca8c12a002a21e5107280328f86940294404a21c500c510228c10a000a21f9107c80186e07901b9105c880e4074341a1b06c80286866443218121bc02183c1a0e0d04c800c887a460e9006910d4882a4018370e480648868341418092208918083002443e220f101c0df81c406c44162203101d110606c1a200a22191104880088e1e100e1103088284008443823020606088104410200023c3fc01fc207e10df0040682f86000c03e10ffa83fd0778706f002f08678413c00fea01e187b803b840dc21bf40bf5f0d7001fa80b8439c019c204e18638023843bea00e01f61c1ec01bea05f50cfa04fa807d61ef40ef5037a86bd01d8786d802d8406c21d600d6102b0c32c015ea1e6107300330e1a600a61013087180318604600861003087e800bd7f0e7a07d0833d409e837420ba180e8076841b4205a018f5c3340134208f5007a00d087dd61ea00ea1035086a802a8780a807284194204a018a107bac0ee8114200a10f900790e07201b21059080c8074841a4302900c908248436e816ebe012003750f10875d038841aeb03100d1082884044038438308015d40842197408210010c3f801f8207c10de004baf05e001e0805d43ce81cea0675869d077041b8219c009c1c03803d820a75013a0e3ac18e81d8206c10d600560fc058039820475043a0660801d604c018c10fda823001d0707da0ea0835040f6802821e4183900190434820a401bb5e02401c41062081100210400830fc007c086e0417000703876002ed41b020580198101dac3b681b6a098100c002daf87a003a040d021a800a810140c39001902048104400040e1f000f01038086c002c04336b04da00da87ad41d680d6bc3568156a02b501800e5a874060d0005010c808240004070f00070081804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9809b34c2d544cd31d9b0efd4e9a62f9a21409534c766c3e75326994b085a6c2c0e1fc7182087d1c3b361f3b0efd8bea240d3154316208250a5f53156d193087b6453522aa9061e88ea616aa175d0b4e4b6a6154a166904c885cc273531f15046a4a6a6180232610f6c8aaa416aa0bb50f1087e842a812aa98600855b42f2a1f951654c5a7469531fe90aa0492a63c260ab30b5982e4a61530c010ab685fa417d2169d0acc8550276531ef30ef9821cc2ae61e1b04b58de443cd925298600857842dc215409894c2c24154a09130f5682d142e8a0a4904a4879a42dc922298b268ef82785308010a98824c43e821f2104c04a0a618020aa50ea18245c2c6e0bf7044f8237c2afe0aff05ff8763c2b7e0c450af085b842c9a3be10aa0487263de6080b10484bb262a7a20891e248f32445921eb31c2448b26511228c89e64c31f42cfa28890bc787acc51932b49048585c2c10e60b73053587fac1636398895a4c20041a1230491428824243c121e6d0e94829ac12d61f890439855cc2b620cc90fd9877cc649309810f90858c2789317851c24831f42cfa178e9c24c7c3c14fa0a3e9824c202c14161e0b0439879cc16e61e1b0af9879ac2c3639890ed285e9467c21e6c9cc4c784c4d121f0f05ef820fc14fa2c89051f49a263c260c7d0b3e85e3c3d1e1d8f1644c7acc13c61ee319b0879b251131d370b3e831da4113080104b68761415722bf113f8821cc3f663a0905058582c3ce615730af98212c126215310eac82d64114208c111784e82610020d0904b6824243c1234d10e94857cc3f121e730ad887e2c3ab21d690550826024fe31ef304058d34257e3080104b68242c161608730f3987bcc10160b8b0b39824c42a6209090f048756416b21ea104e088bc63ad209809e78c20043ffe1ee504b38759c2cae0957043b87bbc10be165f0f2f8757c2ebe1f5f0680821a46d222fb11938879b42cda210105878f14412160873047987bcc10162b309938c29ac3cd6096b0439879cc2ae6090b0505877cc420234d105874bec618020aa51958859b414d61e6b04b5821cc3ce6157304858282c3be634d1058787a7c177215e10b708e3446c2215409958c30043d3e26310485821cc11e61ef30405829ac3cda2b310587857842dc2280117184acc61a121d85055c824242a6216c91d7082a4272630c010aa082f8442630a9b0b4d8296a5c630c0110a882a924c630c011c1882c3c2bc216e10aa085e6c3f361f871de84e0c678a21e6d0f35825ac3ce615730505877cc69a13bd1860082a944aa21e6d0f35825ac3ce615730505877cc71a234d1058782ee42bc21541054d8566c2d361d9b05a38309c702134d18ec282ae4412138d1860082a942f663e01056f8309c2f0a1d9b0484878242b3635110aa082ae42bc20b0e92a8c3004154a3c51058788546177215e10aa082a6c2b36169b0ecd82d1c184e2e909e28c76141572285119f08e1465a420a0a9428c342412121e090b648be463a521f889bc8c34243c2608ad0f968ce463f1217cd05c94f6461536159b0bcd85a6c3b361f9b05a38309c3f0e2e919f008e0426d231e13055985acc2f4a1fa505c98f2463c360b1b043982dcc3de6080b0b8588246121235110f044bc461536159b0bcd85a6c3b361f9b05a38309c3f0e30409a88c3424126215310494833243f1121118ade822f42d392e119000855026c230a9b0acd85e6c2d361d9b0fcd82d1c184e1f871c08490463e5a32e09c08c59d4608128118439879cc12163fe18af9879ac6fc31e6d13f0ccf842cd93be18bcd8a2045bc133e18684824c443c2153096f0c2a6c2b36169b0ecd8571c184e352090f0c5ca413921f889770c21cc1756168c9370c5e8c13193ae18b9682cb465c30d090f0982f343b9a34e18fc482e4c2e160b73058d4c3862d221f489070c23243e913f618600855b464c20a610acc8f4842ea93361856988d862c660b929eb0c55b43eaa08d5042a8f48272c30ad30fe64a5862ada0b3b05a38550c12863661993087b642aba0c3d0b4e4c986154a0bb90b6c4f1863dd616f50669857f248c31f55046a8250c2a86083d04ae85a725f43169b05a34de86168e1f470b4d8766c2b0e1fc705e38c0825b4315cd04e6896863f120cad05c94a6861a1217a90fd487e227d431f2d05c94ba863b721e4e9b50c300412ea0c4305a387d1c2d361d9b054d877ec2a820c95046a4a2863d9a1e6d04ea889042cd52f2184398786a6e430ca50b7249c8614e615aa9d90c5a6c3f8d2b218b91820ca66431f531190c2c8c2d393d21854a85a725a431e730af94d4862ada09130b098284c2e461f2313a087d4a5c4309130b9185f4c1a193a218ab68584c14261f2312604f08618ca2c21851287e2268431f490aa087b6c3b36159a9810ceb041225202184898561c170e169b0ecd82d1c2b8e0c2705218584c1426172319604970612260b470fa385a6c3b3615870fe382f1c718126c18bfe85a7275830a1311608cb063a661f529160c55b42c260a130591893063fba169c9c60c584c41821dd30fa9483062ada16130509879744e8316630b4e4ed062db61edb0b4d8766c168e0b8717c08550a4a831e1305d58786c151a2141859682e4a7c83169d044a82d526c83093d0b4e49906139a0b929d20c5ab417692a418439829aa64831f9505aa4890614e608aa9e20c320c2d392c418ab68244c2ffa080313404a1062e5a1f889820c550c5f0209429fc0c2e6c17f52f818641855b41226169d05fe8ce062d061f5291c0c5a0c7b0308030fa94b6061506169c9ac0c55b43b7a0cbd0b4e4a6062ada09130aa18250c3ffa0c031340c5a74750308830fa94aa0610020d09058782a3c5a012c818600855b417d217e91c004a2063f361f869840c30043f8e0c270b4d8766c1676159b0f6c85b6417d21e990aa04b40613021f890b398e4063ce60b0a9480c25343f7e3e009080c59f43d3d3e0185528244c2b660bb30fa94e8061802156d0f6c85b6417d217e9054c85a647003169d1400c550460031f871000c7e6c2f35) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010f098ef64406a08730f79829ac77aa0b6104c08aa0418e6167304a8829cc3ce62e7905458546c17260cad0454820242cd9203586848784c12161e1b12d088f5277ab1531049882244797123d586848784c12160c8b0ac58312c3c961e1b0fc4827641726095104548cee42a7208f105818226279ab3d950b3a88c54168e1f470b4d8766c2b0e1dfb122a8a5547a2a0c850fc68cd564aaa1ef3100a8b55610e61e1b1254495561002321506844a55610021d8d0b2685e3c3d6617851d70859b4402a0a6b0a98821cc11221fb304c04915610021e6105b08bd6475c209810ec6859343f66178f043987acc14d6166c9ecac20043c2609131bbc8d6042f1e158705c3829342f0a169b0ecd82d1c184e09830b3a8790c18061f53061982e4c3c36151b058d821cc3ce60b730b3985c2c13020b6110e448c56130635389e8ac20041a1209830b3a8250c6ad22c391fac85e3c3cc21eb3052685e14402a32158a98824c411220981154087ecc12520873040587822402b1df317cc855cc12d6166c93f2c22a43c4a0b9295f2c2ae4181d33e58ab68244c3e46172313404d7961a12156d0f098d194714a16450f22825142a8a1d45060f85c7c3e262e650ae385f1c2d360b9b0ac3822ec3db232610674858643d320c3d054c821bc2d3a1dcf0b4287a743c721d2f0f25821cc2e961deb1f32c788c3af12e6584898584c14263a210b91874cc170e3c658fa98b1963b360c269a32c55b4122635a510528284c74421d330fee8561c3b0e169b04cd82cec138e32610f4c85d8a6b4b3aa50be382e6c11763261054c8fa9619721f8e9752c5704121231790bb94ea962c263a210f918561c2d36163b059d828643db138a584898f494564a20a58ae385f1c2d360b9b054d8561c4f092b2585098e8843a663b849e92cc4942b0e169b0b1d82cec2b8e26849892c55b4744215c70ee382f1c2f8e169b04cd8766c173616db0bbd87f1c11b61707067d87d1c11761ed9193087a64187a0a990b4e87c8c2aba175d0aa185ed42d0620450b6785d3c2d2e09a7046785cdc3c9e0b0904898593c3ea608d3162283434145a1f490f148fd14109d20c584b5879b27e8b0c4f040083424150a214504c082d84628a15310f798bbe410e60ac5048587e22628b08910ea7485161a121e130b39879cc1616151b0fc482e4c158a0c2512c24b11616120aa50ab8821243f920bc91b9048116161209130fa68333418192785845d8dba2770b15870b4d82cec64c21e9916424b6161206155d0f6c496163f6616730439879cc2f96151b17bc4ba162b0e1f3b1b7449a163db216130f9182862650b155d050c48a162ffa1f5c9e42c280c2fb12c858ab68561c3b0e169b04cd8571c138e0a131782c7f742ec537058f9187ff42c26397905214cc164cd21f469182c30042e721fa10e9c4d4163a321e589282c76e4199d3905843c875e2520b08730be54c41613022105843987eca7c0b16c506324b8163e4a17389b02c584c142617231502c798c3ea532058f3987e2a440b08330fa94f0162ba6166b053987c6a480b1e1b15ac821cc11221ef31e5c824c25ff31fc7061385a6c3b3615c705c38ace247f3156d0b098284c6a421f230fe385a742d36163d059d8c9825df31e130f79877cc10e615730f0d830ac49520b9306128319249f30b8b0fc5821cc3ce61e1b04158bde649520c649bbcc7ffc66f2158f063e87c3a66f31fff053e879f43fbd2d798f4c82664595125798ecd82e1a72f32ab905e34a5e619c2154098bcc29cc181521798edc82ee4181d2e79840087a9449521e1b048d8546c3a3608730539879cc2ae61ef304a5859cc2c9609310f188224413b209810b90858e267730c4b0f258c4e27b7308010eb087d84130125b998dc82a9273731e190fe285fe263730c030ee2820e27d73166d04568cae26d730b3d1bec49ae6103a1d3d0eac4aae63b361f46995cc79b44822166c9e5cc20041a1209510b28826043f6616730439879cc3de60b0b0a98832443f112b398ab68284c4a7216129e9cc332c14092d399d108250a6a73167504a1494e63e46393984b185a72527315f104544c4e613b21638909cc2c24152a1ffd0f9187d74181a1e0d040c820a42ae13c398b31822ca58730b470fa385a6c3b361fc705e38d482407315431fecc250c2ffa3c409becc74f4103927d98b4d8749a77b30a250b128cb8267b3099b0493820ca7bb308010535825ac10e615730fd9877cc3c620931044885584130126d986848784c3c8a0945063248b66149a3cd9843a822fa59b30a2d04194d3663ce60a0a926cc33a43cb138d984b68784c16fa177d0b9a4fd662cea2f5990ac855b26eb309751cd449d663be6157304b54ad6610021e1b0a8d821cc3ce61ef30b39878c42a6216511a2c4856611aa1f55054a8d9662f2a169c932cc27ec17f6169b05cd87f1c2f8e3520962cc558468b3176104c0491667f0217c69c2cc300413c20ae10aa04816610560c649fccc8e6415492f998f79857cc10e61e7304858282c50a123998edc8303a7b332ee905a34b6661a121e1305968eb845d32087304858786c67212e9986848784c1016086b0ff5878241212088d0b648e5842dc5249986848784c139a15cd168c87e2453d2090b0b19821cc10161feb0484833d42dc52d1986848784c3a520cad0f0482e4c42332f2104054f86610020d090535879ac12d608730f39855cc3f66090b0505877cc3c1209090e9487e242b620cc919244dfa63f8e1f4714c04efa62cea326895f4c7ffc19d60c1b12f44f7a63ffe08eb0ff5897a63e7a0ce29cf4c2d742d3929e986848a3a43c2521e98b9d8fba613361dba9774c5a6c2c0d36e9993089ba661521ed89d74c200413021e511174c2a442c613ce98bce857f259d30c910a984d3a654d21f469274c7b142ba538e9864a8550251d309cd0ae68d38241d309fb0efd8bda62d361d9b0fe387d1c40d12b69846a8f58446d316950aa04f5a615a2154096b4c21cc1015356984fd877ec2d361d9b0fe387d1c60813e698f048b9a62de2) (ReplayFast.packedGroup 6 0x39439f0085b925287169b0ead4c50e3f9a0c6c90a1c7fac2c36087305b987ecc12161e0b1921c2424693a1e089e21c244c7c0229749a21c20041016168b05c5824242ab20ac10ef44be0e10021e1b0a8d82c6c10e61e7305b98202c2d160b8b0b3985c2c12121e090aac82b04693a1de89b41ca1442cd926838ff58980c18352a838f0987b343cda0a6b0f35821cc3ce61e1b060d8c20e3dc609e31f81c7a8c5e071dc305c94dc0e7c0230409381c55b4122608fd067e8590a46070c010f708a5e25a070a9b0acd85e6c2d361d9b0fcd82d1c184e1f8714c04d80e3b9a3ea09301c21cc3ce61e6b0f36859b478070bcd0ee68d00e1a121e1304858786c4b4130038684854c412620c910b9487e224ffb15d305c94eff63c261d6b0bb5821cc3ce60a6b0a8d887f24bfb08730f398786c3cd621fd8f36859b45dfb1dcd10a04dbf63cda3ae10b364ebf63f6608730ff54cbf63f6616731e7ec21cc3ce61ef3053582c2c6fc128fd8bc287eba61fb1e6d0b3682f343b9a25a09bbec2934147d277d8fff82e2c11d61e590eac85ba42e792d7d858587e226afb08750f6f495f611661e05042c4a5f610ea1e3e98bec21d4111d217d92d682d1a7cfb1eb30fd282a7c17fe16ff19c64a9f6467a3eb8993ec20046dba15310448826043f6616730439879cc161627f09fdec55b43f8e0c270b4d8766c168e0b8716c08250a7b7b159b16decb1947c0135bd8f52856943f4a29bd9254896143c360b1b043982dcc10163abd8b858c2f2557b1ecd0f3688af614d61e6b0439879cc3f66090b05058c2f610020d0904848782417621fb1184e4ecf610461de8959ec79742d39333d8b9287ce2467b08010684829ac12d608730ab987ecc12161df30a98824c411220c910aa8879443f1215b7057782602587b0d090535825ac2ad608730ab982dcc12161df30515854c419221f890487876144db13ddd85268dc725bbb0c0105528244c174215a11b1682ce43e4a326d0aec4db763be620150ab98831255bb155104568e36245bb0c010ab6859d43aaa17a11c9882f042f2a0b750b4e879743c19375d8ec2826142c1d3b5d85c5823ac565a173d05ac4f57615421d5896aec20742e7a255d8eb5821cc11d5295d8562876c418ca0c090abc85be410f1265d8605829cc3e952a5d8fc482e4c138a3c5d8f128319258bb16e91fce8796415f20878942ec2a94188a222912944fe7612da16e90ebc8567416b13b9d8400834243c260b9312c28786c16360981043982dcc3de6170b1ad6824c25d3b0d0904b6879c4179a0cc905ea85c5410ba1d9d04f14d27610020d090bd8876c4613b09810fb887e227e3b096d185682d626e3b1f97057789b642f96082b0615821cc3ce615730fd98282c3be6311d84848f0a43c113e1d85268745a5c3b16310664879c24c3b0a4d0bc74e8762d361587190ec7f1c7021221d8400825b43ad225ec9a0ec25b43ab21e5905ce877a2603b1e71048448076178215409ff6c244c2fa61dd3060649fb6178616c50ae94afb615720a8e99f6c2ae43a6d23ed84c082ba43cb12ded8498879444a5925ed8400825b42ad21e590e9b487b613060a750b214bbb63f76099b041349bb63ea63aed8b4e895e4184d32ed9b7a878d245db169b054d4f3b62a822ced84c18d8b269db1d9b0f83493b6154a1e830f928290c2dca08c705cd82bea6edb0a750a9a49db63b8a1f529db6c200c78c92b6d8616858a266db169b0ac3883a27adb15d90e9c4b5b62e4a1f489ab6c76441241256d84fd85a6c2b0e1fc71f00883a27cdb33d90ba34b9b63ffe167f0b47859f43bbd2a6d85218c9b618061f529136c2a94122615870ec382e1c2d36099b0ecd856ec3f760c2712dc87d4c3d062e0495d6c5a642d3933ad863d879ec7b5b0c7904824b6b617d215409ad6c29443f1125ad8b4d85eea735b169b059d4a6b63ffe08eb0ff587cf415c52ead84008342412da08a1052887e2412160b0b0439879cc1716176b135c4a2b610e6090a9856cacb47e5920ad90828ecb27e5b0b3d040e4bcb6149a1ff69b96c293416fd272d852682b7a765b2c5904004acb6465a096c9996c28b43e91232d85ac87b743cb12d2d8a8d892a26a5b1dc50bec494b610020d090a98824c411220c910aa88b4026c5b0c010ad082e843e712a2d860082a94122609830b41877643ea61dc512dc85f643b820c189fe6cea342a812fcd8b4d8561a6f9b1f951b5049f3613f63bcd9d908f802579b080105528784c3ffe0d0f0ac785c3c131e0b8f059b8303c2d4e090f058782a3c3a6e1e8f0ec785a3c192e1db910ba8223c14061f8d1b2682d8413021fb30b39821cc3ce608f30f79829ac2a3624a90f36859b4629a3a6915404c5361a1217090b9482a443c61364d840083424551a338d0f36829ac3cd6096b1ec6821cc3ce615730fd98282c3be609810a98824c43e82092905044ce362f4a3c9112544f63610020d090535825ac10e615730fd98242c3be609810fc487c442a613a8d8bc8878d2551b0d090f0985b34661a17cd04e4854c43de61df30439855cc3c36096b125482e4c3f1a2b0d8596859b2661b0801068482a9455ea0873047987bcc10160a6b0a98824c42e220a910fa088fd412120a09064285e942f0a09290b3685e3c2f660b2d14f48bb2414ea0c8f0f878550c2c9a2021161c48fd6154a0c4d052687c3c191e178f04ba87c5418fa17b3177ac54d46deb1543137ac301c75eb099b0ba34abd610020d090fd98242c3c3609810fc4892a43f1a080106848b5d42a62093119f087d04125233758b36828247aeb34d90f354b5d63be6157304b585cb42cd929758fa985a0c3c8521758f87834246d6a23b50fc68c1d410e61ef30535854c41262086d0448832442e522a80983ac20043f661e1b04c0892a411221e6d13ac854c2676b3b210ae348ed610020b6104c087ecc2ce608730f39829ac2a3624a90fc6879b26d6b0aa50f6687734179a0c8f1e9a8283c79aa17b31f0085e3c3f8e0c27052685e142d361d9b19aa827ec170e35810b3a891527a6b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17cb05858546c54b9371b8fc48f17417253b1b8f668f6ac6637096d0f0987b8c13c617c30ee1820743ad6176b0439879cc14d6151b11b0831b274371e1305c58212c10e615730f0d8286c17261ea30f714a06e3d2217510aa04806e154a09190e8c830bc2a4a0b6e9df5c5a0c11652beb8b6d8be843db615db0ecd87e6c170e16271f754a7ae2c4e206898f5c25443f1121eb843a879b27dd7358110344bbae157617bb1eb649bae1536179b0b4d87e6c168e1f871ac08550a69d7096d05c58212c10e615730eb58286c66c6081c9bb5c200412da080b05c58d10c63561e09048482d64103a0aa1056087dac13020b730eb94b9ae1716084b0439855cc3f66326b84858582c61793c6b8b8c8260258d7096d0b0f85c7c4db217cb0415821cc3ce61d6b0fc58306c103a2eab0eac4ceae2f8609e31ed5c7fac2c36087305b987ecc12162bca98d5c25b43fd634431755c77743dc536ab84b68dcac10e6080b0ff58cd8c103a176b0fb5879cc16e63f2a9455c25b43ffe2d5c9055c57cc14613f2b8585875cc6179372b84b687ecc12161d6b185e820743c16336305b98586a4a571fb117524e4ae12da3acb043987ecc12161d6b185e820742c163e5315964c8ae2d060c429115cb68c2ad93c2b8f56825d46196214a9215c32d45395382b84c08ebf413c5302b99e58342240570d0904858792c3f120a2504a8854e257971e0b185e4cf2e12162c211ee5c784c3c360c9b0a9982e4a739717710f044a72e16121ead051a878d418521e2c9b65c20045596096c9d65c7ffc76b92acb8af282f9415de1f9f12a04b32e4a960b089a65c260c167124cb8ec285e142f1d28cb8fca8550261970c010f5685e8462952f4b845a82d8c1165274b8600828d42a6a1dc105aa82ad4116a0bf105d44952e3ae217c904148ddb262971e4d046a4852e3c9a1d549f25ccfb444392e4b848987ab43c6a0a350fc882f4c3c59224b855582eac3aea1e8c9a25c30042ada0815066f8954c65da3bcd04034be2e154a0b470b4d82a6c2db60abb0b038561c3f8e1d271f008a1cc3cca260a98c5c202c2c1608730ab9875ac10963f1c9d45c2a943d5e30f305728799443262d0305a385d1c3e8e169b04cd8766c2db60abb0b038241c2b0e1fc70e938236c3c761dbb0b8387cec3bf63eb3055787c5447e6260a9b05c7e541769260b860082c242ada0913041c830e455261dd90416830b43ea61f4904c182ab415520bb51b6987e542d3a08190aa048fce18020b09048985e443f2215410ab887d24155216a905ba87e54176a0b5504da8a8b42d0608350fa98228c121924f386008dd642f421d549879c2a94155e28fd0f8a821a45d662193168182d1c2e8e1f47046385a6c13361d9b05cd85b6c157609070ac387f1c11b61e3b0edd85c1c3e760afb0b728facc50e60b7517d94a1ce12262a931e69820b43ea52fb3858482a94122617910fc8855c43e9208a50b9287d4c3bb2082d0bec8243411460c189f59c94a46dd12eb3860082a9412ca3e010fe38209c184e0a270b4d8266c3b360b9b0add827ec168e097b0acd829ec13760c791c1985e442a821f9505aa879844a521da105d08583c120a0ab90a97887b43de21dd90ae7878242fb21e190b05833a47ca61e589c19c854c10712833840c830e2606708731e9c480ce43263fd38fa38bf4e3b360c870f2649f4e3f2216289de9c244c3f22162d1e6987d4a7ba734ed05034b74e5ad20cca9ae9c55b412261683064189bb263a70c6105da4874e10723de30aa14bb4e57e22a229b69c2c242ada0aa90b5482ed4147a08b29e69c93b456a6099b0b5d876ec4d8528d38600855b42fca08150ecf8280c2b22157519764ad4e154a0913047d85d1c2dca1f3305214954e1802156d0bf2820543c69215390f6877627ca7157304254b94e14ea0c830b214994e3f222b6c9d29c20e47c0232539d90856ea44a70913054d8566c2d361d9b05a38309c75020a429029c7aec3bb13f938f79877cc10e615730485825ac7652166c91c9c9f64168d3d93859d85cec2d36099b055d876ec3bb217d890c9c280c12ea15429749c34242a621631065c8e88a552709751949c7c5414062ef49e49c7c443f112c9384008242466261f410b184a24e10020d090498854c43e821f110fc4824a42e5233749989c342412121e090ad8824a43f112513868483324152129138af9879ac4fc12113858487d2419a234e29b09c59b4179a28409d09c30043f8217e110988550278270aa5100985a6c2b760b47061c82d9414852013858482a942db61fc70fa48f8042b8a0a43061c8f78e7dd2174696f1c20041a1209090f048c90c3e422e1c90f1c7c8414113ee38684879b42cda09c919f082a441216087304794f38e3cda35630b364d38e16120aa50ab682a6c2db617bb0ac387d246152169d0b9282a0c3e71336384b68784c168617430b714d58e2b9a09cd1a014e58e3cda09cd158682e4a42c715cd14204f98e2ada0b470ba385a6c13361587062385a742fd22c638f9187d7268c71fb30b39821cc3ce60b0b10e44818e2d921f889fd1c2c24154a0913053285c943e4a1f490fa9830b456412da39cd185a726b4716d10bcc87ce27347158705c385a6c3b360b4706138f8043c8526a3863d879ec18f208849951c7ce42da215409e51c26042b6234a3867887e2249470c01058485e443f2215410fa485b442d520bb5053087ce256470b0905528244c2dca24ed0b9287d4c3e92162d0591820ca42471fb30b39821cc3ce60b0b13e14e88e2e520b509511c822469a23d750b364f08e2ada1e430b218f804177a3aec9411c564414060c389011c2c24154a16db16b68cf0a4f87080b05358da0c3cd933c3860082a6c157617bb0aa085764460939c3855d85eec2bb2173890e1c2c24154a0a690b3487d224d871dd9041c4eb0e154a1d5b05ad85a6c17361fc7057d8e50a4987156d04be85a745f9a09469061c56c47e870af104c04bd0e18f61e7b063c83412768709830f9c4ad0e1716084b0439855cc3f66354384858582c6485) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xccb0eb587d2c10963f9d1887820746a9f0add0f6e87fe2729f08010484878242f623f429f27c25b43f660c730eb9821cc14e60b7305c585d2c15961f6b1fce8207416321d59056e87fe27f1f0aa50f308c45c188a08e104874ae3e12da340f0ef682f9c3fce15d705eb8247c10fe0b6d067685bfc2c9a2a8f14eb8f03c119d2a8f868482a943cc2285d0f478c59c108a0b6f04d78ad0c461e1fb30b39821cc3ce6080b05858cc3e482e09089187c7ffc621e173d047582bac10e615731aa14c43e10021d5905ac8746415d209809307c55b4122633e50ff1874cc5e093c0f84a18e71c2a85340f84008342477ee08b10658830dc49521e1b1bfbc21cc101616089dfbcfd5c3cc234f70e8b87fdc17fe25851cfb497de19e208a89cfbc200412c232d698fbc3004167609fb0b6c823543eaa0a6111b44abde1536179b0b4d87e6c3f0e29609a7bc244c2c9a267704f38779c13ae0b770abf8214c53ae258504a18550c7cee39770b4d8aadc765a168e9cbbc2a6c2b0e3a21122c8849a7cef0aa506228f6e42d1d26778400834245f6e1fe10608828442e4e0a670b0b8a75c4952091b05398252c48cd2fb785528244c6e6e1e67052b876dc113e0c5312c28a75c636e0c451edc8343a636f3eb71d968343a7d6f09430aa18aadc2d360a9b1fb34aade1802156d059d827ec2a8e1ed90b6c8dd643eaa155d061e82984590209029b9bcc59c154a096d0f0982114188a2c370bf682d0c2e8608c30ec782ebc3ede3db90fd9831cc10e60a730ba582b2c3af216590ffc4b0de1002096d1254896143c36091b058d821cc14e60b73040585d2c3bd60a8b0b858875c2ad20b6904768f994156d29d785a388bb4674d21d784008f6e43c1e160f116b8582415e232d785b08260245af0801068485fc42f621db104c087e243a42172d04544fd5e40ae1727044b858dc495225850f0d82c6c10e60b73040585c2c64861d9694abc244c3d5a36c704a18550c5cca15c70ee385a6c133615870fe385c1c2d0e206919f2858342fa6092c902bc25b43c262f670bf682d0c2e8608c30b0b8227c2afe176d057682ffc2c9a2b1704058302c10e60a730fd98242c19961f4b104b8db1c12862e650ae385a6c2b0e1fc714c085b3a412f0aa5042287dbc175e08051a4e82de2562f0aa5180b878241212311706228763c175e36e7110b4c45e6d8e094317328571c2f8e169b05cd8561c17f62f58910bc3424154a08450fb78905e3c121db1047887e22602f28290400834243c1209091b738839c3f660873047987bcc75960ac105d7876c43f12092910e4828c410ea25129b73c20043ffe090b0585821cc3ce60b8b04758eb2c2ce6173d05608f574130120e7992182eba7ecf158717134bd9e495224f912c28786c1636087305b987bcc1016170b193387f84154e2e6698b3cdb1c1286366717324b99e64861fa69b33c571c2d3615870fe38c10264cf080106848e69c10220c1105184919e122609430aa18340c2a721da704d387a0c18061ffd15d3cfef43ea533a785a387d1c2d361d9b0ac3877ec424d39a79fe38bf1c7d8e0aa50422831142c9a221d11e38bc444e4e080106008b49c3e2a20e91279855043a82098119218782415e2152e9393c561c2d360b4704a18550c638e2d2799218782412120caf043a8d442624f0cf10f044849e56d20c009f13c5cb43d192e2784a18e8842b8e0bc70be385a6c3b360b9b0fe3830ec19f60bfb17ac8e164625230409fe3c9f1c5f8f0b77192187aba4f8f3ec70b268f71c3b6e23c7992182cba7b8f36c704a18b994743a15c69ce3c300c3ffa35d298e3c200c2ffa35d29f63c7fdc64861fae9b63c9704587237a11cd14ab1e15ba081c9963c59345ff122c78ab687f1c184e169b0ecd82d1c170e26c10aa14831e7d0e0c649fa3c20041a121feb0b0d821cc16e61fb304858782c3f1209090f04856c45cd1294784b68784c1716084b0439855cc3ad61e1b050d82e4c13c61ee30ae18d11e3b46081c9223c784c17261e1b0439877ac3fd61d2304f14de1e2c9a352093c3c5cb418d93b878f718278c3b86258691c3c20742ed61e730a8d8961e13460b929cc3c20741726176b0f398546a7d0f1e330f714ba1e100608329b43c200412da1e13129d8881c17da0b430fa18585c186e176d05768cd8c69d61feb040d8306c16b21d590439829cc3ce61fb30485833cc3d1615ab0af9820ac3cd62b9b1bcd857343d9a09810548822841461220784008342412da31fb0b40822c42d621e01127d8206c14360a730ab987a2c3c5615ab042582d6469f615f504fa829743d9a0b1498fdc20041a1228fb0408830442c0224fb060d879cc415522fb8f0982e4c124a3e049a7dc5f0c767924fb84f185f0c41b528fb84b6880ec66f6087305c587fac3ab21ee30eee8fa6a66f71e130fd98242c3ad61e1b10dd885ec13c62d3b1781485ee1002096d040d8306c14360a730f39855cc19e615ab0af9879ac10960c6d05ac875645b7609810b8c822847636081d0be1829743bea251305184b6ee10021e13056087b043bea1dc310a0486ee10020d0904b68784c2b9a09cd0fc482e4c3c4a2d3b040d8306c14360a730f39855cc1396082b04258319416b21d5904e285ba415d23c6b040e4b4ee3dc61ea31f4d494ee3c2615f7110e82e2c2f161f8b0425821cc14e61e730ab98786c1396082b0f358286c3dc609e30ee18208c70b5203b84008342412da1e1304f282f942ebe0d010fb68836c3fd6081b060d8286c10e60a730f39855cc12161e1b0f45856ac1056084b05ac877a4104615f50b7a85b243cf209cd1b8d4836e3c261ee304f18770c10462e5b0ef482d641716178b0fc5821cc14e61e730f0d8272c10561e6b1c2d4b96e3c26168b0f458262c10e60a730f398786c3f96166b0ae58e16e17261e330b198319418da15cd04e24de6e10020ac10f60857d2573708010684831b413ea16f50b60877a414e21e790fc487ca418c93e9b8684825b43c2609e3198d85f0c3b8608230ae6820743ad6176b0439879cc3d96) (ReplayFast.packedGroup 6 0x1e7305358546c3cda40a10b3653a863c3676a18f3599a82ad43151b3350c79b42cda7aa186848784c165a172d19c85ca8611a60b92a950c2114d88162a1855287f6418721dd905328ed0a99430aa53a50c76e4119d54a18401858b42a6944a18684854c412621f11165f522861a121e1312548c3f2c1431e731696502861a122da10f0957c8649521e6d12548de442cd9572186848784c2a9a1d4d043656c86495229130f3652c863de62d551fc954c8619220bcd0eea50c861a121e130bc4859143c8a09450aa2875142cce1f97062b856dc15de0c1f0b0f8787c2e3e1f1f064487c4c15267e41352082a949b827421054f85eccef0215ef04ba87e34804232cf2610960843fdd4c218b268c73ae8431eb32f2083194520a1d6abc10ccdb413f55821b440888fc14161e7304159fc0418c940218552825b43f660c730eb9821cc14e60b730f7985f2c12961f6b06329790419665f41145587b7419ba1e392d6053706154a096d0fc69f504153e17b30af7825d4e18252c10fd9875cc10e60b730f7982e2c2f961f6b0eac83194103a15192d60c773c13726580a560c5e6c5102285ea960d0504ce820b590eac993043ad60873040585f2ce68164c18400825b4103a171904c082ba43a5d70c1855297d0410e61fb33bc09dd02be830b8b0ba5978029e830a910a985dd0686820b5933a0c7e2c10961e730ab9820ac2c16734186328e1bc447e1feea1a0c5ba43a5d7d418f59831942f96082b0439879cc3ad61f8b060d9b9047e3969418f048242415420ac104c05850611820980a0a0dde0415497e41bd2082fbabc8336b904b65b90612da2c6b062e8278aac83354f04b65990614d670810f355e90610ea5c413520c7a143a5d4a418eec896e2e48308010f7982e2c126208a10eac57106888215eeb620ce47c6d8e094314c08ced45cc94441abc0877cc2ae60c2b0632832cc3d661f8d0b3a9a204154a1fef1c179de063b720a4eabc0c2a942a620931052785c4411220c510edc859d43f1a79810fd9821cc2f960c65065987acccb03386f3f8087fbaf303080104c0854842ca21dcf04c19fa041966371cbf40c3004154a156d04898b40c462a154105a385d1c2d36099b0ffd8581c2b0e1fc70edd82b542b6a1db50bca85a743ffa08191e09830e4155a276cb440c7bcc2be670818439879cc3f660a0b111f5fc06ce021fb304398202c121208710e9759c06447e080b06058282c2c1608730539879cc2ae60ccb05d585fac19e61f4b0f358212c80020b470b4d87fec2c0e7c010b6a9b8043f621d2f0574855e2bc033f9d0e975b8061002096d04c082a442de21531051882eb411420ca10eac85fe42b1a0add05315f00610020bef056a87b3410ea086d0a98824c42a5a08910628826043b6a165104c18773a800309430aa18e71c149d37ff95f58c97c3ab6175b0b4d87e6c2b0e1fc70663881a24bff0aa504b687ffc6b3e233f04f6877b43fce0bd7048f82db419da16ff0b5f884fc457a32df111f85cf410160c0b05058582c10e60a730f39855cc12160bab0bf5833cc2b560beb0af98212c5e222a7f04228311416de1e8f1887826ba54ff0801183f894a43d1e1d5905ac8e6fc13020ae904d74c1fe497e1e8f0eac82d64697e08010b6a8eafc677f39bf04c087b0415d21fb10491877d2737f08010e8c82a84114216a10531824c4175a158c9d5fc20042b9a17ad0a988230415212cbf8aa887e22697f211f0a9f492fe7e7e211f0a9f8864c119d20bf9fef8a5827e7f0b470fa385a6c3b3615870f9d8dba4119d233f84b68784c71be17ed05a18230c2b7e313f991f884fe1a121fb30b39821cc3ce6080b058588d7a647f243f111fc200412121e090fd88b9a2487f0c0b053987d2c175e087105bc4ff7e2d36321c97efc7bc4100937df840089b7c10160c0b0b05821cc14e6157305d5856ac10961d5905ac8de6c130216f10b50826324dbf30bd04848db9c3c1132df847582bac10e6157319354d37e18023e5f05844e37e1a12258512548786c1636087305b98202c2e16255f04bb88d7e12121e09067882ec43f11255f84008342412121e090b788f28a7cbf21c30b9882cc43ea208d118708550264bf0c0105848870c5b52173105988a06c3e91285f854d8566c2d361d9b05a38309c40d1279f85a38b27a773f0c01044a87fa453de0b549ecfc30045af2156c9acfc20041a1208b10aeb830dc743d219f91878841410152e9f8ab68244c2ffa08030b4e82a8c3ea616630ff14b27e128631c70aa14927e1802156d05a387d1c2d361d9b054d8561c3bf608d50faa82254192a169d042a855026a3f094311c08550a723f3eef04894a47e100632c0988fcf24c1301211f8f66821d46006086c9b0fc7bc43c11261f932e82de2743f24a9108c82422643f35ef0ab64887e2ada0a9b0bcd89bac2d361f9b05a38571c3f0e09430b098e7bc142527ef8ab68584c1426396f0efd8766c3e8e35ef84a18550c73df1fdd159e4a7be14c2154098f7c244c71de3eef8ac382e1c2d361d9b05a38571c184e22ef84a18550c2c260a130ee98cb0271df156d10b785a6c3f8e236f05e385f1c3b360b9b0fa382fec48c1236f8b098284c6042396f19828250a72df156d046a8c9bc3ea9216f8ab6827ec2b8e08d50faa8584c1426326f8eae828f42d393c6f8ab68244c3cc6096319904e1be3ffe17751957827fc182e1fd70f7b8747c3abe1f7f1254896143c360b1b043982dcc1016170b1cfb87ffc64861dae9757ca17463ee169b0ac389964424d32af9c178259c3ace165704ab82bbc3dde085f0b2f85d7c15be24a90b268786c1636087305b98202c2e162c2f0587823841a120aa51b178211414de330f0b974d8be622e36c71e788250c2a86087518e38567a585f0aa5142e83114622d382f868482a943c262b8f0b228551418ce1f970adb8307c2c3e171f054f859347f1e31cf06228cb3c121d31cf9b638250c5cca15c70b4d8561c3f8e298105274cb3e154a096d0422821bc3a5e3e4f1ca78202c1816160b0439829cc2ae6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa505b28f80464a617d8ad44c200412da1e13110395c24a8c20b590eac854641232081d0eb587dac10e60b730f85877ac3fd61d7304f18260415d20ac104608748c2da60ad30ee49f042ae1308012684825b28e130aa504c1964243c860b470ba385a6c133617bb0edd874e414ca17d8a684d458416b21d59062e87ba41232382aac84c2a9412ca3e011776874e2a2131d6b04398ddaa82130c01068282c1410c21f98a704c7d2410c20ba8ab04c244ca4121f530ba38200cd413099b2504c301c146972098be18d11aa413351f04895882618ca25850be5820acd81308730f398242c14163242b204c2becd3c20b9b045e8231c593d480984b68784c3ada1ea305c98911c3c36151b058d821cc3ce60b730405859cc75795bf1858482a9414ca1d250419858b43e9143f184b68784c12160b0b0b85821cc3ce60b730ff585dac16361ee304f19c7c617867cf0a8f8c7f149ee161f1843982aac17561d750b465bbc61332093ca778c586ccde20b730f0559bc6624e3f46a378d3344aea263711b8187f1c528670d0a978c2a942f660a7d04095f3c63f865cf185c987a8c10394cf1bf7085ebae9e31fc539c89d644183629a10f3988162d1e31e21050c523c6100e4ad10603543c618020b910b16858a42c42376cb7b8c768c3dc54f71863289614105634d91ca751dc62f362f110fcd87e1cc6e14b71860087e842b420ad8b1b8c55b4157a5d50beb8c300416120b870fc38766c3f361edb0bcd9f9c2f2e30c0105848309c2c4e1d9b0fcd8566c2bb67e718aa082b443e916e71860082c24154a156d048982d1c2e8e08c70b4d8266c17360a9b062d85b6c157616070ac387f1c3b760afb0aa087d243bb23e013fd88320c2d06169d0fa985fa46a597fb1860082a9412266bb10eb2829943b8a1f5337f082ab463a56bb1858482a942ada17d90bf48c2a42d3a0c5505da876a42d5209a90b7287d642cc179b1860082c24154a0983335882d1c2d360a9b0b6d85eec2a821f49056882a64667966b18b2182af478457ab18552902c412ca0b651f0098b443f8e082706138589c1306169b04cd8766c3f3639a30add87eec2b3615db061c9674461521f38a058dccc4dea253510f218550c2d360b8704c182ef42b761d9b1ae987aec94817331860082a942ada091305a385d1c2d36099b054d85b6c157617bb0f7d8581c2b0e1fc705ed876ec2df60c07049397b449ba277d104c1910c418720be90bf48c2a42a82169d108987ce4157a16650f928ef4c3ea61535041989f4c101a0994a218c2c24154a09130532857143b8a1f390fa487d4c15321699055682954176977d18600855b412261dd92b88896e43fb21f5305f485fa42d060aad0aa085a7418aa0bb4a6e8c3004b3a21dd92b8887f6415a22dacace8c300416120aa50b6887b442a821f4905f497442bda30c010552879943aca0839061c8776417d230a904c18ca8a95a3169b04cd85d1cdea162d19f009b544f9a30a270eec82e6c13754cd18ac382e1c3f0e169b0ecd87e6c3ab61edb0bcd9cd42e1a30c270b138766c3f36159b0aed9cd42dea315870fe38f804a6a1575185a38331c2d361f9b054d85b6c2eb6735191818d37aa6a3156d0f218550c17ba5d5185de85a72daa30aa505b28e94aeaa30c010584855b412261ed10b6887d242a821f91061c820643c42169d0f1a952842d6a1f5304598558c2cc60a44bd28c300416120aa50489857143b8a1f490fa99bf84155a48110430895f2e8a31e3d05da551461802156d0ecc82e642a82169d0b018a0cae0a30aa538888244ac0a30b0905528244c2e4a1f250fa485b6c2bb6169b0fcd82d1c2c4e326d0f2152e463b321f38b9c8c25b43c2609e30f7187f0c178615a305d18e61aeb23096d048582c2c10e61e730ff585dac13c61ee30fe182e8c103941918a8c82072fd231ddd040e57a4618660b92b748c22cc3ea54e9184e68f01418d9569185848244c2db61fc7254899f843e914a91848987f1c3a4e1f530f318efaaf92328ad0535572461a1244910f09532461a12090b0645822a43f114491859685cb469c1589193c387e22d12316db3e7085a6c117a279eb048c22cc155a1f48bf88c20043f661e4b04c08246412715711858482a94168e17470b4d8266c2db60abb0edd87d243bb215c5041c574462b8a0c38b688c56ec3b76169b04cd8561c2e8e7f6106418790ad2231d592c3082d62e2231db304d987d4ac2230d090a9482ca43e525d6106365384610160b8b0ff59a84412120b5904bc8278ad4230bf304058c072e423156d048985ff4100626ecbe08c34243ad6176b0439879cc2f960b0b1e105104612261f5305518598c1025481185568f0e2e02335d3111554046161209130f56828a43fa61e2cb7f0c244c2fb61fc705d499f86155a1f52a3f0c2a9413061f250a92957842b7a2c9f05a385a6c2a760abb0bdd821642bb234caaaf0c55b41226169d11158edb4170d69e18fbd82bec2d360b9b0ac38231cfec17ee18eb585dac3ed608730f3982dcc10160b0b0eb98c90ab5c315cd0ee45ab86608209430ac38ed042d361d5b1a6f5f3862db61edb0b4d8766c168e0b873fb0593862ada0a9b0bcd85a6c3f360b470fc385a742b7a17fd0aa15fd862ada2c9f0ade85a729ec30d090f0987ffc18da1d290fc482ec43b620ac90a918319412661dfd13fe5f58615a60c6caeb0c34243c2609ad0ae6827344fca1f88a2b0c34243c260b930fe6878cc2b920c64a8b0c34243c260b8b0bc587e2c109608730539879cc2ae61e1b0635820ac3cd60a1b04f187b8c2b860b930b19878cc18da0c650ae487f32a8c31e131a758e86c1a262946ac30da5041001686190a08784a90c3221d05c587e2c10e61e7304858786c3cd65b20a7d0c76e42d9d77a185398302c3c1167a18ed890e828f430d09047987bcc75d209310b39855443ce62d7ca1d0c987c12117da18b6487f32bb430cf11f135b6863f6209090afa956864e420c0ab2d0c5734176209f4bcd0c29cc18e559a18b098c87c142549a18fd9859cc10e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x169d0ffe8f98aed7308010bda9af64ae7260b91cfb8da44e8726e590be79c3a416761f3b0b4d8766c2f761f470aa79a8e418a209310b18876943c1209090b7894b62c1731fb30b39821cc3ce60a6b05858546cbbb157398f308da44dcb274390be7968e43cde0c99229c8553cfc720cd9059d87cec2d361d9b0bdd87d1cd471453984008300418a215a10498855043b4a1d4110918f9a2fc730801060085f04115e154104c285484424657c90484568e62d0a361eb51cdf0e41306156d052187ce43ffa2bacbe1cc2a9412261f2504c18a9b2e8730cb92774550e677c243a9161c8d4842f6a15c70be385a6c17360abb0bdd822ec3f1a51d935ec99f64414a154eb3ecc79849dd217cf26ec8553ad7b31ef30ef9821cc2ae6090b0f0d825acbbb30a75245087b7a9bb309830600855b41486370516ee85a742a8216990be083362a3b30aa50fd28769419726e590aa785f3c414a1e610f0485dc43de21e6f064c85494675972d99d9082ceaa5b31f4104c058b663b72154ea16cc54c459d208911dce5b3663a32091904925d36612da5e411f8e999243dc61d59346cc3174fd2148d984b685c643b2a1d59056e85632feb30d0904b687ffc15d254190f2c8acb43c32081d0ace823e42ef216a5056285b142bf21f891a018f72c2b1a2939059a87c0acab3096d0f2c87564173a081d056e830142cf21fb8b0acc202c50220a0abf2cc7e348cb208aeb72cc202c141608730f398242c9d4146598400920a442467c5904398202c3c1209090b7895f22f8b3090b0f0d8c90c14161e733b5055166495266a0b22cc56742ef14459840092ba449f2258539cc821cc1016174b0be59066418ca17b112548260412361d190539879644efa0acb0b3c95902e733080106658786c49526209063287f2c10560a730f3987d2c141641990bd887fc413021d190f2c859e42ff1419984008302415e2098105748796413f21578b34cc200412da090b068582c2c10e60a730f398202c1716174b0565859cc3a965419162e8a2ac75961edd056e82ba413020af10604859e4180940998b66820cafe330d090f0987864d03272192d0c876b43f5a43190f2c82e2c49f20873056285b14efd143198400825b42dd20ae9145582b7419ba4e19056285b143cf20a7918159590410e60acb0405829cc18120c731fa153866100225850632826042f960af118195686690524bc9056298822e4330c4d0438920a412126209040582b1410e645c8ba0cd5ba479d9541984b682d643ab2310f0b749d3a2d0330d090f0987f143c324ae90eac82b142d8a0b8b04399dfa612160c4b0f258332c3c361f8904ec82e4c11e21e3905198281287d30b0905528244c2e4a1f25159187d243ea6162d287889f4c132a2ccaa4f4c5ed46e0571e99b6e8bb4aa3d336911044859b283d31ea514de5fba610ea2c9f0f6f5bba63d4a2584a774d732414ea1edeab74c30042f821dc1061c5eba610021e190b2888fb295d324f912c28c43aa5d31ef30ef9821cc2ae61e1b06158bde299d321110ab65d3a63ae60b1905b987dac103978e9841685c8c5d0d68e98f4e8207291d332051f255c3a61802156d0b6c87b642d320a9916545bda610020d090fd98242c623d67698b098284c2c7a39e8adb4c280c18020b09053a9a244593e6169205892b043f2217910fa48f5a4dce165698f3a91bc28ad31ef30ef9821cc2ae61e1b04b5887f2a2d30a0330b4c29d481621f910bc89e6c2dcd324a90f09879b46c06166cb334c30042ada73a90b4d8561c4cb223f90ee385f1c13360b9b0b838751c11761ed91fb0855742a820903051085a545c4148698600880844cb22c3911fc8290c3b8e17c736948266c17360a950f918311c11761f5d1fb08d2a2e75315c7239485c8c2c2543a9b61485744be520a5926d4c2c2412260c69055c823849952094d0fa682b3413ce16d705bb8307c10be087f0abf87d3c3bbe1d853954824fc140621930f8a9a8242e8d72a9843a87e346d2236fd193e8b0f414a23dd8a654cc59c3bde50a90b4d8561c5c4e58a9846382e6c14760afb1894542a610761f7b1894502a611aa16953bc457ca6d652168f063487d3cb25225290eef51ca62ada0b3b0aa38b612d65363293114894a43bde3166b194cc59c1a1e0c692c948593ada53156d1d1085a742f8e0c3d05cd822ec2db159298ab6882942c260a1321148561c2d360b3b05a385b643db2154304a1830f417d20a0306818b2042a4235e4b914c752c11963904b114c343c62cd4229990f8d3a46dd15c2984398f00ad8530a9b0bcd85a6c3f360b470ae387e1c5a71582985359b0243cd548298f5285694495225850f0d82c6c10e60b7304059df262e163242abe4c5ec4130167c98552876e4d8817bc984008242441861e08a5e4c20048b92087305f98202c171617cb04848796418ca1e790560879c28b930d0904858552c19961f8904788e6e43f722b4328f8829e43cb16ec99c2c9e9229d9346c904b5855cc3be65cc8a364d8b2410ea240524505ab262bba0b94a564c79b42cda1dcd168c58b26121608730f799732610ea3bd4b664d3d2410160c0b0439829cc3c3615ab0f8d834243c260b2d0b9682e4c3f1224e905d887b543be94f498684824243c120bb117c851d2612d648a0bda4c8af443d55b498b269ad26154a09130b3a8755413f615fb0efd82fec2d36099b0ecd82e6c3f8e17070ea387d1c2f8e6e490bb2876e42c2617230fa98240c64556e4984898550c12863fed19c0599262ed60c1b32245e926e8924a4938248d37a949316db0f6d8576c2d361d9b0fcd82d1c170e16271b815d1262b362dbd178859126bc8209e2a224c566c5b7a2d02ac24c7ffc2c726389049c5c1263ab6175b0b4d87e6c15361fc706638f804d5c17789860087d547eb21f9514005ee261802342105845ae261802156d0bf287f9416a963898b1285c0a8713096d0f09875ac3c365cf0a6c4c784c3f6616730439879cc2f96086b053587fac2a3609e30f718570c2f860b9322b0858cc18d976898edc87cdaad13) (ReplayFast.packedGroup 6 0x4995a8ca820fc9d295195855285ecc18ee1e9f24d29ba566dba311ca74ac200412da6d150b8087bb418ee5a95868494c542cea47711294954542cee4c851674824c4de2a5f651b7e879cc14d60b2b0b5587eac10e60b950eba8242c60061f89049485a32de2b0d092ab287b343cda0a6b04398242c3f1209290504821c4156d5315953e859dc2e6e097525609b052da2b65153af25345612ea7515a56095456d82a5e14b28ad60542cea477112949f854d82a43b9372c8c474130a0caebf0ac753cbc2b7821164f82d1c2e8e1f470b4d8266c3b3615870f1d87cec64c21ed9310acee7c55520a19064a82d52d82b219305a387d1c2d361d9b0ac387cec7d655815840083424990a2ce91dea824c42a62089104c08548414a21f8938b2854b41802167523b8894a42a823be90ac385a6c16760b470f6c88c5417d21f8ebaf2c20041a126ee526428b3a41262153104488260414a21f890485821cc14d636fcb772d0ee42a6217110aa799b96a5ca1edea372d23c42a697ae58fa5829cc10356ae58eb58f3f42ed572e5853a9eac2a5cb0a7505019eac285cb0b8b140887e2ab9cb158f3672c56e4159d4ce58aba8c97ae9cb09850bd755396130a15aeb272c26142d5d44e584008782412121fb12472c26043e4222e8a872c79b42cda09cd0ae697242becb0b0b0f3595a829ecb1e6d0b3687cb4e6c967658b398e40493417b6585ce875e2b6cb0c993ce29cc9296cb2fa12b485cd96115a29e8a9b2c244c2b0e0b870b4d8766c168e0c271ec08550aaacb080b0505821cc3ce61e1b0f35892a479c57165848585c2c10e60b73053582c6c4952166ca732d10442d3976658b4c82a0c19b239ad17755e9963cda21232c145a996130a16850a975c99616762f690f9d58996154a09130f3692b242d9a32e1061987d4c2e460c030ee2820cab0cb09130fa9820b4ac1170658ae382f1cc0cb169b0ecd87f1c3e8e5208b7d2c59b4b852080abbd2c5b74103957a584c2822bacf4b0b8b2dd287e2af74b4ce91b8156e9610e61e7304858786c3cd648a0b1d2c2a943e4a1e833d52576963f860bc321c45369616421608bad2c7ecc2ce608730f39829ac1616151b2450526962f0a0a3eb8d2cbf34167551a58ff58306c2c3608730f3982dcc12161e6b0f059829450a250a4bd52ccf0c5f420a42b552c261451f94aa5855282f1459b152a584008342417161f8b0425821cc3ce615730485879ac2c165721305294294121208b1142854296814a166cb052c79b4814b57210f59824dc7cf96f258b6887b44f711772584b687b8c2dc633630ace8748ab64b082d04018ddb2964b15850e975cc96154a0a4d0bc28dc7419720a4f0ee785494bf0a69250b6c9e8944a52167522245a4962ada0913059d87cec2d361d9b0bdd8561c148e1f470b4e8a60415065825351c5e8962ada091325e285a6c153617bb0ac38291c2d3a0a830f9c980942db21f3b0ecd87d1c5302582585218300c3e6a1f530ab1824f2c04b0c0104898d8b42a8217c1066c87cec3b361f4705218300c3ea6156317a152f1618020a5b059d85b6419b217c10bf087684cb8a1d9b043d8b3b2cb8b0a7b0abd8f6b2f38b1fc7061385a6c3b360b3b0acd85b644a5215eebf62c30042ada1f6332b49a314d5f21fc704138309c2d36099b0ecd82cec12f6159b053d82e1c2db20cd90be08550418f21da10b828258ca1f2169cb462d7d149ff25885278292d14bf0a78450aef57d165ff232c70ec68577c9689574584058282c10e61e730f0d879acdcd14b45840083424988a08b1065882ac42bae0c3705048202c18160a0b0439829cc3ce61e1b0fa5879ac4952166d0f36959149ff24f052fc29e114f88956458f0987f1c2d360b3b066c82cb419d20b930acb8274c15a61f78be22d3fe49e0a5f850aa753116db0a4ff9278297e14c08a78458b268a174445231ef04ba999a490d16045a9c285a6c2b0e40f8afc2c2a94122617e90ffe833643e761d9b0fa38290c1306168313b68f64aa70b0b3b066c85fa42a9d7d8596498b78c13016d85860082a942ada1fc704138309c658e169b04cd8766c14b60b3b05a3825ec14f60b870b6c8336418f270050be085f843b42170504828258c2a4a169d0aae85fa42a863ea5053a92012990b1ef30ef9821cc2ae6090b0f0d91d22b10b1d8d0b098571c2f8e169b05cd8561c117616d9142e903e29e0b156d398285b64167608bb0b4d82e6c2b0e17c7307c5cc16c60a169b208258c161802156d054d831ec3cf615870b4e8258ca5e217c705cd822ec19b217c10aa087684c20b0c790b82504161802156d0489858ec167615c70f1383364102617c104b18798c2d3a1f530ec382e1c2f0e1f8704cd8766c17361f9b04bd87b6c2cf6179b0aa087684e9f148058b6794012e00b1f9f1e78540162ece0c7705ef87b7c2f9e6bd91dea53fe618020aa5048985c8c3e461f530f3182c945e86169b052d858ec16761f7b0b6c8336450ba17c1050c987e42a8217e11640911243a62225305ec85b92c3f30c010ab685e843b421f0504bd875ec13360b9b0ec38791c67ca3640b57cd33e42db20b3b045d85a6c173615870be38de1c2bdd4cf9942e857bae9f30b090552831e4143209050601877143a4a332d0419543e62fd20a4eb07cce4e4102540f9863b87a7c2ece15ef041f82f7c2bbe1d570434950e43b1a65693cbc52de63d4a15a50bd287e94495225850f0d82c6c10e60b730405995e62e16255ea2bcc2d0413017979b23c82a6c3d36169b04cd8296c16760b470fdd927a4ccf21e611cfb982e452c1667986008da44dcb243b92d1c879bc8ee274390aa785f3c74026a39064c8568419b217c10bf0591e6ed725fb9043a87b7cb6d2154ea43cc2a94193215250e9c581e62ffa2c62a03cc7984ff7336e90aa757ee6d7726fb99cfb93ee63f6616730439879cc14d60b0b0a8d95162d7733691372c968e43cde65b90aa750ee63de61df30439855cc12161e1b04b599a82cb730c010ab68a6043e8e1d9b0f9d8dba4fc720cd905d0826647426))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53f505cf85934b25a452d0acf87c54b9ea375912798a17472621e4f0edc8280cd8826d110ab295ba2fe5b0d09055290cb4173e164d224687e24121608730405968e43c9e0a6f0edc94a82c65b16750f4f50cb61a12448d0fc48242c10e66c0cba96c2a942f72558cb296c5ee4b819452d843a8db7459d1592d855285ee4eb19492d855287acccb1a0b9f17509a8b2fc5b1e130f0d8961c6d954e2d868487e24b922090b04399e8b610d60a6b18a15a8b69b9a153d0f4f859f4161e0d0933e69384410e6090b3a16d12343f11542d843a8db74c2b234d0bc16c784c3b620ac504848202c14161e0b0439879cc16e61e1b04158586c418e0b92b3e6c784c2e5e1db104848202c3c16087305b98786c2c3609e30f7182f0c4b0d4dcd8f0987a7c2cea744937c6821d42b3e1f15224699d34e59a1e090405821cc2a960bab0f0d89b84131a087904d182e4c3d8a172f2566c2f0ccf4172cdbba68242410160c0b05058782c10e60a730f3982dcc17561e1b0635820ac3cd6161b2fa6822346d9616e305e185cbabe9b0c6d054685f348ac1774d8ed885cbaae9b0ad11b0559d361a121f8904858342c1616170b0439829cc3ce60b73040585d2c2f96086b053587facd4220bcb0bd58752c16361e090bb883004b4720a6f043c91634161e4e113ec6831b4151a16cd0fe685a8c134608e30b6288bec3af20c65051c833a43c9e17c505019fe34f0422193194982d1c2f22169b0aa089a8c3f2a0ba105aa5fe367c027cd12b445be361a1236dd30ac9e6d4f06a15310484878243ce60cc91a8887fcc3ce271653ec6d7244111a0bc30b71536363e7a09e2bac6d70343d3d558daf0682a92cb1b53f53346516364a52698cbcc6c21d4990a0930b4c6c2a943f0a55151f0087f1c184e169b0ecd82cec170e1ed91ecf8c982cd1b0d09224687e2412160d0b0439829cc13560a6b0bd59d234493229e904d182a32e91b16f506368770cb921448d86788c49c2e5a2ee104055223610020d090f0987e24c2220c6506629ac3418da1729168c828c42da60a91066085bd2d61b08010f098244c2d9a09cd05c9830cc3ea6080304198270c921a0a5104c09b6846f36690d848a8e4aa921b0801051896fd413020cc136d05f8363f6a4f64af06d083412ca0b65047282b947c023ac306138589c3b361f9b0acd8576c70b24ce4a106d2b04e9ea37feae06dd124dd916c0d84058242410e2172eaa06c25b43c261fb30b39875cc10e61e7305b987fac2a361f6b2f208278c3dc617c30ee1973c2afeb17c3040e59fd612da08990f6e8baaab7eb1f71168c878245ad24c90a9fac2ec42b9a09092ad087bd2bbeb4ec90fc75b7d610020d0904408320410220c1105f38585c3a2e16a70f598238414621ef30af9821cc3ce61d6b226a5dbd63f6a1d512590824c28deb34632c3a5ebd665fa615930da5abd6f9ea0912a57ac29342d3d72f58600855b42a82328525b85f3d63d062ba6ae7ac2a94f0421765383a5d3d6154a17b925608e16289eb3eeb04a187a0ca6c968f584cd8311a91eb0c010ab68244c493e4175174f90dd43aaa0c95044a855042d3a15a105d08320c2b6a093d0bea8778c2cc62204a1bac30042ada09130bca879543f2a169d1c98877042f8232ed0fae822d4196a0b230ef19ba4282eb0c01048987c54f1d21d55127988b743ea617951c9885a0c445617c1303c5c9d690ea087f0abf911d42d1d7c75b57290b94f06a79b50f39906d2a8eb0aa50edc87d3a88eb1d850fc6961d66d226159374a521d63f1a6074b83ac27ec5f9a2658b03ad8ed419660ab30b5987acc3d4a15a50bd296ed49942386f12ff56ed6154a53b50edc85b3c6d2153b59c3788cfac76b0aa530ac90f54bbaa55b50bd99fad2eb6b68350684556d6dd2a1d851fcc516d62f2a15b4bcdac2c2c7fc159b585c387b6464c236e9310a546d6140621ecb0dac5e14dd2941b585c29d362fd6b0b0904899cad4168a08c5044f877bc12ea6394bd5ac5a6c3b361587255ac7d1c407172b5853a94ad62ada0913385a8330c15860c3f245a87d1c3b360bc7374a85e14190a08130bff522d643261eceb85ac30042ada73350bb4823a417ee0a7721dc854c42e225b350f9b51cd6167660650f9d56cd614061fd91ef18864ae66b0c010ab69a4d42fca0a5f046f954d2da6b1d55269ac27ecc0ca1dfaaa9ad0ee42a6217111a25964d61406094eb49ac2c2412266235346a948d43e9a0acd0ef3855fc9f2a6e950bc299654190a1d850bbf82afcb72a164d2f94548d699aa6fd4b11ada3543ece785536ea9e1543e1e7e592a1ac7a14115d6435b60a87d3a886b15850f575e0d63fd62811060d5a0d63de61df30439855cc1216096b0f368858c2cd96fd5a3ea99f54dd2a098504d759f56d1aa50d4a3eadb75487aa2c9f383282d1c2d3615870fe39f75287ab70d50f475f7569baa5dd592659ba52dbab70d50ec753756feaa378721dc824c42a6270d53d6a8323ad3ab0aa520ea981443e727a510b725075616120aa50424823242b8a3c1305488ac8c8dab1d41060c5eb56100250e50535859ac10e60a730485833cc51262bcd12898878a99ab6e9504c287e9aa9ab17a3326ac208c2dc544d58fc58306ce9b158d5af208da1ad1ab6e9504c28765ae1ab1d85374a5435614b260d5a8aa94d54feab0c85374a57d561802156d0f8a82d542f2a1f95155485a742a8209210bfe87fd43eb9535585848244c9d2a0b450ba2823142cea63950bf79321412620c5121ca936542fde3bd505e75455612da1e1305a185d0c113e176d05769b154f8aa0bff0b3a96952f4ab164d21d4569568ee2252918f7859342b7e223f04c282ebaf8ab3de914088afa2d8ab0aa506428311417fe0baf10a185b8af0ab0aa505ef87a7cbf2a0c850fc2831dc3cde394f045757e563bde1ddf24ca53e562a62171123ca99e5614061f4ea3cac550c4dea0934adcac2a6cc9c2169b064182d1c12856395a1dc90e562a6217110b278280c43a54d9584c185ce442fa0942b2cac7bcc3be608730ab9825ac79c5) (ReplayFast.packedGroup 6 0x5e8306598259416ca08e50bd9856cc7c020a3f0fe38209c184e169b04cd8766c2b760b470fdd825ec138e0a7b0aa78280cd706153d2f20887b45ca61d6b0fb585f3cc5a27f8d043982dcc2e220ce90457831e43de60b8b0eb9828c43cb27ae90b0c8758c1a0a1e6eb5c1d64f4920617cf04c185e34f3060b590eac833a42c320c390f9c87e442f227970bcc1d4584a8c15983b0b693bc4823a1d6b04f1821cc1716691cbf41d5ba42a815e8385529a4f43ec61eb33d3e9b80c198a1d650aa78280c2b8a1dc504579120c3f8e169b05a38f03c3c86153d04c19240c2f9d448385848784c12261fff0fa98f10c1866168305a385a6c2db617bb0f7d8581c3e920aad228185f3c92065e41059e875ac2ed67c110439879cc2dd6171b0a8d877f4172665038be689fb28a07156d0f689c40ce8a21f38a481c5e34b5117103860087b443e726fe105da8218414a96e038aa78280cd67a77fd0a9e91cf4b27a09df325e82d1c2e8e1f470b4d8266c3b360a9b0bdd8561c3a4e1dbb060382decccfa156d373e8260ceaa21f390b0c85f743ab224c30f4e85e34a8c177fd860082c24154a156d3a248b27c168e17470fa385a6c13361d9b0a9d85eec2b0e1fc70e9382f6c3c761dbb060382decccfa1f65373e828e4130675510f9c85864c6fa5e412c9e8756413be08af05c58212c10e6157304858786c143644fd0fa487e44185a26531bb6830e4144255bca27ec30041a12156d0489878a43f120ac5127c91df43ea66fe10556821842c0a08b30b1e821628efb1e130469820b4172679ad0f198270c15c5637d860082c243ad60b6b0439829cc3de60b8b0b798796419d20c3934bec5c443f221791051887d242a821e290a9082d42dcfb17cf0bc696a24ca3a5e40b33ecddf4e5ba08aebd3ec342416120aa50be2829943cca154f05019acf4cb7a2c9f05a385d1c2d36099b055d87f1c17b61e3b0edd8301cd77a1dd9041c87e443e921e293dee82e2c49f20873048587e24158a08aeb5dec2a942ada091304c187c94c0a21f530fc895284a1e20c392adec5d74183165bd85528244c2a7a593d04ef91cf4c97a0b470ba385a6c13360abb05ed878ec3b760c070493972f43bb209830f92981443ea61f91132995284101a4aa4ae5ec55b410723c850bc885974183164bd8ab68790c7886098305ee820b44986165d0451820cc3c4e15270b4d82e6c15760bbb0eec8f2128e7b156d0fe398cf4144d6b3d8ab685b6c13b64a49319ec5a6c173615bb05a3826ec3c86098305ee877644986165d1e42564f6109a3686b49ec28fcd122154f05019b444847a7e3d85c58212c10e615730fd98242c2c16623ca31ec7f1c184e169b0ecd82d1c170e4ce91e07588f63f1a255ea11ec2a9493ba0b470ba387d1c2d36099b0ecd82a6c157617bb0ac387f1c3a4e1e3b060382decd3ba1f650b3285594108a1e6f045791274fbb97bdd8552874942e4a1e6f0be7877643c3224d91e425f7763bb2715d041c8f2143ad617910674821cc18321e9d1d655a776bdba08aea4eec2a94781e1e430ade93b743b8a35d2af6ec7e3496f272dca76ec54f499d20b5905c38e68c19d21d9b04c18814c790972dd95a19fb84c1ba0a3f32048553c154a0a03282e879bc81ba535d04c1854942dca1e430ae28771496c960ddaf209047281bb0aa50be79e5742a7a5e41164f828fc168e6d110b4d9c57414ca15c50ee295a42a6bb0aa50f3287594d4ba17cf3cae854f4bc822c9f051f9b444e2b9795d84b682d643ab216e920c85c57612da0b470ba385a6c13360abb0f1d87764790a0839067485e44565a68e9060c5a976130639a30f2182d1c2e8e169b04cd82a6c19b616db0bdd8581c3b7624a32a2887ce4675a16d10f68877c2a0bb08010552825b4a832153d2f2092924e8922c9f3436828fc168e174732049b4442d36099b0a9d85eec2c0e1fc70e938236c17b61e3b0b7d8301c124e5a390405821cc3f66731d0be78260ce53a1e650eb28928c18720ce9159687964103a1d190f4e91b541301729d85529f27414ca3fa321f45f27616120aa50b72857143e921ed13d2887ce2893b0801060082c24130675510f9c858643cb20ce90574830e43f2217910fa4855043c521521043082604dfc208d310a25cc763f8a7f18a98ec34243fd6161b043982dcc3f66090b0f05914743c11651dbf70822ba8a3b08f13de487e22b23b1fb538f45a47612da0b590eac83174a2125faca08ec25b43c2621433f7087b8c13c61fc305e1820743bba1ea317c182e4a943b0a5932b482a94c7da0c85062287e14147e1e6f045787acc42867ee139c895354ffd9681d843a9d694990a7a6526b69be94729d7fed84b685e8cb4721ef10b718202c3f860873040e82aac175616dd0eba89b82a7db17a30b7158fb6af4a4b790684973b42a7a3849337687b7c9dda08af10a195db43dc609e30b849769410460bc304398b464f4596eed84058e72a9ddb0cb90aa7945a42f9d66ed8f09821d4eb4a4c851341935b42cda1e6d256487b8c2c6632e0ae76d13b43dbe4ced843a9d3b6eb4a4c853276d35b46df944ed8b6a829d4593e4735256082d1c3e8e169b0ecd8561c2cb66b6d0aa753db610e6154b043c55db61a1209e321f882f0cf05a1f88b5b6c3004cdca0a0330b48dba43f221dc10bf085684dce14d6d8400859ac3cd63e19115e829cc3ce671650bf98282cfb09516dafd687562c2db096d0f0993bc413c61ee30ed18268c103a15c305c98786c2a360b1b0439879cc16e6080b0b39995e2f8db17b532369d6942cea546cba36dcb647401546d863b961d2c8db586d0b3b825d418ed586d997e961d2d0db32fd30ac9fad2e0db08730f39829ac1616151b2f9057eb612da09e3346c87b8aef5b2a83198d55eb62b323260b3d6c200412da1ee504f28579417ca1fed0eb38255c10ee1eef0fcf8217c2cbe1e5f0baf87d7c1a0269acbcd6c200c7cda0c42b4d6c2a94925a0adf0bd996ab449521e1b058d821cc16e6080b0b85824241a12774d3a1656ab6154a632d0f4f831f4fe5a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2d0fa9829943e920aad0f6896ecc176a179505b15e3ce1802697d05845a3ce18020aa504899edcc3ea65b250ee287e442f22715d17d98550413066f2525c85edce18020b09055285a0c164a7573154987e442f221f490aa082ab4ae9975738584825b42ada0bf5061687d24155a5bb30ab185a743d3a1f5d040e833a456596e738f0d8546c163608730f3982dcc101616733be45a9ce18020b0905528244c53ae22dd12799608c2a8217950be082f043b820a0d197696c94185a0ab5065a822d43ea61f4904528273c5e965bb3315095ba43c0a1d6505d45eece149a4e22add9c22cc47260942a5d9c59d4875173b384008342460061f89053682944620a0a6aa6d9cc0ac141d75b3ae99966cc3fc20aa70fc69d3b2b3671f8d3a595a6ce1802156d1e07918f4168e17470b4d8266c3ff6160704838561c3d8e08db0b838311c15aa0b751307884e42d3a17950eaa856d42d2a15a11c985d2ce10020d092c598204418226a12ac59c2a94eb4a67a526429f4cc188a285d3c228829447f24e950ac382e1c1972169b0ecd82cec3c4e0c271d0098994116e58290ae75f4ce7c9664ecae99c20041a121e130458832c418121f8d37495e4ce3d8a1dc8ac99c8294740271a511fc5c4ce12da59a3052c859f4d06609670b2b82bbc3f3e165f0baf87db42dda0adf13968567c2f0a0875134187ffc6dfa0a6b0f35821cc3ce60ceb0f9e8278c2e5e0bc33f165a0ce1a121e1325b198b4c128a154506338599c3f2e0a9f05f7821d4149a178537698798412c239f70fd9831cc10e60a730be587fac3b160acb136c832e4149e1dcf28e9821bcd5a61f190f7885fe2a3a70aa50fc28326461025f8532f15bb4e6e3a0cb90ee79cb4c10de46d3ad1c85e8c5ba62fdeb569c2e8cac821ee2b969c2a943f0a5b64b169c25b43c2679530ebe85df42b260be70aeb82db419da16ff0a9f829342f0a0875068487ffc135e6d5304398202c3e560a6b047587faca642166d0f9e85cb43dc61f89044682c2c3c127d538f39859cc73ed6d53868487ecc121639f72c148d84cf4c979538400834243c2658530aa685d343dce0ad70b8982dfc52fa1e3f1b9695c842f0a0a6b0b35879ac10e60a730f3987ecc11561eeb05058e7dc3c12545304488b9a2a8a7096d0fff8775479d215d4ac29d9e4c190a1da50bc2824dc17fe1d171e6c822fc162e1f8d35b18e7dcca29679384b68784cf3260b430ba18585c186e176d057682ffc2e7e29ad043a8293410e633630fd98e7dca34979938400834243c2676930458832c42eae56c30b04821d4dd27080b12fe8282aed27080106849604c3fc2081106088745c11ce3e1d043a9f24ac52716e30ace87b8af9270c01058482a942cea4a4923b8894a4b4261e31065c8269c3b4e3c0f35f19b68c13060b470ba387d942aca1f850b4d8266c10ce1ffb0b038561c10b60bdb0f7885e8c15aa71130a9687ad43b6a41130fca8aaa42caa1ed10bfa855046ada1f48b889c59b414d6087311255044e18020b090f5a876d43f2a1ed10aa087d2412e21d910b145684e8ad21e12b509c58c43de615f30ef9821cc3ce615730505825ac3c121e6d0b3687734111a1f0d28f15604ef3c61f8d26768339c117e0aa50b3a91dc44a520caf3b9193bc4fdc27fed04b787e143a9e6be39e0782d1c3e8e169b0ecd8ba1287c76e5910918db749ada7a6518938b6642cd965e398409a49464c179e38fc69078ab3c72ac704f15a78e12da1d6b3bd29478e15561d7512a05078e12da1e1304b08e7dc3f660c730b39825cc10e60a730f39855cc2e9608eb0ff5874ac2f56151b05a587aac3aea6b63045f97d943f6a40e305c98268c165a1ee305469838e2dba0b94a071c25b43ffe0caf05e185b142dc609e3056e85e8c3e7a08793db25ad8e10ea75a4a5b1c200412da1e130fff8229c2e2e15b70ebb823dc2bee0901047687bb43fee2f2d0b3b85e1410ea268330919518c6dfa5f650535859ac3ce608730539824ac19d6172b0f0d822ac2e2a1f3d066a8278c3dc609a305c99318e3b9a0cd304ea5518e1a121e130fff8fae414d6166b0f35821cc14e61e7304858786c2fe61e2b0455833ac2e2a1f3d04f187b8c13460b9305e18773419a62e9d05ea85824192234a2b6d1d11244a5229d704a18550c3ffa0c03357a5668e1002096d12659c08cfc467aa30ab4875a4114e2f2d0b3b874dc97860875047094a92f5476aa30bdf9988ad54777c32551da28c4c3a317d0b538325c111e1d8f0bc79d694990a39f726b6982942cda4ac916cc5a28ee24673232b619428e11c26c22b051c25b43c2609a30ed182e4c2b86081cbb91d85b43ad6176b0fb5821cc3ce60b7304059a48ae6470ab904709448c79b222d9043a85cfc9a4742c32cc1979042ed61f6b0f3982dccd2470b0b0eb9988f2e2473e1d2ae15448e3f1a7622b091c202cb74a0a0abf11d9f0c161d5e2384b69c7c43c254e23bf7098372ec470ab936fa9888acc471ee70f3f82a3c57da0b7f14be8dcb490465720b111d8564d045422384fd8bf346ad15c238505988f2d84708010684822c4186e0937048482ae48585582392b687552d04732fd2eea5208e11c27ac2b811c319c2b6e090f054f82fbc10ea08e1055c8f772ef87153f2be1c21d4a78567c384b38595c4e5a5bc3847082ae4cf594bc3847082ae43cb153c385f38575c3d1e16ff05269970adb870c67048782384cd8555c3855c9b7d2cb8708e12ce15170e3ffe17850eff5670e15727af4b4e1c55b4137a087d0b4e5470e3c261e6d19b0859b2fd871dbd042185e0c3f060cbd111555b0e149a0936b361c243c15724320bd61d4a9414d61e6b0439879cc3ad60c1b20da50b0e1016160b0f058c62c10e6157305b9875ac1096161b2f20945b2d1870a4d3d7a5230e3ffe1fdeb861c30043c761dbb041c85f6418420c18b7a1c5b6c3db615db0b4d8766c3f360b4705c38a7aad687099f05ab830fc3bbe454332a187b7afa870a51044882602da870875197e98564990a311cb2a1c21d4fcb14543855285b5414ea) (ReplayFast.packedGroup 6 0x213f0484855042e220c0b0a90829cc13021773297554aee18021613055187c5449e63fccb65dc2a942ada0913381d82274193a0cc305618254c2a2e1e370bff85ecc187e0c7d3a1d876342c9a7ee115a1876fc10e222bd109f9a2043d9e090904058302c10e60a7305798242c19160bab04f587d2c10020aa52c1d950b4fc1a0b470ba387d1c3e7e169b04cd8766c14060a9b0b6d876ec178e08130ab282114e2ba08ef051c87bc4feb278f304c0830e43a3224d8ba1dc7f8c178e1d9b0fa387e34b0771ecf10c99b50c3e7d703b858482a9412266b5b0fa682334199a0acd0ef38275c3eee0a5f0bbf85ecc3bbe0c7d0b3a87e343e9e15d1060095b6c2c9a0abf232c9a20410ea093f10c98280cb72a0b4723ca85a6c2e2217910b03828c42a820c510fca826d2adb70c013c6d82afc10e209092ab2821d4127e2193050182d1c493e47950b4d877042c0e39310fca85684136978db855285dd4875208450eb79a074127e1f1537ad8cc1443256f5b86008dd6449e6393105e087704141a3dd30b1a5ad6e154a565b1f0085ecc3f8e0c27040785b7c162e169b0ecd858ec13f60b4705c3828fcfd8616750fc69fb84568676231e6c8273c1406554b10f69fe32acb708010684825b4df36153d0fc69fb8456860b590eac85ba415d2081d0b8c826043f6616730439879cc10160b0b0484878243b621e790fc4854a4c4117f9b85018a8b444556f9b8600855b48916431b0bb487da411d20b810420829dc3f1a6e733e3687cdccb36164d0abb91964f6d64e9b0f3b5966e8cb2599b043a879dab3374e9b0abb9266e43265b350fa3856443b36165b0efd82f846eb14e9b8684821c4d102090904058302c10e60a7304858222c3e6e0a032d9a91c242e220cb731758c7ac1461549b8f669edacf4c9449b868491164cd3208250fc4876c496361e5905c585e2c3f16084b0439829cc3ce615730aa587d2c1056160b14ae52c6e15f20bf90abc899741811431b860082c248c361e410f08834443f1a7ee115a187d9c9236691b8bda961b292376d430673895b4593e0b470ba385a6c133615870f1d9552cb66a15a6a30dc300416125b6b04a087ac413621d810fc08312416ae1f8d3f708ad0cdce6476b0b6a825d44ada465926758335c10e222bd04848202c18160a0b0439829cc3ce61fb304858322c2a96177306798222c3e9615ab0f7587c6c2be6082b0f4b8280c43260b470ba385a6c133615870fe3878ec3b7609273bf9820041a12554b061c85c44146262eb244687e242e5a0a510636826043eea52eb857485702c5d70ac52d7050bae2ada08d50faa822546cb14ceb85528593452ae1f151bac855943d2e21930ba387d1c13361d9b0f1d876ec2e0e165b0f0682f843e460c19141151daeda861f56bdb5dd62c3c255b6b8600855b48cd617e50ff2830542f020c410f0e9c5ac3b3e099f2cb596d242f3e1ecd3da4565ae3b1a0c4d35a485e7ae2d716d504cf825d4129e7e6b94698864c3e8e1d9b0b2d877ec17c26b88a335d772c3a6a526b0fc6961b410ea1d4ea935c2a942daa0a752dca9a244e0ca422335a19d4b4593e1f8d05a385d1cfdc22b43373985a6c13361607048387a1c2b0e1fc70f1d8301c2e0e0c470b638249caa967dab0b268de1c53ae156520ba5f6ae169e0871115e8242410160c0b2ab2821cc14e61fb304858322c18961e4b0aa582eac13d61f4b0f15856ac13b2782b2c5587e3ce63a795d043c90aac15d2392b0b1185de28557080104b6826042ca209193f8883374b09164ab8ab685ff410064e64ac55c2a9412da156d0f098244c1306432b0f7e85ff41006169d0fa9823742cc60c330f9296ecc103a0b930a968588c2d8a4e90a195c300416121ead2c9585504c74a20230b6887e5410923a40ac95c200412da156d0ea083254130216f1251582d542f2a169d0f4e87d74103a0b1504e19236481421df4a515c30041a120b0904aa877042a6a16cd0636854b42e5a0bb50fc487b4441c1782b840083004493e2e9f29e58313ce63a1ef13fac87e3c130209830a9085504192a1dc10f1a9608c2f2a0ab523f08e70aa7970aa504228284c78de1612aee5c300416120aa50ab68244ca916444932459062c92966f4312b68280c43260b470ba38231c2d36099b05cd854ec157617bb0ac387f1c3a4e1e3b0edd8311c15f61f8d3f708ad0caa965b4b0ab28759414ca1dc50ae287d4c3e921683055692044f93a5bb30b4e87764112a1fd90fae85e442bc615410fca9608ab6970c010ab69f774187209830fc885e44c0a215412af98d68c3f2a3e40aaa5c300412da156d06748acb4c016081ca4a5d862c781e0b470b4d87fec2c0e1e87056a87e34dce608750b1f821c4457a090904058302c10e60a7304858322c3e961eeb0f8d8342412da1e130fff9be2c18da0b2d0b9682e4c3f1216c50511893a411f21f9d0efe5be2e1a121e130f56826b42b9a09cd0fc482e4c3c5261110678830cc992216ad0628825443b6a09830fe75d62e10e222bd0f668242418da080b04398242cd9920a2310a05862e3f1a586ca0c5c2a942c9a67c90ab282114e516568b8600895b4140637590f8a893ccda227e82b945d088cb81a3c0f205487d1c3b360bc734d95322e189a22bd27b25522e2cea648b8e9a9ad0a8917080f0b6f854dc162e15d1051f859d41802156d0fc69fb84568676231e6c821d43f6a2beb12b692b04593e0b470ba387d1c2d36099b0ecd85f6c157617bb0b038241c2b0e1ec70fe38749c11b61e3b0edd8301c2e0e0c4705bd9b9cc139e0a0322f982efc457a087104848202c18160a0b0439829cc3ce60af304858322c2a961f4b0f7587c6c2be677f338ae828e4f1e60c3906748e4acc0171e9d0b4e830642f2a0c950be082d52efe70d0905528784c12261fff066287714c4121f5330888b17418667df38fc4877f453d20b930511893a2abe70c013a0c9c5728be71f1505ba9a9cc16120aa504898280cd1e60a450677968e4e63a080b0505824bc10e61e7304c182bcc2be678f30a9a96c945f16))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b210a98824c45bda15510f288f634ded20873362b912843a5a7164b62bc20041a12098123d08fb8c3d926ee8bc2bc5ed43bde1f6705ab85d9c3aae1e9f061f8577c107e6d97043a82ae43dbe1d8504709a4f2f72f16db0f6d8576c2d361d9b0fcd82d1c170e16273dd25765e1406154eb6cbd8b6415494d978684825b43c260913063685734139a1f8905c99844418661f530fe385a6c168e0c4306818d74c2a661e9d0fd182072f52f156d059d9ead43e754a978684972443f120951149c50a5e168e47350b4d8561c80f14c97859d87cec2d361d9b0ac38dfa2f12f57ad0b4e5625e7fb25350b44bc92a4bec94897a3b89af8ae12f080b0505821cc3ce61e1b0f35892a472c54f178fd0826d2ee2f1e9f0ef7831dc2bde4a1cbd8bc2cec3e7608bb0b4d8766c173615870fa385f1cb3415d17b3b4855b2da2f1673305099d92ea2f1ecd1674822443cda7c9139d95645e3ffe37790bc7859f43bfd51178bd295b9ac22f70751cd45045e18020b3b04fd885bc3db216d9046a87d543f0e1e2105308b842d42f09130eaa827ec3bf60bfb210bc5a6c3b360b9b0fe387d1c2f8e22eeaa0bc3004d1e208d4a20bc765c3f4e0aa5380b82ee46eb970178fc68dd74165e7fe6a00bd1dc44a517fe7ba24894a4aa2a0caf35b1821d4b02967e7bd2a82afa8fcf164d14ab5ef9e154a0c4518f78887c4a5173e7ae73876baa7cf1e1b058d821cc16e6080b0b85988f29bcf3759060087c5449e6201d0f065e79e12da1fff066e85c0a93cf5e910fa95c79e3eaa08d50fca8e3a283cf15cd06365fb9e154a1fff04fb85ecc101d76e784ba92b02adcf16b30f5285694a7697ae784f8822a2b5cf154b066587ee42ff172e7863e829daa5cf0c75059f58b9e158a1f88a173dc30c199d7ce78edc8273ab9cf0aa504b68784c3ffe76670ea182d0c2e861f43048b858dc17ee08df057f85db415da09ff30b39c59c17fe17b3041f92d9c3b1a164d32b3856fa96cf0aa50fc68ad0ccace15bf0b67876e4aace1f6f042292ecaaacf219f2d1c5959e3ffe213f1bef8cb7c2e796967b29682a9292cf176521115c59e149a214319b15859e2a7a083f063e82ffc149a21430f715d99e3ffe7bb32683857fc142e083704fb82c7c16be167f047f877fc3fbe1f8d2fd35b19e10020d090f0d8546c163608730f3982dcc3de616730b85824c459d215313ea187e22bf4f08010552825b42ada1fff3f708ad0cdce60acf348d9ea9c2a7a16bd0bde9e57416b254190eac85a742c5e16e9057485dbc2c321d870bc382074108a152504cd82e6c2e32097b0b3d8260418f21fb30482821ccddd97aa7855287ffca04e096505b28239419ca70510ed987f1c104e0c270b1385a6c13361d9b0fcd856ec13f60ac70ae387eec12f6159b053d82e1c2bb60c7936a182cfcb0da4e270fda8593417c609bf043888af49e8e213f3440824242c5e080b0605821cc14e60af304858322c2a9617730fa587bac3e3678f3296385dbca8a20d04a713c30042ada1fff2c3687ed485d678270eaa87c54192a089504df855042d3a0aa327a38568417420c130b1787f743e7178278600855b43f2a17952e8385502a04f08010684825b43ffe586d043a87ed4167e774704df821c4457a090904058302c141608730539879cc3f661f7304858322c2a961dcb05d585dcc3e961eeb0f8d820ac9e8e52c7043c92b1c2dd20ae9040e826043b2a17190b789236413421729059688bea958f096d2bfd82d62a58f080106849c31c2d4a0ac50b6287e24680608f126488774414a2098105749a4342b8170c786848784c3ffe6209162e98444184a7df2a7a3db01cf2b97747860082a943ffe17750b2687c54d48e58470bb285ae477c270750b178755411aa731d0fca85e542ede154117fc82f04b48e15c70ee385a6c1336153b063d879ec120e15870b83831e482120b751e3787832b48f360504895a91e154a17c50b3298824e0ea0ac50b62875549c5a159518939123410161d75043982aaab08f0c0105528244c3ffe74870bb7821145ff23be1383a8755411aa1f950bca855042f2217c131439c61c3aca55870ac385a6c2b7615c72b748284c3c062a04aac3c55b4a796169d0ee38580c13361dbb061c5c61e154a09130b72877143ea61e6305098571c2d3616db0a9d85eec18f61e7b0e93831e482121d833e4e58a1e3ef60cfb0b4d8766c2b0e0bc729e55d21e890e5418aa43c30b43f221534a243c25b48cb25a390f7887ed4101608730fd98242c2a560aab05d5875d4b60e16dd118782e542dd23504ad83c3424891a098d0fc48318c158a230f0b749126aba0f169d0b0195ba29a0f0aa5277d833942eca09b90edc9241c2cea154ea483c553c3e6e410704a79f81a820f0c7d04e75f81e3d9e0ccf04e787e34fdc22b430b2787d3c3f1e1e970ad3977d4edea795d0ea79b01c169e164d33fd5b01e12da087104848202c181655650439829cce63a1fb306258792c2a9609eb0fa58276410f242ab057495feec8b2392ab3fdc30042ada3be1383a902a43e2a24f30eaa855042f2a17c10ee091964e63a0c4f17fc927eca796169d0ee39a3d4c0f149fb84898561c2d3608070ae396c94540a0a12b77dc5f1c14254efb858482a941226627b05a2823143cce0a570bdb827bc2a3e0c9f0b2985a7c2f661def063e859d4acf617ef35bd8207c189a2e6b3f708593c43260a0305a385d1c3e8e169b04cd8766c2b0e1e3b0edd877ecaa9617d8b5bdc2a942eea164d21d48211418de156d28bd830742ffa1f230aa182d1c3e8e169b0ecd87b1c178e17630ff1545ee3f1a4659398e82f3c2c9e231505018ebd4e185567b855287e34dce6549b040f8593487520845340e831bac4f70aa50ab68244cd9760b1d0b8e87c7411fa0cfd057e85bf43aa608170beb828743f261eff0bd985f7c18fa0a4305a385d1c3e8e169b04cd8766c15360c070b4385b1c3bf60bc70b3a936ec3f1a0875232c536ee3a7e1f8d040083004154a0ccf386185594a576164d0f5f8a72ca0220871050a832548f2a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75170a98587be154a1fff052c82ae43b0a7e3d109f8cb7cd102223f0b9e8202c181661592c8e8756416b208730539821d42c320af30679854fce9420801058482a945e227b97164f99024168e17470b4d8266c19b6153b0bdd87f1c3a4e1e3b04938233c140609af188782ba416de0981042285484123208a1100d8ceb4185e78f30518877c419521ea904c19a752a2df08010fff85e943f4a22bd3f1e884fc65be6881111f85cf410160c0b0439829cc12160bab0bf5833cc2b560beb108f859d42a7e486f0f479c9d43ab20b590bd68cefa90df0aa5062282ee48ee22a7ea037c2004154a096d0b3a9dabc13ca1de505f28759c12ae1f6d26d782c3c17727daf0bd287e94cf597dafacd78567c958255aea6d7c2ae43b0a67acaad7c2a94161e0c4512949bbdab35f1e130fff821d43d9a36fd2fb28a2842cd61e730539876ac78c176afa5bc96abc190a1da504c29105ab55f0d09058482a942ada1e13048987ab45cd622bd109f94394447e087504058302c141608730539879cc12160c8b0ee5875ac3c360c9b044587a2c139615ab04159693ce85e6e3725e7879243eae0a97164f9c194188a0b470ba385a6c133616070f438561c3f8e0c070b4385b1c124e1d973255821c48a9e0c6d26cb827342b9a5f770bc982e4c3f120c5104a885ab43c4a099706328260c198a0bb5246785e544641742f868482964b9ce602f0b8485cb4c2220c6d0632827341389602f86848784c3f1215cd05d89363c165a0b930f62831943b921f11201b9bda2979f0c01058482a94dc6e69cf0f08834443d4e0ce70ad396cd4188a0a0321879b4444b7169cf85529193c111e782125608b27ce0ca0b470ba385a6c13361607048387a1c2b0e0a470fe38749c180e17070b438311c2d8e09273067859942aca48f50b0785f8c10e248cf05018303a919f454f0636902649b2d60cf8400830041a1209130f568583c10e264ab22a7831b49b2e15cd2fbb85e4c3f120c510528825443c520981050785ab43a8209831b05855028a9f0d090f0987ab4f542172d059687e24172608c931758234c144617110f16877d4142a376ca327c2a94188a4a4ead27c20c42fa244f6a527d093ce8922529244b8753a849f47713e27c94a4aa295c4f8f338295c3dde091f044f92de4a09e784f855283214188a0d0f055c930daa09f0aa53dc78343c15721d850b27961b43b7208750bf7962a443257b8f855282964177250a9294785a6c457a0a9b2872894a410ea5076a6c7d2de418da0a6b0f35821cc3ce61fb304859708a931f1e6123bb85ed4c51e1e67052b87bbc123e1f8d3347823841a1d668f85528311417724e370b2698fdc103d728f8fdc83012a51f0985059758a3e18020b0905529b83ce01e1eb104d88255c17ae1637062487e3417a21fd104708e7dc152e1fb30639859cc188a0bb90439829cc3ce647e70f85829ac15160b0b0a8d913dc19ad630f85d885822861f156d231e8f03c2fd20b470ba387d1c2d36099b0ecd8561c2d8e0bc727325c43e10020b210bf885c34130217410f7a5b83e3ace1fe7048b87e34154a0bd10fe88238473ee1ea70fd9831cc2ce60c4505dc821cc14e61e7318f787c2c14d60a8b05858546c2c9a44f70b735c03e154a57f7043a82384f96e164d0647858fc188a4db6abfbc2a94171a59f7064283114108a7df731fb82384161d63f785e887f44aded7df784b6857b43d1e0b6f04d78f6e43de208711bfb87ecab3ef0aa5043a82f443fa208e1377b95bdc2a7e4db70f475bbde154a159f26db82c3aadef096d0f098e7dc3f660c730b39821cc14e61e730f85829ac15160b0b0a8d913dc168617430fa19f9da89ef0d090f09892a4beee0c6d0b9682cb43f120b9305d89e4cabeef577706845bdde3de21608a7bbc2cec5f9a7264abbbc573469465d60a3bbd15dc3ace09570f779f5da96ef164d0552859d481524967383a5f5de154a1675047082c3c188a0bb9244b8793a8aef096d0f0999edc168617430fa18245c2c6e1f8d3f3bc3424154a08e11cfb8763c3f660c730b3983114177208730539879cc135617ab0585976843f1265a10adf85934976554778400821b453d20cf10454858243a424578b83bdad8c73ed507785528799c14ae0d0f0bf78593c188a0975157b9b052cf6f60b738db94edc11c273b705c69b6dae76f72b7055254ede3b1a08e136db8247cbb6f6d171cfb5b6deeb6e39f6a6dbc2ee4ea2975b785529b45c3fce0bd70f47854fc188a0bb9268a5c6de11c239f70fd9859cc10e61e73053582c2c2a361675355b876342c9a16bf2a2c5aade154a7cb7395bc295c1a1e0c4505dc922daf96f0aa5325b85d94188a0c8f301b8223ac96f0aa518f782ee4191e61170447522de3cce17ef04ba938dac16f096d0f099f8dc3afa177d06769dcde1a1209611cfb87e343f660c730b39825cc10e60a730f39855cc3e560a6b0e95832ac2f560b0b0f5594c843f122add0b96833c4172a086d0b4687b343ae97e379cfb87e34eb496e3790bc82a929c6f156d3d8b970dc3db21dc70be38829413360b9b0f1d82feca82e175d046a5f0de493e2192ae1bd045c5f9a27eea61bc2a94108a0c6f0597910deecce1ea50ad291162d06f0ab929eb989eae06f0c4d1ade9e992c06f78211bac500ded9b2341cbfebc5a6c13360b4704138dc0aefaf0c4d3ad28e7dca7ae1ecd0626879b4eb4a4c8526b654f5e156616b30f52856943f4a52e9216c5375eda2e39f71ade9322acbaf1f8d05529d55ca9ae1e6128eb82ee43e1d51d7861f8755c3bde1ddf1bbc820fc3e1e0b570552831143ece15df216b85ed455ee08753f7490a5c3dbd42d78f4f85d9c2bde0c7705ef9bee2e9af151b344b5535e154a6f5704b38759c2cae09570fcf8217c2cbe175f0faf82c3c17727716b7abc2a943bde0c3f05ab87d9c3bbe0c7705ef857bc2bbe17670eab820fc3e1e0bb9250e5755e19725cc8b6abc7a543d221634baabc296417be15ef0eef831dcf0ae1def0f4f87d9c2bbe17670eab820fcdb2e08e1055c950d4d686) (ReplayFast.packedGroup 6 0x1f5f04bf833fc2c3a1f8d0b3aa8904154a08750f9fb2904190a0c4505c785ebc157208e15520d20a4b9cdca41840982f1c3b361f470f67a4906154a1db910c968906154acf810f9fb01043fc615c70ee382f1c2f8e169b04cd8766c17360a9b0f1d85c1c3e8e08bb05fdb0e043b7e6d172ab28e7dc6d22a04105c783114177225290f6c8864ca82da041855c9c3538083164d0edfb4a04da2e39f73a72888fbdf031d851edc888fb9f030aa526429d695d7021fe3040985934190a0c450edf82e3c2f5e1ecd1edc9c0dbd7030aa505e38766c3e8e39f72eab878bc3d9e16b9118a68e0611c26836e1c0c25d49bcd83818600894a43db216d9054c8b6b3db0308010684a22042d0208b1065882ac42d621e8904c48562410ae15d7061b8780416021f090b4487e343c2616754940a6a0410eaf28104058302c3f6a08730539854ac17561e1b0f15856ad0d020b2d04d682e4d5502e68184fa87bd418460b14c340c25b43d1a6ac90b4676a0610ea1756cd40fca05a502aa81846b85934cf921696f940c5824130a1596e940dc25c3c259281855283214188a0845064b82e5c2c12080b06058282c10e60a730f3982bcc19961e1b0679857cc737224a9047082ae531025d3327a06620610ea1fb5054882d45ba018881840083424154a92010ff08204418221d8905c485c9c14ce0be70b0b87e35c60216a7062282ee42ceaa701129491124134da701957bbcc057602087545806ec063c621ef304398786c49525a134580d545411cdf301865c8269c3b4e4c971d0078c06154a1d856680b9404108a08676e80c238415720a311c28968e39a0317b504ba8238411ce0ab95900828c3ca0308e1055282ae414621ef30af9877cc10e61e730ab98786c1416096b1254824254c0208750473bf8043b7209a6ff00cb27ce0ca0b470b4d8561c3f8e37870573821c42f4db6018f09854b4165a72a1254869806154a1e130f36859b4165a0b9304e68269c15ce1db91e07859346d8db2018f798b554b425920186848784c837e154d0ea682d343b2615e70f6b875dc143e1f9f0bdf879fc15121713064982a943f1a7fff0f3082384151e0c4505dcac0042f6a57210535bc006420a39f6d800cabddc00255150f1f7800673ee08750fd98a904ae417fff8552825b4a0fe17b534b38a5f4b1fe0c850bb2859942aca0c4504229e08495822c9f383282a3c57da156f0b5782d1c2e8e1ef12d1c85a6c1336080b06058582c2c0e09070ac38291c3f8e1d270b838311c2d8e09270439829cc2ae648f505d5875ac2b56084b0b2685a343d1a5419065f8577410e2081d0ace827d2b1ff0aa53272943fce1ff1db90ba7543fefefe4ac13e2782a3afeff1fb5055c821d452fa2c9f383282d1c2d3615870fe38de1c197e66413440831b43d4a15a5343f821cc3f66154b0665854ac17561d6b0bf5888fc1816160b0539855cc19e61f4b0ad582fac10967c7f0ab787bc43d1a168d0b518318c10260b9504e187464cab209f4be3fc200419f20879370087ec413ea1ef5048a87b042af20922b43fc202c121208710b57541fe10020aa52b90829ac3cd6096b0439879cc2ae61fb30505877ccb472156f0422956fc151e1d850f04824242de209810fa08afb42a6155bf855282ee4c9ca6641065f8593450ba7845196388294b48d41bfa55f859142cce0c5705529b70c188a0bb90b3a8293c88922529244b52afe1002096d381f87a042ad21d6905538225c3b6e08f70afb85c0411da1eed379f8798411c20aa50e9b8311417721675244b85cdade7f0aa5209f874dc188a0bb90fc692cfc2cee0975212752cfe1a12087530918da44b4725a951b7e87adc3b4a0cb905358c49c121208b704398326412161f8905d89fb1412ed413f852c876143f1a0d0925e182ae41716178b0fc58212c90c208730539879cc2ae6087504858786c3dd60beb0f8d820ac3cd6160b125487824624e0909103193d82e07f498f23ef540fe10ea6c673cc693214495251eeb7efc30043f2a16550aa085e442a6947df8fc685744823e6ddf0eb38255c3dde0b9f26d782c3c50ba4b76b6efc300416120aa522af822e43f4a1da5065c82ae4e6be42df05208784412220d1105a48245c2dce1ea70ad382e9c44da164d06228b0e4cf9221930bda9d6cc19cd42df8b3a92d7ca9be0a57040f9e13cf4a954df860082c24154a7f1f05529dd7c57ca0c8f222485934c45215652b458c5f4b366088ebbafc2a94188a7be70b2682d3c105e444932f752d7e113e591eb9afc2a943fce0bd7048f85afc119e0c2f0f4785934188a285d2c995157e154a096d292f87f9c17ae091f05b6833b42d7e164d0b3a9597c3d1e0bb916175597e3b0a7e3d2d2f99f24119d5a5f85528211416de556704d75497ebd3e0a590ec29867c88be1675055293e84adce5ce705d75117e154a46f50bda97e7c14ae081f3c278593c2c9a1db921d457e7e154a679f0edc92de4b9ce084eb3cfd5b9cb9ce586d043a8765c154a4d9f0ab2832bc109e0aaf256085934ad154d9fa2cf858fce892164d26d45167e593e706505a385a6c2b0e1fc71bc382abac33f091725bc9739c3f4d5e9f858482a94e53e0b490b7387a9c2c9a0c4505dc859d4d88215a6b94fc2a94f13e0a57044f8207cf09e0d0f25bc859341772701f0bda90ea2f13f1675060082c24154a591f371b9445cce3e7f1f8f58826c418920cd7054b831148fcd671f85529747c191e164d3114832142aca586d18be92b04ad160c0eae8fc2a94188a7be7380f8593410ea40173a8a858fab23f0aa50b1b856fc3b1e164d05dc9ef9a823f0aa504b68784c2eea5c4f3ff782fb4168617430fa18230c2d2609170b1b85db415da1675300f9507c3b1e0bb9288b9907aa83f1d8532b35907e154a1d8f06229c07c10ea424f0b9f5c07ec2b232fd306a5807e134a1da5189f5ffbe12da1e132037857b43fce0bd705b6833b41626089328b7859d4154a61ef0f4783114177279ef065c8233c185e2f1132f7d325c4a523a00bcf7d093c2a7e08753ada824c4a3df))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95118ebc9eb9413c5a51184079fb9df9c272e766f06e4479c220aa5065987acc3d4a15a50bd287e94101e2585053b831f5bc22cde10422826dd11c216b6ef08c59342aee3db920f46b8462ed68410e708c761509c216b6fb08c7f0c1786d61184b68784c3b462386d308c342411a609cd1e21831b43dfa172d127487e2354231fff5e0887f7b142324e92c487c8462c2a16f4d908c7ffdf7c20c16c908c784c3fd625fd060d708465dfa1e6cc108c2ae4765a7c74de08ebc84147ddc118aa58332ce51dec118f09ae044172609a30596831b5a8230a6b0f35821cc3ce61d6b4208c306cbc821ee2dc08c786c2a3608730f3987fac2ed6afe12f209bdc360230801068482204190208110608bef843ec61eb36bf0bdf8577c216a6d7f0c25b42ed657f533247df8610eac7e10bb375f870fc216a70bb3af7858fc3424f047361f86170adbe0fdf0ebc843a2dbbe185c29c48bb7c30ab90f1887bcc2be61df30439879cc2ae61d6b0f0d8306ccc92096b2f20bf786a3861ee2def0c21d4b4261e310b1887985e601cde18fb1acb843f1abee172f08329d05c1e5e1c170830042ada09690bb487da411d21f1705db821dc2eee0af705fb82e0410820cd9043482cdc14eef6e15770879db7dc30913059d87cec842e08bad770c238410eaad60c770cf6e4c479f6e1c37083364166e1d854970855dc93361f36c370c7cec11761d9b05cd9bbec12261f4706138250c523e1542d970c59d414ee82e0c970c2384157235bd2e7385adb05c30c6957907f386154a0c85062282114166e09b754a085adb19c31fff57908305c3fae1ef70eaf82d7c3f1ac0e0c270c2ae411c27666dc70c2a942b72e0e0cc70c2a943d7270e8d470c31ec3cf66104c470c7a942b4a1fa512c28f6e488b1e0e1937485b6341c3a0a10ab670387c2c28b610bdab3d841172df21052c876154ec1cf618fffa1d849186f6610ac7876141572a7618fffaa9043b5d8761855287ffc190a0c450ac7876bcdce624a9583062d869186936171b0ab5846ef19361d6b0b7c83c6c30aa50fff8da455ac2158f06228a17444528d615cb06b5863b0a0ab9237a635863ffe158705c385a6c3b3615c706139691c2ede6e592d1c6e5863ffe80a10ed785a6c130a1fc7237a8de1c197217c743a0858bbc2c30aa50fff87985acc21fdf04708e7dcd6c6158f059f8311418eaf6618f3e888a45d5dd661855285d9473ee08e10fff9ad8c3fbe5917059f831d4c22dea618fff826fc189af861045cb0984da2e39f76f90876148de9c261c230a098673ee0bd10fe887ecc18e616730439829cc3ce61f0b053582a2c1616151b227b69186457a2e6b5250611871942df20fc30c2a943ffed0610642831142b1e1daf04708d6f560c30ab92e73741863ffeb3a155d08563c6ef248c363d085ed4822e169b0ac3ade843ffe0875217582cfb6f430bfb0bfd82e6c3f3617c75f9071e863ffe5565368b8e7dc3b5e9ba18438826141211aba18ec282385e9418ba1915e8b9adc941b3a18f30a76842a7a37790ec28d6f4457a2e6b28f482ae549419da18fffa32842b1e096d0fff87f7c4a520a9b0acd85e6c2d361d9b0fcd8571c184e1f8705098584ca79616a304e185dbc3b5e6a652d1c87bc410e26e731ade88af4a1ca080b06059a074fc1a087305398242c19160ccb04f58222c3e961e2b0ad59693da54216a5056285b14140a4a972e488f72c13ba1f02e950c20041a12096d3104823e4104a0c250fc48a7a4c5d61df504608297416298ca18ec2bd2866b7a22bd173582ae5c94346f55250c84fddf02080b06058282c10e60a730f398242c19161dcb0f0d8222c3d1609cb04159d0bb41431ebd0fde85a7301430b3b0ae3a9d037e430cbb53a077c86154a1fff2e727bc86f2660b92d790c3004154a156d0bd9b7f043dca17e50ff2820542ace0b670f2b8555c3f6e16ef04f78317c14be095f0aaf8237c19be17810620874754c42c0216e90859d4133ddd218552aa4842e1e0a7d0622ad484d42e099eda90c76349f72099f0b2685e7caaca39f71b48888fc3b4a503f295a8767b52430a596b10a7884190a1f2f04cfab8843aaa1dfb0ecd87d1c2a86a3812c9a8767b3c43099f350bab8862c9a1d8d0bcf9b45caacaef80eb10c31f4133d96218fd99c1b42ce5a6218bda82a94133e0c7d481085c3c188a0bb9350b876342c9a08750ecf9c1949a6a6b890f308253c16120aa50489a490414060b470ba38d12c2d36099b0fc885b6c3d8e0c070b4387d245c960a3514e58204c2d9a17930bb187cbc3a4a09853739ad8049b1d9021852c82a950042c0218edc8253b0043087504a79f9ac3b3ddfc18552855b4122680c1058e855f411fa0cfd057e85bf43aa617e7040b8775c2fae0cf70f0f8797c3f7e0aff050e824743f260a534ee085d942aca0c450bef831f41486174704cd90b9b3b83adc1063e85f7b5b838ec10ec6830043d5afec10bda821d4188617df0e9f82d1c2e8e164d0b4d8266c153616070f438301c2d0e29cb0b2a832542b6a1eb50aa082b442d59fec18bef859343d7ed281368b8e7dca9ca223ec760c2a944a0a0a4305a385d1c3e8e169b04cd8766c153617bb0f638301c2d8e1dfb05e38284c2c2694c10f30b33042fbe252956608263c3a7e1d85055c94f5cb9ce15aed660c25d5a981ccc18bda821d42fbe1d3f6a60d4aec199d94c18befae3042f6a08750faa8df343a7db8c1f460874fc6eb20aa2f460c7e34d6c6612326428e7dcbaae36910bb1828bd4082487904c760306cbae0c7d44a08253413ce1de70b6b8275c16ee0c1f042f821fc2afe1d7f5da069d063db25d170b6c61d06173608bb38746ed078a8254750b3a99f9c189ab3411cfb98fdcda2db341a5bcb7505aa82252956a088af4a1ca08752dca824fbba83d541157bb35055a8309850f5773506457a50e5043a990d4127dd5418b478761415725ce70f5771506154a0c850622821142d1e1d6f0f57aa506157208e1221b625062ada091376c08750c19860ac30b618785c2a2e0a370f1b877dc3e3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93ee4b8c200412daec7104f2857943bca0be50b2f85d7c3eda16ed64e887d8c3d661e9f0b3e89cb4154adc717d3887e1414dee671ba6b87bc43ce61fab13707e9c63ffe178566988567c4d0636fd0535859ac3cd608730539879cc11560ceb0f9e8278cfc5a4c630f09771c63cc23cf0ce38c56142e5dec718fc6ab1c76c62a871065985acc3d661ea50ad285e943f4a8d9144e8aa8444b0a167d0b3a8e7dca769a8718552b2ec51b2289d15790aa8442cfa8fb104ba895b5be6225297f1887e1419de5f65372c9f54cb4718fb1845f9d694c24636fd0535821cc1216d5d14bc861ec63f8e0c270b4d8766c1676159b05c3a63839763080104b687d8d4b6215690eb482da411ee0901047687bb418ee28895918825d5be6225290bc297d943ce616cb41689a6343d6da5b184b68784d49621d7d0bbe82db419da0bdf7218859f42a7e097512b6afcc42f0a0c01058482a942adadcb10b5f8dd643e2a0b553a24b3ac69492fe3122c685e543f2a1f650472859942a822c9f05a385d1c2d36099b066d85f6c2b0e085b06038311c5552169d2faa85ff417221f5d0fa482fd44e95dcb1dae887ffd69621fb30439823ac3fd64d8cda58c7ffc73ee51a5196f93633496384b10b6abc3430963c7314058b9cc4190af0b0cc58c5dd5d1631ead5458cb27d91631f4717e98927be163a0b171986c2c69ada166d0f3685cb45b31a0b1b3b2955951a6180b18f3085e153e61bf319294b7cc67b7a76e6cf98e5cc4424636dd26b6859b43cda249921f1822bb2e633d91129479cc7ca62db316398c59f4c6e2a23116de82e1bb663cd3151188f8043f8e0c270b4d8766c1676159b05c39fee3c66343b92fb29b9643ce616731cfb935b4624e166d16cc879b39a6309754098634c673ee30bd115e9c59449321e6cf298c7b7c2cfa178544988f805926267652ab28e7dd37420caee498d9e4c2c7d89318fe38309c2d361d9b059d8566c170e36e90ea7604c64adafe31ba24954547c021fc7061385a6c3b36163b059d966d36c63096d0f0985fb4168617430bb682bb59b221f630f598f7a410e61fb30bc28e7dca34a3362d918c59dc4d06612333d2bbb434463083f063b92875d86239f6de18ff78413c5dc318f71bd84413c5ec318fd9859cc10e61e73053582c2cad41d4318ff5882b4f069e431855285b5540620c850bb28239410ea0c6905efbc0c414b253c2c418d088c8151f0318f47859f4149aebd1316985afb40630c690bc6aff4414b257c2dfe8c2a943d1e0bb90bc282f7c2cfa087575e885afd37a2c7d173e8c94a47b7a62d2e3e8d8b4c19723e0106179d1b4119d9bd1bb9b9ebd3d7a308010fff87b3451421e6d0f0a829ac3cd622bd0439879cc3f660a0b06758306c13021f3d04f182c8415ea1608fae8c278d6ba3082304d7757462f0a0985355287ffc3b5e16b757907e7475e42169edce8ebc84126dd9d1843aa934333a3ab11281f7a746765a503ed4e8c7ffd6721c9d1d79082b7b13a31fff04b487bdd5e421ff6c8e8c200412da1e810ab4875a4114e0901047687bb5dda336fd62489d35c14d6166b0f39821cc14e608cb0495833ac2e5608ab5168a4b4555a20ab6f568c8d7c1a11aad18f098208c2dc61d7904d1a2c43a5a33b870f0964b462b0a0ab6f168c76e42e6da2d18bc292f0d79a182d18f7885e8c1809bcd18f0987ffc3e7a171504f187b8c13460b930ee68334c13aa5463066a69347f1a20ca70f8baa543f1a31fff78688305c3fae75a530918dbf48b86f790f868e7d443fc21f273ad29848c6dfa0a6b04398242d2f2215850fd367d46154aff91052c82ee548a2d7510f0baa543aea3eb510b939d694c24636fd0535821cc121697910ac28765bd6a3cb510bf3aa54396a3fd510ab39d694c24636fd0535821cc121697910ac287cbbfaa3b55104f39d694c24636fd0535821cc121644354bc86d54732a20a673ad29848c6dfa0a6b04398242d2f221585059766547a2a2176754a8dd694c24636fd053585e156f21d1518b3ea484477fa5a137f288561451f9fe51cd288dbf5892274d70535859ac3ce60873053985aac3f560ceb048585cac115685910eba874d419aa9a90cd28c20041a120aa50408830442c22ec510573a894411ca62d2d128c59d4e8921e31065c8269c3b4e9d9141c07b14612da1ecd0f36859ac14e608ab0f75857542c2abb90d228c20041a1208b1065885ac41602fd910f098582410160a0b2ba2821cc3ce6152b05d58786c3cd6c21143407fe47cf22178557c88325c11c25d32d7c8dd694c24636fd7bc8c29ad6f2308730485a5e46e0ee623cf3c8c20041a1208110608a1f842d4dbb91840e825b43c621da563889514c15ba1dc30b716ce46176e1d1f579082a7bc7230c010fff8590596220a16fec8c56142b2dbd91a224ae3853b230b3b1de69325b5b23af2105bf736475e420bfec6c8ebc842dfdf5918fbb859fdab23af210bbf65646154aaf2105dc85e3b8b230b9d0af46164610ea77d6fcc8c300415360a470aa0856641279a99198418784b93230c59056c626469c463db90fd9859cc3ae608730f3982dcc3fd6151b0fb5979054d219e918f0982c2c2e161e7305b9ab844cc92afe1058d8fc0bcd231f871ac069a463dc65e2304f161a462f86f210fd48c7b8cc14609e2ed48d8a4c12d99a9184b68784d052216e304f18268c3b460b93040e8773413fa1d9d04ea60a461a12096d0f0987ffcc1461ee30ace87cf4d3c616dd066982a34a6422840f248f3c4551225e40e248c786c1636087305b9829ac2e1629a11b7e6a2461a121e130eb585dac10e61e73053587fac2a360c6d0b9682cb43f120b930f628770d662216e2e788c2c2c2e161e7305b985daccc92ae11058d9828b8e231ecd3bd661c47b622160f0ac285e3bb6230b850f4287ebbd623af210f7f6ac46d6c63b2ce588ebc84162d8b118b6282e4be6233b2d20da6cc46139ae310e988e3385d4c19311d79085ffbc623080104b6858ac13560a6b0b8d9439418da15d3058685bd413ea16c10bce87b541629) (ReplayFast.packedGroup 6 0x1756ea54c595c3f3eaff0f254c20041a121f010440832043fc20811060882e242e4e0ca705338559c13ce08897f6485b55b7c216a70bd382a9414b217674894825d5be6208e50fc2895b410cecd290f18832e4134e1da705019f0dc432648f105a385d1c2d36099b0ac38216c188e98b15e9464ca61016174b0ff58582416f21df90b716f4a615ce1f152a439e6c42f225f54e694c784c3de609f30af9877cc10e60a730f39855cc3c360c6b060d825ac2cda1e6d449482b4ca7d989298f0982e4c3f9a1633326a644a7ac52c5890bb3859f412eab0111f0087f1c184e169b0ecd82cec2b360b871b748269bac5315ef0b3eb34c3cc531e6153e4698a6184e87b10ecd82e1cc6e1ba298400834243ffe1f310458832c42d621e89042b85b5c3bae1fd7051b8780416021f09641487984154a1d570bc2858242cfa09756f988202c4ada087305d5bf8c4d31a08e505cbba2c43e2a0b550aca89b839053178506048202c18160a0b0439829cc3ce60af30679857cc3cd6166d0e9682a445d25afc9859d8ef348e698fc98b4d8766c3f8e1f471f00829d4a411a7c985528784c3ffed3c90ea187a4c13261617048b858dc15fe09ff05dcb1623a7931fff4764854f411b20a4d576487ffd6b9215ff050b820dc11fe48c312948c004d385b5c98b3e87d9c10020d0970e48204418220b8905f3858c43de615f30ef9821cc3ce615730f0d8306c12d69648f0e4c2d5c187e15df52c4b1623fd9308010684822041712af48f764c7ffd5d931d1f0b3e857bb1d930aa50fffbd525ba929cc95d648315c3a3e1f1f05dcbd32375938ac9044b8255c3dae0bd7754487d5b1593178d3802b8b2569920cff616478b26154a0bb969a470b263ffe1df704bf857fde1a21f3ece64c59143b6e1eef050f8247d3511f4c98bc6ad3263ffec0c90633856dc15de0c1f0f0f8747c17de15ef6ae8877844a52159b0ecd8309c7c02a0c90f66999043cd9a0c9b41987fbb8193080106849c0159e92088105c482f9d5e93a4d1047373d2706922529054d8566c2f36169b0ecd87e6c168e0c270fc3b4d251692157d067b87efde1a21d3ec5a4f1624129a29011c0874d263ffe1ef7053f87dfdf1a20b3ec1a4c577c2fbeaff1246177526154e16670eb38579c3fceea8906737d527aa92178d7f247552616120aa5048987ffc2c8a0b450ba287d14118a0a670f338295c3b6e1eef050f8247c2a3e0b1f064f825242ca60bb95f447f926154a1fff732487f842e4e09e70bf38305c3c2e0bb95f9885d9b2c9317855e18799263ffe8a490f7b8747c3abe0a7f0fbf9170c6dba21235058ac2c314930aa505dcab6257892cc4904a68579c3dae097f5f988577b78931667062b8307c3e3ebf310af773126e00a94490ff382f5c19fec588ca24c3004161280490f0885d24154e15170fb3825d42f0a36dd1091a82c49ada16e70f3687c542b4e16cd050191b930093df89044b877dd8b11df89868482c253b12097569c4b16243a9217851b6e8848d41624d6d066b859b43cda1f150f4b85b34140648f11bb685c442c62172916cc74e263c6e2529346182a6c1972169b0f67878bc168e51b4cec4c2d5c187ec588d6c4c205c2faee589054d85a6c168e0a751381796264a5217ded2c4c59f42fbdc58985848244d5fe20b450ba287d14118a1db70f778247c113e09490b29be7443ec61eb34d44afa242cfa1deedf44eaa243cc20a750ef7894a42dc20a9b0b4d9a30c2b760b47065c8593c179e0a031e428b20415061642cd44c5fbdd513178d52686aa262f1a1f63053ab5c2415361e9b0bcd85a6c13361f9b0b1d82cec13f6088705a382b6c12f609c70fc398dc43bdeb0890552855b5e1120895064a85a7533e208e50f6c85b6414320c3d05018590be1131ead18a56c226154a156d0bba87c5416aa15950fca9d35c3be21e730b55875d5cce20c6f0fc282c14147a1d62eb84c2a942ada1def0b3eb2424190a08e50fc282cbc18defd090b4d8561d4162081f0f8aa8c243bf61d9b255a68c27241217b1372c9bddbfa130c010b1d82cec13f60b470aa18864c2ffaa5090aa08286415b20a614004694263a820c95520482d542b2a74d77338879cc2d561d74e484c30042ada17854c04856043a820c9555048561c3b0e169b04cd82cec13f60adb04bd8271c2db20b550f1e85654165ea4090ef88758ce9ae0b050f39831bc2d561d7573386a826165ea409490485fec3f360cbb77f8648261002096d0ab682d542b2a74d70f39859cc2d561fab0bb5826043aea16f104c68768c103a1e9d1b2c69026100267652ab2821c537424da504c066026180215416804832ec3f3617fb0fcaa0023a0130c010b6c82985bfe209fb4004c2d543e2aa0b1040f77fc62d36158777f8ee3842c9daff185848244d92e21f4d046682b3416ee085f043f855fc2c9215496ac887d8c3d66178d173682a942ada17850eefaa5c412eab6f1047287e143d5e1d6f4778a17c58ee20807060385a6c133615870afd85d1c16aa09430aa1820f44d8185f18f8a82afcaaca087137bb667c61802156d054d85e6c4dd6169b0fcd8280c2ffa163b059d827ec168e1f870b4e8250c187a083d056c9a3c416a98ef1929499e544dd5b6f18eefa6bc44a520a9b0b4da82c4100e0abf0f8ab1dc3b5e30a03051a66bc618020aa54878bc3c5f1e215417a78858d418421e910f6c82cec2e767a970b4d8266c12ca155b0b038561c12b69b70fa78c201c180e169b04cd8581c2b0e173b0afd8bea3f1e30c010ac087e5416aa15fb7ab88266c2ffa4a08f878c7c5541620abee878c328c121990f18ab687ab41536179b0b4d87e6c167609fb04038221c3f0e1ed90b6ca1dc42d3a1e3d05aa87d543e2a1e4ce3b8d9e54146987718ab685ff42eba0a34edb8c320c3d699b718600855b4146a1635050185ff4170608510b4e876d42b020c213b3282743fae30c010b1d8201c146a1635050185ff418420a18fab8c30042ada09fb0bfd85a6c3f360a9b0ac3832ecf12e1540ecb8c784c172609a312a06a5c7e1a2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ad98472a67c3d5b3e2d90b4dbd36395b30aa50ab6878f4107a326104728250bc5b31f5b040382c1c158e0a3536ab85ff59bd19cd9ffacbd3642d3608076d78b2363e9b30aa50ab68581c2b0ea8d90b4e85ff4146a0c077a788266c11ca17477f746a3662f2adb70e46cc30043cb60807058382b1c146a16350bfe821441042d0f0ffacc2a941536179b487885a6c3f3608e505a387e1dfdd1b7599294877842bc20a9b0b4d8796c100e0a350b1a8280c10a19b59faf485a3bd6b3f5e9764cbd1643e1e0b5704ef8553c18020aa505019cb943f2217913cd8b1564e89281590aa0879842b424a1d373882eccff1a2e530bf49c0438ab3153d05de82af4c6e2222b0ac382e1cfae217830b4d8766cdce215bb0f1387b6c3d760c27732c6056618020b090552a7c65e2d2744925248dba42a821f49047282b44dce22c9ef32cd3bb42a9e0d09058482a94140672e51e21985a43f22082d0ee285f3c3bb21f490457820cc790a1e2921f88270c19d21f8904f182b143fd674f127b6a5443e8b3ed99064782a5c3e2ae0990f30be16508b3153d3b917e166154a4a493b9193bc5bf320b65047282ecc7c021fc70b4d82d1c181e0a031d458590d62321e9d1ae977e66593e0b470ba385a6c13360abb0fe3878ec3b760c07060782c24154a1e1304898280ca90e1f490b079b9cd62327ee10f4eb6a44ffda2a2d0b518268c3c1e0b930e928234c3ea60aad2dd97b666154ad8e90b3e895b52d32a599704ca5667fc6208e57458696662ada0cd70f8abc5a416aa15950bca85a743d3ad6991cfb87f443f660c730b39825cd53d208730539879cc2ae69ae90f8585eac1616151b0f558768c3aeaaf18eb4cec4643b2d96998f30afcc5e2d277232778aaa646e06082704cd8591de531aa9985a385a6c148ef2998ecb855b562327ee10f4eb6a44ffda169d0b5185e5c2f2a0c8337787b26618020b090f088244416221ea70b7387d9c3e2a167d584c85ff41006b8998ab6bc5a46ba6169d0bca856d5113316073feb8781b613348f10f1a742663f6a98e8c84cebc84177de0998f8ab6c642cfa809992b6b7cc57e330b55638c8dd633e330b3b1de693ddb5e330d090f0982634bb420a8d0bf887e24135a0b2d779071c6618020b090552b3ac42ad9db19cb0caac655e42178ed58cecc642a7aa9e91cfb9dc8b6633096d0ab68784c4ada0b5578b4856542f2a169d0f4e8583d623239f70fd9831cc2ce6097354f4821cc14e61e730ab9a6ba43fd617ab0a8d87aac15ba1d750b7182a3417862140d88cc342412da1e133b9193bc4dce69ae9056e85b8c178669e305c9821cc165a080b0435829ad85d20c6ccb0cfd7a57431e619855ca73a4765a42c33cc19a4437433af21055c82384b9ce1faed50cfe06462fa357d0b3e9d125c43208750b1f78866b0a60aa5047282ecc7c021fc7061385a6c3b360b3b04fd82d1c170e1ed91b748aaa48e520b55335882a546ba5f819e4b8a13a370330d0905528784c3c8a09450aa28319c18ae15b705db85bbc3c3e1f1f54e887fbc3ec6dbe905f7b574410eac3e90af78243ddd92713304728f8050f62a7e98ee7832e44db2371d780085f2bb7d34b250552b0fa4121ed6290fc2821bc2f462fdf236982b2cf34239f6e1f4c2ae44db274213ea0882b42f959de9d790854dbdbd3156d064ea4c439bd315716878637a62feed368faf4f3c4573d25e410eb587dac10e60b730405875cd1dc1b9e9d4f48f6e4ee4599e99b30855b3d3d37ee13ff66a7a63f6616730eb9821cc3ce60b730ff58546c3ed6fa90e0f4c31b4c3e20a6aff74d625c2ad9bee98552b4da43f0a09b6f774c2a94171e1f85047763ba614d61e6b0439879cc3ad61e1b060dabf84bc82a990fd74ff3a4dc6dbae9921582d53b5d3a991040e66ba612da1fff040e895743e798ae984b685674133ada910ae982234ef421f1ae174df684121182e9847a82a33f9d30b854e748ecb49a459ce98fd9859cc3ae608730f3982dcc3fd6151b0fb597905f521a4e9eac8a63a42d1d84e98fb1a63a4171ee8e8ec74c5e15e16198e985c2a1ea3d1d3c0e90ac28765c154ad0e905dca1c43a1d3a6694388643a6154a0bb90b3ea8da381d3ff6943d49b8dbfed3a3690a9e9d35cfaa67722f7b4dd35ca1ca1e7305358306c10e61e1b696865da61802156d7254a8da412d217690fb487c5c2f6e08770bbb87dddc6d2d369053aa4da3a6d3b911059b64da75f920ad8f1b4e93443ceda3698600855b58ad21ee50bf287f943f6e09ef062f8297d6ad2a4d10ecf6d5a614ea099f05aa827ed1f921dfae2b4e65a43e4e0aa70eb38579de1619969c0b487cc4112e09570f6bbc2c3e2d3158705c385a6c3b360b4706138f804593d8169e7348215c3b6e1eef050fa1ea58b120d0ee734f19a4129a16d705bb8217d4cd287a90b47699a614b2aff0e334e81a5f4d18669852cbb2a3f4d3ea69052cb52a42d5eeca8f534c5cbdb8d21d77054795c8414d61e6b0439879cc3ad61f8b060d8238457da74d8ee34c2005b0d20a8177d46b1a63a5617ab058a82e55e0d2e868ea34c200412da16d552689848c4d0667a505b4a4743b0d3160f055ba1ea3d0d31e130b71877d413462640f834c784c3b8608e305c982cb42b19a069dad4b8ea5bf5216575fd4d6f0c161ddfa9fbd4abea5df5350a3064b6bea7416274d73ea990f8bef53080104b6855a43ad21d37047094a94978587a9855cb50c504221fb30b39875cc10e61e7305b9829ac2a361f6b2f20af0c3c753096d0ebb87e7c151e57216a08829ac3cd608730f39875accc921fc31a236d6a61a120aa50f0982965a952eca90aa682d3415ae1d77054495c8414d6166b0f35825ac10e60a730f39855cc3f660cf30ad58282c19d60c1b0ef9b2aa43c7e15df4354832fccad2683304728574515523e01341961aa612da1fff0411a1a4413c616e3056e87cf3955316d5415462aa63f8e0c270b4d8766c1676159b05c38dba42e9d82a984008e7dc3c1209090bd892393d953080164b882a05695216d55d146d2a749a2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf1692175a8e15fc6208e5745887c55c70bc71905aa68e163a6e0d0925e182384171695850425676161a121e6112948f92def520b8b042587ed52b0b08730ab98242c2a560aab0f0d8582c172a91850bba875d4624ed9710fc487b14959a0ab6c8c2fab4412ede1858ebab65c4111a7d60c0c2f0a143dca1d6704ab8217d350a9c710f4fb87e4154a7e230b3e895b5fc62f169047290badd1621f15638caca13350b1e9f70fc894a44996e1f912949f88b650b9c710f4fa8a144ada0b54d142c59f57f51c2858600855b5320a17e50ff28205416ce1557052f87474133e17854a82879855e0a84856a8285c3b090b167d369ab7c142f3e094f05848280c4326344b05a387e442d3616db0b0387f1c3e9258650b4182ab43d69df058f5685dd44066094ed782c2a9412ca08e50ad982ecc7c021fc704138309c2d36099b0ecd8201c150e0b4704bd8271c14f6d5050b87859f5460a17752c9a8a72b460b1d633b9193bc4129e0a0310f69fe343e5e0c790bac9fb841a0a7fed0b377541713221f2eca82f1414d71227cd6c82714162a7a167d0b87a65e5cc31d905a69a9ae23320bee050642856150e224435060082c25020a1e11048882c45700a1f66c082c765c115ebe05f0fc859f44a528130f702f07642eeaf2f90f30a07e4154af4050fb382d5d580aec0578b49287416ca15b31f0087f1c144e169b05cd856ec168e09bb51029765c5ca5a2058ab685a74e42221ed0eec8553c2fd23c84f602c54f5caf1ac058f87874d415726b42fa02c30041612e1f968028784412220b115c02adfe43d4db8058ab6859f5e2d28899580285a742ffa0895584c6c016190645b4e802c25b54ff2f7f9052cb95e47b56cff9056e8238d35d20b9d51fc8765b9ff316e304118765beff30a975bfcd50353d228ee9684cb27e34ff325295dfcb95e30ff3540d4f48a16e377f31d354cfc8f6ac457af3f90b718208c2c1df3f984b682b7411c693f9cd74876751bf1a3f9cdd0821c4a9aa080b0605821cc14e6154b0fa5821e42ef18df984d18784c427e53e7111f82e4c181609cd0539831b42b560b0d0b7a667e6a81a9e914774b27e704f298e8c4fcc34243c26611104999079c3f11e1f98bcdb7cc43f36e690c0fcc2c2412261f4d046682b343bce09d70b248777d8df2168f2a06a7a451dd2fcf9527471be62ada25295bac87a6c2f36089504cd87e6c3c0e1f8770ec7cbe751f21ddf6c74af3e414b2540d4f48a3ba5f9f31fb5413c6f3e6154a1f6761bc854f53e320b570f87bc5a4e89298f904578208c2dc617a30f3787e143db23d9f0b6c663e63fd6f00127786a3e63c26c9790a9e859f46b021dbd065e8561c170e169b0ecd82d1c184e99790b47b4de43fd6081b060d821cc14e61e7304858786c3e361e6b59bc82e4c18660b2d04d19578418da0d0304c1857349b65b3798ee1a9843a6f31ee304f18768c2f86c3b8e1bcc25b5caf239f7061887ecc2ce61d7326c4821cc3ce60b730ff58546c3ed6dae8f2bccf6ac67561ee304f18daac3b8608232404665e6a81a0ab91d96964f392f30c010584855b52ed2ea790f08824441622174912b687ed5e2d242eb4d3c87a9dacf217950b2a85a742ffab098eb3cc55b416aa08950b4eae264190608030ada8f6645ca59a79852cb89e3d4f3eeb9493c85a3ca81a9e914774874d504f1927992b6a36e3c4f3540d4f48a3ba504f3b811055c8ecb4b27a58d50e9e82cf5c9221d6b05b5ba1e4135a09cd0439829cdac221feb0e9585eac2dc60b9541747a1e61a120ab91d96964f4b1aae49105b5826b42b9a0a730fc48bab4151661113d7377ee618020aa50ad982ecc7c021fc7041385a6c13360807054382d1c3c0e09870b23acee42f2a0c83172982d543faa0c9568dc855036773156d0b4e9c844112abae90b2170ee612da9ae9040e875ac2ed608730f3987fac2a36d2d0c6dcc7ab5e2d242eb58dc8f8043f8e169b0443879330b733db91ed58c2f4101608730eb58786cbc82a99119d58daab6373a0b9164f746e618020b09048987ab551b215b50fd0856a4127a0b330b567bae616120aa5795c875244adaf169435c823943d5a42eb1fe98b27b0d731ead755c85a6c110e1e4d21757aae63f8e3e01105fa82e485d5f2b985848244d85720acd12b6a56641549c2b98584855b41226f8b9054d87a6c2f36df3150ec85a6c13361f9b0fa682334167608070f0387e1da3b1f8b985848244d0e721f4d12b6a7c65e2d20aa5605caf64411ca21933e1ba82e7ce721f46e05cc2a942adade3904728f8042db21ed90fe38ee7c2d36169d0b1d878f54c720b54f39cc766c190e1ead0f2661ce6154ac2390fb2823942cca15650fc29ea5dfc7215870ec382e1c2d36099b0ecd87d6c3bb6163b04fd8221c168e1fdb0e9d87b6c184e21930aa18250c2ffa1f4f060082c2412265365227a8220c2e66a139064a830d42a820a1905b89cbd415b216292704684e7fae20b551865b2643fc73aa3912b6b78e7dc72169b6b1c7b8e62c760b4710c98fbad4c72f1d91163758e63d5a1fc76458881a34c730c010ab682254192a169d0aa0828642b320ad8d51cc2c242ada09130466bfba4168e169b0b03ac765e9b1c23985848244dc0726c155a1c8dba57b220b3b046685a6de9e2b7d8da1cc3004161209130ac38761c170e169b04cd8766c16761e07061385b643db23e0105f4823342a821f95278b780e79bb280397fec8561b0073b7d97fecc5a6c2c760b3b04fd85b643db23b9f050c83255fae1b7d9860082c242ada09130b03baf64112a0c950b4e85505c7b257acf5ecc2c242ada0913051a858d42ffa169d61ecb8f673e3208cd546c70f661802156d0b6c87b6533d21e3d0b1e83085f321cdd98ab68201c180e0a070b4d8266c3b3615870b9d857ec2e8e093b0b6c87b64773e0a190b4e83255e3b3cad905aa6c766112ae1d8e8ecc7b650ee2e1d9d46c85a7343b39ad905527076616120aa50489bad643e9a08cd066682b343bce09d70b248214c157e1ddf0f8aa6d642cfab7594e6cbab6521e2) (ReplayFast.packedGroup 6 0x811585dcabfc42f6a08754c22859dbdc2b0a597b0ab585491d274d6fb0ac79850c2ad6158bda82a9410ea16777168af1130c2b0aa577b4854f5c5a28168cd0ac7ffd834ae3917832a5194106e09f7058f8757c16be167f0fbf823fc3bfef4150bda9b45c73ee1fff155e94b9c9185f415da3285b55f02a08b96f90ba054da2e39f749b07e0563ffe98150fef7605771c20acecc0afbe955029e8158470a9183502b0d090552855b43ffe37790ac783115e8cac2657d329c145d4c28261115e884fcd10253e7111f8202c18160a0b0439829cc3ce6090b06458312c3c96154b0ee5875ac13d6088b0fa5856ac3dd61f1b04159693d0eca09d95a72b87944a521555054d85e6c2d361f9b059d8211c3f0e0cd90b0cbc7942d3a08dd0b4c826642c5e176f2c2487f143de20951063298b9cb5cdf1e58f098244c3ffe1e9d4d72787962ada1e13048987ffc3db20b3b0b9d822ec1976169b04cd82e6c3f360a9b0ac38311c2d8e17c70bfdacb942d3a1e9d044aa6b962c061dfd0fae8270c1646cec524f36cb9610020c0104b6855b411ba0c1d0bca8207416aa0c950aa08548413021fff0ed7827a5f6c9b4e58674825b4457a213f344094f9c447e080b06058282c10e60a730f398242c19160c4b0aa58772c3ad609eb044587d2c2b561f1b04159693d06ca25290b7082a6c2d360ac70ae3a1d942fd22c81046ebed94103987658fff82b3bf6cb1e130fff876bc882208710b118234c11f2177905c985a94158a0879043192a5d1b89836584008300592ca16d9059d832ec2d361f9b054d8561c2ff62aa905aa828543c4215410a90826044a561dd137b4984442e5a25f6e4b2c7ffc159e09d90ed7bb99459020a990f4c858bc2ede1fc528f8be9142d8a4a96f732c25b43ffe08dd0b4c82664103a162f0bb78588dc78a1fc57d2292a5bf4cb1fc7061385a6c3b36163b059d827ec2b360b871294ae3843db2a639155482d5384cb6d1732ca9559473ee30bd04848242c17620873047991393e8cb1fb526eb6d1963ffe8591059f6519770ca17b7043b87ddc15ee986549d26e197f3a2d59174326619614eab064f432ea8442ceab064e432e56458b12178ef832c329d6421b065f1d2b5e951b22eb115908abc8593a29de90b6fabe942f1eefa5855cbc6935f4b0aa505dca99a479b2be05550875e9618020aa50ab685da43ed20ca7043b82bdc2dee080f49d2ace9417720a7d57e483363674b0aa53b44a37a3274b85910f3b78e96154a17650472b3694194e0877057b85bdc101e0c4546f4736971b22eb115908abc8593a29de90b6fa6694117e3cd9533485e3c157299d0ccd2ec6943f5eaa110b3ea1384b22df1a58470a2e83634b1faf5508a869509c2178ed0d2efcc5d161c1a58552825b43c261fff0fb1bc8942bda157d0ebe85df417ce1fe705eb82bdc123e095f043f87dfc16da0ced7218854fda54a0a5905dcbb1c42f6a942505ef74a96154a1e8f3a50ba4959a4a1e6117358f6ac17bee1f904ba82ae5344a256d78b4826bc104608714dd085b8c119e080b06058282c2d460a030439829cc3ce61fb30aa587d2c1056ff2506628319416f21ef9043c7fc9610020c0175928b27c168e17470b4d8266c3b7656e90aa08548417421da104c0aa38415d20b6f0bbc857e43cb1eb258600855b47c021fc70b4d856ec110e0b472b748b94c2a82169d044a8f0ab7a4b0aa5048982c943ea608032df87349617bee1f904ba823847b569a2512b6bc5a5f88a1ead0f26b7ee4190e2ab9164f7a496154a08e50b328559418020bdf70fc825d411c23dab7512a6894593e0b470ba387d1c2d36099b0ecd876ec16f6b5d10b7185a8c148a08cf050195ba42a820ba10ed089a8b344b153d7ae87a8976ba21ead04f1854f55161f2258fffa40942f6af8250ff085c9c194e0a670ab38279c2fce0c1766129c48c2d4dcc25855282ee410ea08e70bb3a50977c0ae1f90b3e823944a52e8b0fc12e60950ff208757fa266096154a1fff043b87bbc3cbe1d5f3f1182ee5378990258fffbbf1412ce08770f2f8757db8e21e9f48749f88bdf8bbbc5505882a943ffe0ca70ab385f9c182e16a705dcb98a52ed2167d0bb36ef1614b2712343fc66f1610eabc450acf6af1612da0a6b0f35821cc3ce61d6b060d9678bc78b096d0f0987ffc1a2609cd676285c0c2f3a202b0efa829c43b5d8dc584008342412da1e130fff87c0dbd8a0d1304e6b3b1418da1ed30bce85cb418ca1df50b7a87e24124a0a710664831c42e1a09816e08822842e420a30ef62c784c17260b2d44fc8f72b9d8b0d0904e6a2843ed8b096d0ab68e8041676173b065d85a6c13361f9b054d8561c148e0c470bfdbf31535d208dd056e85a75298a16e3044a8580c13861f5cfe62c55b43d3ada910b4e85a8c2f2a16990ac1824f3e98b09ef0ecf829d5788994c58ab68aaa44751a4c58ab687ffc193a1d430f0b877dc3ebe0cff0affa4c443ec6d0c543fc82e3ba18b0a59606287cfc10ead468e062c5b554162ff45e1bca63e504c2096d115e884fca7ce223f0405821cc12160c8b064dbed142dc60add49fc7ed1612da1e130be18770c11c69ae905c98337513f20b2d0a9974d163cc2c645052c830fc2cfa2529054d87a6c2b36169b04cd8766c2b760b4704bd87aed228a3dab72bc884fca7ce223f0605829cc2b5617af04b6821c4104616e3743482b743b3a36aac8a2ddc8d31f2fe457774ba7a42f5dfe45855287b3c1406219310f68259416ca1dd90bec933c42eb217af06829ffb411ddc645faf482e3b0c8b09830f177e916158a0a710632820c4c5d5ea45855282fa5248a1ed905b287cec55722192c922c280c17d217910f6c887a41871fc45b8f383003788b080104b6a06143d0215690eb482da4154e08970fdb82ddc2e021eed4c2283214170a15854082874db308b0c7770fca7615770a153d1444859f41572095905c587e2c109608730f39855cc2a560aab0f0d879ac2c160a1b5e188278c3dc61fb505ca8784c11c21e091b43b8613770b0aa54bb4895b43f6a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2d0fa98d74cc121f2f5fc9a87d8c3d668cf50f7787e7c2ebe0c69139685e15d9ea17b54c127b3d7f26a1f6353349f88b19eb0d090f09be4d43ec61eb343ba855343a9a0a1f0f3f831a4149a0c6d0535879ac10e61e730fd9875ac3f160c1b67baa7dd43cc2ed9514be829642cfab4c8cfbafe4d43ec61eb37eca73dd7f26a1eb30f8a825d5c3f2ed950b3e894a44adabf18c3baf2dd418d2f9350f5987e342f0a98f919b172dd61612096d0489be4d43d66f0b50b6a87c5412ead4b570da87635d96afcb505a285d143e8a09490b298343c10d21785653a879844a5216e13b9193bc415361e9b0b4d8266c168e0adb04bd8271d636a1df1533aa39d418de17a30f78968e5b522080b4d74821cc3dbadc10c73ac55b5f26a1f630582824142c7a1d62d33afc755f26a1eb33f70ac464ffdada91063785a8c1609ca758552855b5f26a1eb34c7cb96d5b0eaa1d90fc2ac6d4165e0c6f0ba387d1db86217a304cd8766c2dc6da910623877ec13869ae905aa82374555222850b4e761d72f6a156d7c9a87d8c15361e9b0b4d8266c167609fb05a382b6c3a76097b04e38c98416aa1f950bca877c42d3a1d63058285ff443da0c58cbdafeed5456a1ed90fa38aaa46cd1fbb58ab6be4d43ec61eb3059d85cec1976169b04cd87e6c19b61e7b0f638311c2ff60b55155487e542f2a1df10b4e8758c160a17fd063787d742f4609c30b71796d6180215870fc385a6c3f3609fb05a385e6c16aa1f950aa0ac6d5248a164ed8dac2a9411ca21930b27786d62adaf1d57c9a87acdd96a1f8d7e5a8343c10d21785755a879844a520a9b0bcd85a6c3f3609fb0fc3875542f2a169d0f4eac464165deab5846a8927c13f617fb0b4d87e6c15361587065da8ad6154afee90472bbfc3f96bf9350fb187acc18d2c284f65afe4d42cfa0869052685e141a1ed534ea5afe4d4170a0c694c5abe4d43ec61eb3257aa2644165d98b5f8eabe4d43ec61eb30fc6b0763e16b16750634a1cd5ee6af1d57c9a87d8c3d66af350bf78223d5432167d73e86bcd7f26a1f630f59b6743ee6bf935052c82e15e3aaf9350fb187acc954587358bc6be4d3f66b091304a685d4c13ce16d705bb87ddc183e085f052f821fc18fe157f0ebf831a5f26a0a4d0bc2951d43bbef9350fb187acdaa6a093f043aaa5c3aa6bf1d57c9a87d8c3d6616d504bab0763f26b1fff0434aa745c72289d17832bd6443ffef1d54a1a829643b0afa3504ff857fc3fae083704fb82c7c3abe0b5f053f87dfc11fe09bf0effaa8442c9ad311065982384157273e6fd1ac2a95e3aaede97e1a87c5c2f6e08770bbb82bdc2dee0bf70407855dc14ee164d3b44a9443f86bb9d156c8b364593a28d9157908238415721f8d0fd7920a49a0d94358fffa10d5006a9de9041b610d6154a1fff78ea85edc2dee09f70bfb8203c2aee7ee7059b829f417720c4566f08593414ed8035855287ffde3aaf5557eea827fc2bfe1fd7058f8757c16be0a7f0fbf826fc3bfe158f062287ffd87aad311382887f1c184e169b0ecd82cec2b360b875070aa8444a52d814e1eac7ffc2c9a1fdefeeac2a95e3aaaf2176f4ae7455b22f9d164e8a42652b2216df0bc7bb1c42f6a3cd96aca823948ee20a3f0b3eafcc43e2a883112b6b8e13e3ab177505c6b255419660ab30b5987acc3d4a15a50bd287e9410cae39144e8bc19553a2e2d50f8b821dc2eee0af705fb8961449521e1b048d821cc14e6080b04d5829ac1516a75505d685eb5eb2a4d8ef16ac7ffdeaaafcd546c887dfbf9abdb55606abb7a573a2af2156c8a77a59b22c9d1368b85b7c49f252e91254b21943c3608735508ba354f9ce0aa4f46ac200541aa09751d9695b9c2a62153d05ac9c904c281a0d5f4e8822fb81ab1fff04ff87f5c3abe0a7f368b892a4aaca1e1b048d821cc14e609ab053582a2d4eab4b792a3b856b4e21e630f2e4876d563ffe17b505d685eb506aa09ff0aff87f5c106e0b1f0eaf82d7c2cfed554c1aafb7a573a2af216ac8a77a59b22c9d17ce885b7d8aa9f5558fffbac4411fdd5558fffb155414fe826126c7715575e42ad9112c2aa5542f1e3cd9792a828fb52ab3b2d20f4725561a121e130fffafe542f1216450f22825142a8a0c670b3387e5c18ae15b705db82bbc2dde0c1f0b0f8787c3a3e171f0f8fbfe543ec60c69692a85ed410ea0bef0af7bc954121e0b8561f47c956154a0bb94a1274956154a4b2561f48243dcc520bb94a2a87b3417de91290fc2821bc3a5e08230438a4ca5e00243a0ca2ac25b43cda0a6b0b35879ac10e60a730f39875ac3d161f4b060da81543a5e082305bc875e42ce2c590d02ac25b413c672090f717fe5618d2a9d0dfcac34243c261fff66ca855343a9a0b4d0ebb85ddc3f3e17bf053f879fde72a0c690636859ac3cd60a730f39856ac1836b3950b577ce5618d2ad90d9cac25b42b0a08230b7185bd413c61d9d55e27f657aba215df14bea43a5db2b0a8f15f6bcc439b2ba59505d2b5743eb2b82612edb6d6562b0a1daeeacac5e3d90ca17b557d26965618d20801068487ffd312a0a810b4087cc411620cb10b5887c9c3e2e08570f2b85b5c2bae1dd70feb830dc146e1e010580ae7443ec6f4950bdab6a04154a16d5434a8325c177294250eab61a563f6ab811614ab4b443fd6081b0439829cc2a560bab0f15856ad0d0209ad7340bb043852b1d3d2f2082cf43ad60b6b0439829cc2c5609ab0ff5ab1a3e92bb4a90b6ab1254154a0c9705dcae8a3892b8ee90f36859b4139ab811343066256154a096d0f0987ffd498acd1505f685fb4168617430b498585c122e163705fb8227c11be157f057f85db415da09ff66c88cd8c3fd60c1b0439879cc3f669315658abac541772ab14f58ae99a5562b3b2d0ec772c57a62aa6690ec782ae4f369d315845c9e0d3262b17b5418a8763c765a372ac18ac2a94177239f7362a821d42e7ebe05041f7345610020aa504b687ffd342a1e8104b4855a43ad20b69045382a9c112e1db70fdb82ddc11ee0cf70f7b85c043dda89d10fb1bb8543a6e) (ReplayFast.packedGroup 6 0x9d2ce636fd1b414b2dd2cfa36c2c24154af94d783682ee5b0da0b490fb3b54d5151a0ce6ec36fc755f29a9d2d052b8207d96ea1deef836fc755f29a1f0f0f538343d0259a06d855287ffd8e5a0a17041b823fd151a0b3f3672831d5e3aaf9350f59b0ab5c35a1e611cfb825843f660c730b39825cc10e60a730f39855cc3e161feb0ec58252c3a5617ab0af582c2c1496151b0f55875d55b5a153d54f46b6b6154a1fff7c9a87acdf29aa9e92fb2830c43fa20bd148d6abc64159e09d90bd18268c2ede67f53cf387e141272f6c50b17646b6c1c6096cf0d6c7ffdf26a1eb34c7c9dc8d0ecaacad0b17832e43b5e0d0904b68784de3aaf9350f599b9ccfdc2b1193ff685674173a099d6d488268c172616c531049c8a4144a1e7305858226cca061f88e156fc755f26a1eb30fda92c852c4239f758586b2b63ffef1d57c9a87acdf29a98ad129487a6c2f36099b0fcd8591c3f0e69c34b96662b7f26a1eb3422c82a943ffef1d57c9a87acdf29aef2d0b4d82cec74021f850bb7876bd31f2a54cf796c561c148e1fff78eabe4d43d66f94d4b96e63e5f98ab1190ed771cb616120aa57c9a87d8c3d66f94d7d9a82ee5c65a0b49040bb54d5ba920875067378cb7e3aaf94d4e968295c2a3e948d040f774b7925abe2cce96e34b5151a17df6c6687b7b1a5bc92d0b3ea2a342ada091378eaa64b411fa0afd0beb87afdc19a0ccecc96fe535aa6aa4ccd496c7ffddc59c92d8fffbc755f29ae58d0ac785a3c3d4e0d0f04c7a04b6152e984d06476f8b63ece1fff4716bb8b62f6e1f774da6827db1c5b1f0f0fff87f7df26a1eb3055cb426411c21def0befa1d34d685da2d8ab68244c3ffef1d5064e8330c158616c30f618794c2aa615170f1b854742bfe1dbf43a6be4d43d66f94d454687cfc187e1f1504bab9635a68a0b8f0b3ea20b419721ecf0f178280d559aea455b66887b3105b1ecf060082a95f29a0a035566ba9156d9a15430b21825941a06e7cd193082cec1976169b0fcd82a6c2ff632410aa079f362c32fdcd1cfb87ecc18e616730439829cc3ce60a6b04a582c2c1496151b04eca1915f26a1eb3049c82f44cd41fdcd90f6830043c26f1d57c9a87acdf29a17af10a19b9ccfdc2eecd0aa082a6c3d36169b04cd827ec100e1d3b04bd82d5418b21595065a82c1562327723051a85dc5b52216cd60f48268c172616c545747bb37e3aaf9350f5987a658a9a08eedb66c3005f29a0b470fa385a6c3b360a9b0f9d877ec2a823261053082d53559b0c010552be53411ca219305a385d1c3e8e169b04cd8766c1536085b060385c1c3bf6c38105aa87e54dfbe15410bfa85e4417d20920d266fc755f29a1edf0fabb39342c7dd8cdf8eabe4d43ec61eb37ca6bad65aa6a17b50f8782d5d58e1e0cd8600be5343a7e09750f8a89c0c168e17470fa385a6c13361d9b054d8301c3bf625290f1a82d542f2228cac3a6c22e50e6af9350f59beba3369b0c010552855b5f26a17690fb485bdc2fee0a4d0bc29da25e3aaf9350f59b4da50a9a0a7704ba859f55f920ad9066c879857dd216b7298ea9536fdc2c54dbff6b70c30a9baf350f3b7e5362ada1fff0f7282a742ace1e570fdb85bbc18be095f0aaf82d7c11be0cdf063482a958042f9350fb187acc149a8a8d7a62739361a121e134c2687914128a0c670fcb856dc15de161f0b8fa693418d2ea4ccd26d2c95f269ea4dfc9a85e34154af9350f59ae134121e0bb90b3e85745b89a0bef6626821d54fd1dc4df8eabe4d43d66bf315c0c73136154af1d57c9a87d8c3d66683305f7823947c0208757314a98a3709bf9350f59b0fa3309b0aa504b6b41343bda0be70aeb9d2852919d04d8552bfe343dce0ad70ebb9c3fde5e9ff8d8552825b51f1a17ed0b0b830dc9f42f2f4c7c6c2005f26ac58d43c6af6342d0208690bc2a3a330f1b08010552be4d43ec60c811f0e821a42f0ac38d0b5382ee42cfaa38d04babd233471baf35047370e37f26a1f63052c9c48b7b1b0aa57c9a87d8de5ea0bb90bc2831a4fc46f9350bc69b8ddcb1bf9350f59bd7a38b1b080104b6be4d43ec61e810ab4875a416d208a70b8b85c043dda2f2d043485e14154af9350fb187acd3d1a0a59408a67a37f26a1f630f59b5855ef518e8d868487ffde3aa1f310f4487c9c3e2e08570f2b85b5c3bae1fd7051b8235dc51af28d064b62a362daaaf34f946e1cd5f26a1f630f599428bc51b0aa57c9a82ee4149af9350fb187acd0cd217b56a468755c2cfaf48ddf9887c550131d48dd79a85d5b291b096d0f09be4d43ec61eb3797a827b42bda1d7d05be85df43efa1593048f82db419da0b130449b90c42a7e1f1504bab87e418d2f935052685e15b01a1fb56406879844a521e8f055cb4c346b021dbd065e8561c170e169b0ecd858ec2b761ebb06139fe6c119dd30d840083005e2d288994c7c9f8f5341a15955706821cc3f66090b0a95988f4172a0c0b05058548414020ca10539879cc2a827f110679857cc3cd61dc10be0830bc146209830684be4d43d6608cf05488280c782609c90f68831b42a5a0bb4d706fc755f26a1eb30405821ac14d61deb0f0482424191a1f0d3b92831b43b621fcccd06fc755141a08730b15b0833141bf1d50fd98242cc47a0c0b0539878ad841b0d1504d782005e3aaf80d050085ec415d2090904058302c10e60a73055585dcc3aea15c122469bda3f01b080147fa83423b01bf9350fb187acd4cd253c2e406c200418020d094afa895b481520b550acab1c643f2a1e8f0aa082ae411c21d413f1e826bd1feb87f504398202c3c120909189385bc43b622d00c3fac20041a12f1d57c9a87acc3f66090b0aa58772c15560bab04c0988f43aea16f1050591234131a26e10f3987e2410f2082b056299e8418ca08e3366c875632beb0c017c9a87acc2a7a35810ede9fb0c2b0e1d8705c385e1c57d6169b04cd8766c17361f5b040382c1c3c4e0b2706138341c16ea98f904f187b8c138616a30bd182dbd7a4adaf504868233c140654870ab8820846ed9daf585848244c105a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb77067b87bdc3bee09776536831dbbedb1fff78eabedb43ace0957043b82bbc3dde085f0f2f8757c3ebe0b9f653687a7bf6db1fff78eab0db42c8a1667062b82edc183e1e1f0e8f87c7c3fdef94d6726857bb86db1fff7c9aab5b413fe0a7f0fbfad6551cd9ad6df8eabecd5f2da157d0ff382f5c15ee091f067f85afd94da0bdefcb6fc755a2da1d43048b858dc17ee089f057f856fd94da083ee8b6fc755dcda15e70f6b85ddc143e1fbf04bf832fd94da15def736fe4d410d217857b36639b618d2f66d8fffbc7551d1a8a6d0ff085c9c194e0a6704f385f9c182e1e17057385d9d94dbf94d4c26629b7b45aa92d0fffb09b43fbedd2d052ca81b384db09137d9ab31b416a6081743a6b74b414b2) (ReplayFast.packedGroup 0 0x3e4d42f1a1fff78eab7db412d20aa7044b856dc3b6e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b76 : f 76 = false) (b90 : f 90 = false) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 44, 65, 72, 87, 97, 152, 180, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 152 ||| 2 ^ 180 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h44, h65, h72, h87, h97, h152, h180, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R1.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b32 b36 b43 b48 b76 b90 b103 b107


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R0.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L2Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof)
