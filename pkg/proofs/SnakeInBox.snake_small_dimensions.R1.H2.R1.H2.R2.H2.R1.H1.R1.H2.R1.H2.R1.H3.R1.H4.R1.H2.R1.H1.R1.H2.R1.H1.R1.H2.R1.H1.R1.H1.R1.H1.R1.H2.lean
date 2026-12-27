import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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


namespace Packed34Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(55,true,true),(35,false,false),(59,false,true),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(55,true,false),(35,false,false),(59,false,true),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0


namespace Packed34Bank.R1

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,false,true),(55,true,true),(35,false,false),(59,false,true),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,false,false),(55,true,true),(35,false,false),(59,false,true),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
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

end Packed34Bank.R1


namespace Packed34Bank.R2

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(35,true,true),(31,false,true),(55,true,true),(35,false,false),(59,false,true),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(35,true,false),(31,false,true),(55,true,true),(35,false,false),(59,false,true),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R1.H1 := by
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

end Packed34Bank.R2

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939850883))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 83022725570691) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42333143932933)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017453136196747268) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 25839664226311) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 113810124955783)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 114908697043081))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 47832447049751))) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 31337759301653))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))))) (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 88255274414894044227608610)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 127005875298439) (leaf 1384489))) (.fork (leaf 22542605918217) (.fork (leaf 31338833158153) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 59927477723179) (.fork (leaf 33538124849165) (leaf 59927477723173))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 103915460059277)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))))) (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702859460773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841255) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55530236715013) (.fork (leaf 97926681115943859833552900) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1630279))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))))) (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 57729259986953))) (.fork (leaf 57730333745221) (.fork (leaf 57729259970569) (leaf 57730333745161))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 59929625468997) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121510062301381) (leaf 130306155323589))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556239) (leaf 61029271330887))) (.fork (leaf 61028197523471) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 131405666967751) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 62128917192783) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858316945))) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 134705007239381) (.fork (leaf 134704738771141) (leaf 134704738771093))) (.fork (leaf 121510330671253) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 47834326425623)))) (.fork (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038389123694614) (leaf 135804250415303))) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 53332287348761)))) (.fork (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 136903762043093))) (.fork (leaf 136903762043033) (.fork (leaf 136903762026649) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725987057741) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690051105) (.fork (leaf 53332555800609) (leaf 106390194929471084095537232))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15504007331) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192165)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 62129453998121) (.fork (leaf 136904835915945) (leaf 136904835899561)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (.fork (leaf 62129856913457) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582258228) (.fork (leaf 112434528969722038816768052) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 2023543) (.fork (leaf 69826975162455) (leaf 69826975031351)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 136905775554777) (leaf 141303956299993)))) (.fork (.fork (leaf 136905641238745) (.fork (leaf 141303956185305) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332443)))))) (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 16980599003) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889919) (leaf 140204578824383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4309265) (leaf 4342033)))))) (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276537) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4325725) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4309357)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424101) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555183) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4555189) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4424129) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4473287) (.fork (leaf 4407755) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))))) (.fork (.fork (.fork (.fork (leaf 4538831) (leaf 4424145)) (.fork (leaf 4456913) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4538837))))) (.fork (.fork (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4456951) (leaf 4424185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4456959))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))))) (.fork (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13690830867)))))) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139))) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628)))))) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936))) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 113261241024556))))) (.fork (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 100067235512366)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 113261375242286)))))) (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 112162400469046) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 113263388508236) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 13825171534) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 1925235) (.fork (leaf 77524764762243) (leaf 81922811273347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 90719172731011)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 13745036271623) (leaf 13745036271621))) (.fork (leaf 22541666230281) (.fork (leaf 79791760533807327459983364) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 118482109776551452418818180))) (.fork (leaf 94018647187587) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 24740957888517))) (.fork (leaf 42334217674757) (.fork (leaf 81000834017446539126980612) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 17043571204103)) (.fork (leaf 43431850270727) (.fork (leaf 43432789794823) (leaf 43433863667727)))) (.fork (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 88520417976457))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 29138736029701) (leaf 29139004465157))))) (.fork (.fork (.fork (leaf 118208171532423) (.fork (leaf 122713866609000723063652486) (leaf 10537361555))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 33537051025429)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 21442960056323) (leaf 55528894275589))) (.fork (leaf 125905692565637) (.fork (leaf 126943852662114104741478532) (leaf 126945623549545180858433668))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 88859811120685952419553314)) (.fork (leaf 100617059360903) (.fork (leaf 127005338427527) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 59926403964965) (.fork (leaf 90673421184014633310388236) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 1482805) (leaf 33538661834773))) (.fork (leaf 64325255864341) (.fork (leaf 64325524299797) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 65425170161703) (leaf 93696104730988573316399126))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 66524816023577) (leaf 106115288703129)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 12953575609) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 17248559289) (leaf 55530505150469))) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926681115941660810297348) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 137221566992417901101244610) (leaf 50033081294923))) (.fork (leaf 51132458688525) (.fork (leaf 130305886871749) (leaf 112713566560397)))) (.fork (.fork (leaf 121509793849485) (.fork (leaf 121509793800333) (leaf 130305886822541))) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 100949364644900102929432590))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405666967755) (leaf 122609573945543)) (.fork (leaf 114912858267791) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 52232775721031) (leaf 65427317923927))) (.fork (leaf 52232775720983) (.fork (leaf 65426915254343) (leaf 48934106488855))))) (.fork (.fork (.fork (leaf 65426915254295) (.fork (leaf 103367511432038939215052822) (leaf 66526963769431))) (.fork (leaf 66526963769369) (.fork (leaf 122609976598687) (leaf 53332690018385)))) (.fork (.fork (leaf 53332555800657) (.fork (leaf 106390194929471084095537184) (leaf 16309330147))) (.fork (leaf 16309346531) (.fork (leaf 130307497681061) (leaf 65427989127267)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 108807751456828358694338600) (leaf 139104127590605))) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184944) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 65427854778423) (leaf 66528440393817))) (.fork (leaf 66528440295513) (.fork (leaf 66528440164409) (leaf 66528306077785)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 136905775554745) (.fork (leaf 141303956300009) (leaf 17114833147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 140204578889967)) (.fork (leaf 4227333) (.fork (leaf 4260103) (leaf 4292877)))) (.fork (.fork (leaf 4292879) (.fork (leaf 4292881) (leaf 4276501))) (.fork (leaf 4276503) (.fork (leaf 4227357) (leaf 4325663))))) (.fork (.fork (.fork (leaf 4276519) (.fork (leaf 4243755) (leaf 4243763))) (.fork (leaf 4325683) (.fork (leaf 4292927) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4292939))) (.fork (leaf 4309325) (.fork (leaf 4309327) (leaf 4243795)))))) (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 4292975) (leaf 4309359)))) (.fork (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4276601))) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4325759) (.fork (leaf 4424073) (leaf 4440469))) (.fork (leaf 4473239) (.fork (leaf 4522391) (leaf 4522395)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4538781) (leaf 4489631))) (.fork (leaf 4522399) (.fork (leaf 4440485) (leaf 4407719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4506023) (.fork (leaf 4506027) (leaf 4506031)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4424125) (leaf 4456897))) (.fork (leaf 4506059) (.fork (leaf 4407775) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 4407807) (leaf 11678081070))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 12215017526)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 98966247473176))) (.fork (leaf 109961363914776) (.fork (leaf 12215148598) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 98967321215016)) (.fork (leaf 109962437656616) (.fork (leaf 109962706092076) (leaf 109962840309806)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 109963242962996))) (.fork (leaf 109963377180726) (.fork (leaf 16308944950) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 192) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 36, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1eb06eb4175a03ac1dad836b016b4335a09ac01adc3d581d5a06ad0d560556c0558395a0cad02560456f00560f9683cb40e58365b05960196874b41a580a5b864b024b4025a1e2c0e2d818b068b41458045be1c2c0c2d0216820b000b61fcc0fcd03e686f302f3701e60ee6837340b98339b04e600e687b341d980d9bc3598159a02cd0e660666c0998119a00cd0fa607a6e074c1b4d05a680d3075360d4c054d0ca604a6fc02983c9a0e4d03260d26c1498049a1c4d06260226e084c004d0fc683e301e361b8c0b8d01c6876303637816306634131a018c1e8d83a301a34351a0a8c028dc3918191a048d04460046c3e181e1a070c1b0df05860186874341a180a1b0c860486804343c181c1b818306834141a020c1c0d8303010341018001bc3fe81fea07f50dfa05fac07e83bea0df502fa0cfae09f401f50f7a83bd01bd61af40af5017a0e7afe0cf404f5047a803d07dd60f7407750dba82dd00dd70eba06ba815d432e812eb00ba0f3a839d40ce834ebc14e804ea1c75063a023ac10e800ea1fb507da03dae1bb40bb501da876d036d605b419b504da00daf87ad03ad40d6a1ab40ab580ad072d4196a04b408b5c01683e6a0f35039a0d9ac1668066a1d35069a029af0c9a049a804d43c681c6b031a0d1a828d40468386b830d010d4106a00341fd583f501f5437a817abf01ea0eea837540ba833ab04ea00ea87b541da80dab86b502b5405aa1cd40cd581350235401aa1f540f55e07541b5505aa80d5075560d5405550caa8255005570f2a072a8195434a814ab012a0e2a831501157c10a800aa1f9507ca03cac3728172a03950eca06cae0594199504ca806507a560e9406950d4a054af014a0e4a832540928112b004a0f8a83c540e28362b82c500c543a2a0d14051586450245402283c2bfc1c280c2a1a15050a010ac3828182a0415040a000ae1fe40fe503f286f902f9603e41de506f28179067978279007943dca0ee406e586b902b9405ca1ce40ce5c09c811ca00e50fb207b2c0ec836ca0b640365f0eb206b28159432c812cb00b20f32839940cc834cb82990099438ca0c6404658219001943f4a0fa407a5e1ba40ba501d287690369605a419a504d2806907a970752035286a941548054b0e520652812902297e00a41f25079281c906c960b2403250e928349014970c920492804943c481c4b03120d12828940448384bc1848084a082500120fe2c1f880f8a1bc505e201e2e1dc40dc502e286710271601c41ec507620362f86b102b14058a1cc40cc5813102314018a1f440f45c0e88368a0b4501a20ea2c1a880a8a19440945e01441e4507228191069160a4402450e228311011170422002287e141f080f0b0dc205c280e107617f06c202c2866141308030b0f42074281a143508150b80a107214190a04840885802107c141e0a07041b05e0b0403050e8283410141619040905008287810381703020d02828140408380b06020202820100017c3ff01ff207f90dfc05fcc07f03bf20df902fc0cfce09f801f90f7c83be01be61af80af9017c873e033e7813e023e401f21f780f7981de06de416f203781d79c1af00af2197904bc00bcc3cf01cf206781a79f829e009e438f20c780479821e001e43f720fb807b9c3770177203b90edc06dcc0b70337209b900dc0f5cf075c035c86ae4157005730e5c065c812e41170017387ce03ce40e721b380b3980ce074e41a700a73e19380939009c878e038e606381a39051c808e070e7061c021c820e400703fb307ec03ec86f602f6780f6077641bb205d819d98276007643db20ed806d9c35b015b202d90e6c066cc09b011b200d81f59ff07ac03ac86d6416b006b30eac06ac8156432b012b38056079641cb206581a5982960096438b20c580459e085800590fcc83e601e661b980b9901cc87660366702cc0ccc8266403303d33074c034c86a602a67c053039320c99024c044cc01303e320f19038c0d8ce0b1803190e8c83460146619180919008c878603867818606864143202181c19830601064103200181fe9c1fd00fd21be905f401f4c3bd01bd205e819e9f827a007a43dd20ee806e986ba02ba405d21ce80ce9c09d011d200e90fb407b4c0ed036d20b6901b40eb4f06b402b4865a412d002d30f340734819a434d014d3809a071a418d204680869801a07ea41f500f53e1ba80ba901d4876a036a605a819a904d4806a07aa70754035486aa4155005530e540654812a022a7802a07ca41e5207281b2982ca00ca43a520d280529c3250125201290f140714c0c5034520a280229fc38501852042904140014c3f901f9207c90de405e4e03c81dc906e481720672609c801c90f6483b201b2786b202b2405921cc80cc981320232401921f480f49c0e9036920b4901a40ea4c1a900a9219480949f00a40f24839240c9034930524012487124189008938212001243f120f88078986e202e2407121d880d89e0588198904c4806207a260e8806890d4482a200a270e44064481224111001130f84078481c206c27e0b0803090e8483420142619080909008487820382703040d048282404103813060402048202400103fe3c1fe00fe21bf105f801f8c3be01be205f10cf804f8e01f01ef1077881bc06bc60af002f10e780678f813c023c401e21f700f7181dc06dc416e203701d71c1ae00ae2197104b800b8c3ce01ce206701a71e0a7002710e38831c011c6087000710fd883ec01ec70dd805d880ec43b601b6302d80cd8826c006c7f87ac03ac40d621ab00ab180ac072c4196204b008b1c01603e620f3103980d98c166006621d3106980298f0c980498804c43c601c6303180d18828c404603863830c010c4106200301fd183f401f4437a017a3e03d01dd106e881740674609d001d10f6883b401b470d68056880b4439a019a302680468803443ea01ea3c0ea036a20b5101a80ea8c1aa00aa2195104a800a8e1e500e51032886940294602501c5106280228fc10a000a21f9107c803c8c3720172203910ec806c8e0590199104c8806407a460e9006910d4882a400a4787240324409220890009187c403c440e221b100b11c06203a220d1102880c88c122002221e100e11f03080d088284404203823060802088204400203fc383f801f8437c20be003e18778037840bc033c3c13c003c21ee107700370c35c015c202e10e700670e04e008e1007087d803d8607601b6105b001b0fe1d600d6102b086580258601601e610730819806987053001308718418c008c30430003087e841f400f43c3740174203a10ed006d0c0b40334209a100d00f50e0ea006a10d5082a800a861ca00ca102500450f802807c841e4207201b2182c800c843a420d200521c3240124201210f100710c0c4034420a2101100e10f061002108208400403f8307e003e086f04178007838770037040b8219c009c1807007b041d800d83f0d60056080b043980198302600460803043e801e8381d006d04168203401d41835001504328209400141e1e400e41032086900290602401c41062081100210700200fc083e040f00370305c001c0876003607c0b003302098100c00f40c1d000d021a8105400140e1c800c8102408220002061f000f0103800d80f05800180874041a000a030c800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0506b185e4255331f7d16748388c1a461f2306018276c1bb60a8b0f458252c14d61f6b0ba5835ac2dd63d19047c88c6678a236689e8cc5ad410722119049085ae448a20ad11e7048466100216b5047e8d9a466d20cf90bcc88fa41a3e1eb9055c8240c3cbe0ad90f6c85bbc1b3e0dc50402830143fca0d63045285b042f2123e9840085ad411fa09c511c887e14108a0ad1048982284180a16ef056c8236412060d9f06dc8b4a43cbd2ce98b5a823f46a1239490b77837146f523669067c85de417863b6999b48fa0256d32d890fc24cda6180208c90f738379c17ce0b7b067d827ec100e170704c387bec60d136698600823241c8e0d4705a382dec19f616fb06bd85a1c140e0c871834c2d041692174904108f2226f530c010b5a87df411fa17991ea48598c1ac609df10648f72410722a290481827643db20b4106cf835ec4d820b7b040e85c1c17be0b490ba4827c410e23529060187b8c68621f13068f87cec15720a8b0f2f82bac5a531fe504b24d4a62d6a09db06ed82a2c3d161f6b06b58229447221fe51cf08347a545308010fbe8350c3d720c03068f8276c1bb60a8b0f458252c14d6174b06b5820143f0a23910bc88280415a13dc9840087df411fa22c904818350c180609db05458252c14d608050bc8828043e8227509164c300411fa09d9062182d0411f228c986bd8c32616f60e469064c30043dce0be705bd827ec2e0e1efb0ba48308416813d4986028224c2cd625498f45822ea72930c01047e8f58473123d89066c82b6411b20b4104818367c1af60b7b0b8382d242e9209f104388b4242d6a083906dc8797c3fca09651c3082bac15161f6a9ec4cc50411f92d89856882a841a421ecc9cc4c300411921ee706f382f9c16f60cfb04fd8201c2e0e09870f7d8a982791309711a304b226180208fd0b8387c1c110e0b7b0fbd833ec1af616870f7382fec140e0b4104818210c41c12d098b51823e26a1308c90b5a823f412423c5117788fbc4138a0dc5068f85bbc2d7209d10bbc823e42e620ad90528824144be20b7b0b8382d241a121ea90f438261c3ef60cfb06e38379c198a0dc30481497c61192168704e38c7c63d5208b50fa24fbc65fc220f09778c300411fa0807050382dec19f61ee7044382d242f421779047c8310c7c8130f1854582baa41e31f7d047e832c42e6216911018894c42ef208f90bcc8310c78e216ef0402859ac3d1608bb044987c4c5e82166304ef8300c103a1ee305ef4f1c610021e5104828236413be0d9f145887cec11760cbb054587a2c1b160c8b0f4d823ac173609bb064d85e043e1a26b10531822b4179a0d5d06c6833324d631f7d047e8300c76a20d4304388240c2e921ee71c58c2dec2e0d28b18fbe823f411261f13053182b8c18060d4304f18240c1a3e09e7066287dec1b8d2531860087df411fa08390bd085ae417720b49068f85c1c16f61ee704818340c58630c031a18c278c48631f13042287cec1516096a9018c200413b60ddb0fed82a2c3d161f8b053587dac3e761ebb0ba5835ac2f1608930f8985e0415c63d5105ef82b44103a09df17a08298c2dde38d1041c85ae45dc138d1840085de42f3208d906cf8ed441182275186ae8ba4276a316b51c3087a94122a0c529ea8c384c18fa086d122885f8c2ef20d1f0bcc820142dde1e51048283074198a166705bd8271a78a30e47172082dec2d0d2451841c85ae447220d1e9828c34243d51205194f087df27f231ee306014be462d6a0851062885bbc13be0dc517a048e462d6a09c50bf1821126b2329910fbe4964616c60b129cc8c2ee41205299184e687b34111a3e918fc68300a5d23080104ed87f6c15161f8b053587c6c14761f3b0bc582734112617810be087c34111a09c11b88c201416c52711840087df4139a1ecd1d088230c2f02088d0601494463efa081d0fe88277c1a3e0a6304f18300a6c23081d1840498461b9a0b6c9d08c7df41916178b054587e2c3e361f3b0fed87b343e260893046182a0c18052fe184e8837446bc20d1f05ef825ac2fc60a8b16f0c7cec3e2535e185a88db824bc308c306014e78615721e5e94f0c7c4c11261ee305318300a5dc31f85068f4db8613a20dd1068f82f7c2fc60a449170c5ae411f13ce1868f827143f0934e1840382dec1af538e18fbe8248c2e460c029070c232410a20e210b98825c417a21ea895b0c20e4157209650f2f4f586180208c907238351c168e0b7b067d85bec1af6168705038321c5c822a6185a485d241682097104288d1863d521ee90b984e1862f3208d904528367a40c31f490f5987b7413ba0d7c93d0c20042d6a1f7d07088c404178a33c1119085e041916098b0bc582a2c1b161f8b045587aac3e361f3b051587f6c6f8217ed055187c4c11263f210541882861aba09cc9f90c5ad43efa0c030661859e412f20a150fac48c8610021f7d07088c4046782178106458262c2f160a8b06c587e2c1a361f1b0f9d828ac3fb617ed055187c4c11262f410b318df04180608c317e0c32344e8137c18fa487acc2ce61e7305944cf0610021f7d0bfa87fd419be340113a08a70615161f1a98e0c232415620cb10b2887b443d5126c186bd823ec16f60cfb040385c1c130e0b490ba48232415620cb1053487ba43d512f4185f68358c112527418bf682a8c2d992b418600823f440820b7b06bd85a1c3dce0b4117208c50619f221418f518f9062d4609029720c300411920d4705a3833ec2df60a07064382d242e920ba1068485cc414d21ea89020c30042e0e0e4705a4833e42ef216a30bd088e0616823d81847e835ec3df60b7b04fd8391c17ce2181867c8fa063d4609029740c31442ee22a810ba44ea063f1a1ecc9540c23f42e0e1f0705bd87dec3dce0bfb048187a341c41308186008232419620ab106e885f4476030c510b288cc0616821ea9047d8b40619f609869a80c300411920891064885cc2620308010fa4821bc14de0d6f0bc082ca41316320186c5828aa44031f490b7787fbc16513401840087d241916082b0bc082afc1651) (ReplayFast.packedGroup 6 0x33cd860185e047b9b1fdb16e6c7e2c2f1535cd867d82a5c7bc939cd847e87bec4d9a09fb05f38240a5d9b0d710bb88cc024d9b09b306bd823ec6f1a0b7b067d82f4c122e0a970bb98794c2d6530cd84518300a419b1f7105a04fd3611920b490ba482c2412e21ea895a6c2a2c3e75334d8f2882ac2469b1fd106584f53612c208e10bc04d53610021f3b065d82a2c1b160c8b06d585e04198209789326c2a2c11b53a4d854582e2c13b60abb10284f1363cea09651a26cc3c41035244d8f6c85b64509b090305dc82d02409b0e1b044982e2c1575378d86bd823ec16f60cfb048b82a5c7b1b3de505594b6367bca16b29ac6c5b541be9258d8fbe825ac13b60c0305a185d0c10892e8d840085ad43efa17ed16fc8263c18321f5d1eb28b8d41a3e25f507118348c3e460ca306018276c1bb617db054587a2c17160acb06e5829ac1036174b0b55835ac3cb60bbb052d879d4182a0e150f6989fd4456a08f90b778351c19f60a071ccc822e414020d610b50879c43f1127f58400820e43f0a2391050e82b44109a08a1052e497d6180216b5047e89ed43cea0c15070a8797c1b3e27750b7788ad411b2083904dc836e468623d81153c82d041a060851048189f645b712775840087df450ea2859153a82a2c3e361f3b0f898278c18062a7906ed87a2c2d5608b906b0826843d992a75840087df413b637590601899642f8209c104024a1d62cc608931ea487cec12b20a8b1bac49ed610021f7d040d8286c1c360a8b06c582e2c191609db064d82aec3e26089304f18300c150609cd155ac358419c21780915ac23242d6a0c15070a8797c1b3e08d90b6a85de41c8e094706a382dec3ef60cfb0b4385d1c112e0cc70f93827e47bca170506fa829442e6a1ea8971ac97947a2a3325040085ad43efa08fd0b77895542ef208f90bcc8310c7a92166306b188b543cea081b060d8286c1c360a8b0f458362c171609db06a5859ac19360abb0601820143e2608c30bc887d0413820acc916ac30042d6a08fd070a8367c2db216a304818279c1bce0be70fbd833ec13f60dc70fa387bec3df20b4104e88a2524aab0c01046485ad41c260c7d07238351c16f60cfb06bd85a1c2e8e09c7044b8281c3e4e09670f7c8a2545fc21fd105e88fbe416821ea90ba08ade415620c1d04168da543cea0c15070a8797c1b3e0b350f6a8f7941be936958fbe8206c18360a8b0f458276c1a96166b060185e442cc60a04944ac5ad43e8a0cc5059a82b8c3cbe1f13060a8ac56157633158f3a82e2c1c353d15846485ad43efa0e23069187c8c11f20c0307238351c13b60b7b067d82a2c2d0e1747044b87c9c10361e75060a838543cbe0d9f059a8f7941bea16d50f6a87be467cb1ea905e8897c27bcb09b3044587c2c2ee525e5840085ad410720ab90f2f830543cea081b060d8286c15161e8b06c58322c15d6166b0be58326c12ca17f10bc08338414920dc10b6082f04100a09cd1ac285bba7acb16b5047e827141b8a0d1f0b778cc942d721eb91f9c8ac9410a235f919324a99616b208a49932c232411fa0e13063e85cc415621fd105e883514594a0b7b0b4387a9c3dce1ea90fe68240c1baa1705066382b1c3d8e1f7b067d827ec128e1e670bfd87e9c19f20c1d0bc18210c1c421e690bd64b296119208fd07238231c19f208850b8285e0c1baa09030f548ec965a020de69592c8e041801332591e28d4942ef20ad91ba24d496180208c904d98384c18fa0e4706a382dec19f60d7b0b438271c112e0a070f938259c168209d10b98832c451b21e510528830743d5225f10509822d41a0a307891e2c23241c260c7d066c821442ef20e4704a38351c16f61f7b067d85a1c17f60cc705038259c2e620ab10fe882f44183a1ea906ea85a143d5a0cf107104dd1618020e13063e8f1142d4608f907238351c16f60cfb06bd85a1c138e0a0704b382d0413a2173106588a3643ca20c13060e4f11611fa090313ec8e112488b0b7b04034e116119208fd04818fce413ce0de704e887dec19f6173106e38261c14a2090518f84d61610020c010fbe8384c18fa0e23069187c8c180609db06ed87f6c15161e8b0fc58372c11b616eb0bc585df4147a33f9047c8391c128e0d4705bd87dec19f60d7b0ffd85a1c138e178705038259c480a0b410490827442f02173106588a36419c21e5106248307413e229d89202c200411921741042885e042e620d6105e8829243d5208711c6c4cfe656c20ab904048797a5bf30add154c4d7e6100e0a0705bd833ec3dce0d4710c04fbe616a21fd105ef87b8c171a1f130f9d822ec19760a8b0f458362c3d36179b0b358326c2eda0ccd06e6828b41c5a0a0495bcc5a4418a2303917c84f5e61192174505e8837d43d521e890b348392242f334311bac8a9e4151616631d3cc7cec11252a798fbe8d1e418060d6b0f458376a68f31f7d1a1888e445f720c02983cc5dcc11160df49fdcca32416812fb984008276c1bb60a8b0f4587c6c2e960d6b15b44b6e62e620ab105a887e1412d60d6b054587a2c3e760ddb0f898224c4a2217e305ef48ae611920807060382dec3ef61687066387aa41baa17049f9cc300411fa0cd9056c82d04567309030f7d827ec17cd3d398600823241c260c7d0bbc8391c128e0d4705bd87dec19f60d7b0ffd85a1c138e0bfb0bc38281c12ce31d905a08274457b1303984ef822ec1ac61e8b0b35828124fb308071decc2dec3dcd2bd98b98832c451b20a510f2887aa4183a0d0914ecc23b418c131d98600823241c260c7d0428883842e620ab1051087f4417a20c1d0f5485ab471b30dd504b44a366119217310b6282944116a1ea89bacc20043efa0c8b04ed85e046cb20c030b318224c7a920cbb06c18362c19360ccd0f90827326cb317391a18499663efa343104f187b0c3e260ccd065d8d1661b160c9a922cc2a2c13b538598f45823aa50b31f7d0535859ac15161e8b04ed822ec18061f1306618d0c2473308010bc08378419160a8b05254e6663f0a084505a88244c2e62169105024da66100a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25530f594b34e3e921f7d0f598300c13b60ddb05ed82a2c3d160d8b046d85d2c1ad6173b0515821ac10f6325312a9c2e542f2a1f95042a831542eee1ec90be487ecc14e62a539ff68ba3264a71eb3057c8814c1bc617e304b9879dc113e2ced15764814e100216b510c98271453da35930ff482ed459da1f850f8082b426b270b7d0bbe82af41c7a2ac3053f4864e13660b1f0ff182fcc2ee5269386008232411fa09b30b6e87f74187a0b73049b8203c2e5e1fdf0b5f82ffc1ae637a307238251c1a8e0b471c2182dec3ef60cfb0b7d8218c1af6174704e38329c10ce0bfb06638259c2e2e0b410ba08214419b21f310b98827b42fd209f505ba833d42e3217050527827e454c62f4310318280c1a0627c305218390c12ba1f330710821c446c632e3057187bb43cba0e4c9971c20042d6a1f7d0b8982c4c18ea0d2306018276c3fb60a8b0fc58372c2f160849052482c842f012363840087df43e760cbb05458362c191609db064d85e0418060d610691831343d992a63847e85d8c3d5a3343071087ae42d8a17c3055982c743e6520638709831f418392fa3855c830ca6f470c010b5a823f419f208f9145e8fce419b2083906dc87f0c184608230b4f82d043ebe09c50fea835ec2ef608fb05bd87dec19f608c7048b8319c3e8e1eed04fc87dfc1bda17e31c91879443cfe25430b8987cec15161fab04b58f5f2724717310bf4827d419ea0ab306428257410c61713055d85af417162a2c9e11c3004100e0a0705bd833ec1af60d47109e4808e11fa2f43156187f0c11f127c38600823f414060ad91ec0833e416820d4705a38e10c10a20cfb0b7d8290c140e17170b98827d42d652ac38600823f466862f43067c823e419b20c2305a087bb42ef61f7b06334bd0e1c2609471c2187dec142e08e299a1c23f47e720903067c8c3243dcd25438b5a87df410c60a630f318e10c19f208f9145e8fce410720db90b4f8350c3ebe09c50fea8fdf270870c0107238251c1a8e0b7b0fbd833ec1af60cc7050382d0410a20cd91e1e4b60e3efa1eb30b898378c3dc609731dee8300c2e0609f29b41c30042d6a08fd0709831f46d7a0b4106bd85dec11f60b7b0fbd833ec100e170707238599c122e0c6706d3833e411f228bd0bcc8fce411b2083906dc8350c10461fc306118de3415660cb305ca85b5c3eee0bcf0b6f820fc1a7e0b1f05cf8257c13ea1f9304e287f543fca1731065885a443ca209ed06ef85f34677a0c1d04368f3f41832087516768363c105617490545821c43ed609a49e7ec7df45f7a0e3d193e8b5f415163e7d05318fdf6180629ed06ed82f6c3d160d8b06b5821ac7afb0af904224b5f63d661fab04b585eec15f2097310bec2f8c10893e7d86cd8236c3e7608ad05be85d341125327d8f5982f34125a1e9b04cd82a2c17161f3b063d85c4c7f7b0be304b94bef61afa2dbd046d8eef6179a0a8b0f4d4cef6157a1eed0b5e85f7a5b7b1f7d046d8336c15161e8b04ed82e6c18060a6306564daf6119209b304288336419f209471f9e87dec14aa1e55066385c12517b0cf9047c87ae47e713f3d86008391c1a8e0b7b067d835ec2d0e0a071c9e4f4f6195a272d066d4d4f62d6616fb0b8b4e4f616823fed042885cc2427b2bed05a04f8f616f60cfb0723823ec1bce0cf9191ec2d0413b209029e1ec5a1419ea17309a1ec7b9c1205243d85bd8245a707b3fed0b984a0f63d6608db0b6d82a2c171617bb055d8e77277bb1f490f59838f4127a265c9eeec7e2c12552ddd8b5c82d026bbb0af304b9497763cc217809ceec5c4c53bb1e6304b94c7766eba1f3a90eec235418093edd8fbe87acc3e2608930f718378c70b932dd8fa485df417520a48966ec2b143d3d34dd8fa487acc105617bb186eca074165120dd85ae8d9727ebb173506fa4bd763f8217809baec2a2c2f35275d850382d2419f6088699aec322c1316178b05458362c3f161f3b043d87f6c66d9215d84de87af44cb92e5d9d768262a6cbb16bd05be4997616520973049587e2c14f5225d9ea68200278bb0b29190082f6a68bb09e305f18e17618060c6304b94c176137a0b7c902ec7d243d66082b0bdd89e765c3a0b289dcec20042cc217610bc048e7660a20b409ecec38641a321ea89acec3004169217490fd088332633b0c0b04b9486763ef61f069f4ec236c151609db17968ec72753b0d8b0be54aa761a8e08f8994ec236c2db60a8b05c58276c2f760abb19b64a27618921f6905be4827618020cf9047c85b6413720b409d8ec7df415b616db06c582e2c1b560abb04bc835e411261f1306618f8762d060c02970ec5ef412e5361d846d85b6c15160b8b04ed85eec15762f2d19b64d07616520c7105244e07616ba0a48940ec34f412e5301d8ff882d7418913fed84648246416321ea893f6c2a1411ea088495f6c336419f133ed85b088fb6109a1ecc9ef6cd1643d992ded844987c4c2cc6096314f6c7df43d6609e305f18bbb61806097305ed8ebb61b16087a9576c38f42ef932ed84d487aa42fa217309676c7d242d6a1fe9040c82ca251db082b0515824ac15160d8b0fc587cec17b60a7b19b6c7df43d6608930f898598c12c6396d86018a5b62dc6097298b6c35742ef9216d8400891b415160c8b143685e042cc60b610449835e419760d8b06d5491b610022ead0fbe4a1b610021f7d06458276c2f020c0305b082ce4189a097904d5836ac2f561e8b06c587e2c16360cbb0b4d8bd045f812ead8f5587cec1af20a79044987c4c16c20cc30b318cf32695b17ab0fc585a6a715b09a113a04a2b613c61f129856c79d43d160c1a9f96c37342ed92f2d8fbe82c8c6199272d8f4582e6a765b08db066d82a2c3d161e9b05cd82f341959252d93268276a725b08db1d2685b6a625b1ed504b4484b615763e2d85c585b6a5c5b0d8b056d4d8b6137a0b289316c375419093a2d8492833e2545b16db05be4c8b61916178b054587e2c3e761fdb10284e0b618023b0104644c0b6191617809016c38e468613fcd84d98f7942d660ab30f2982f4c2ee5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8b04ed82aec4f0d26478f5987cec11760a8b0f4585eec3cf609f304b94911e5df617129c23c7df41b360b9b054587a2c13b608bb13c3c300c3dc6171295c3c20043efa17f5040685cb25b0f1f490b5a87acc2f2a1f950f3a4c61e112e177290c3c20043e920d110f88832b24d0f0d39071c834d2550f16b50baa82292450f08a30f45822ec112534878f6a8921e2e4a08649c43c35746ff528878468838c2610f09b306bd823ec16f60cfb048b82a5c2ee63de5103d48c1e3fa639cc9e83c387411392d0784128adea6a0f0c01050887f84168129078b8382a1c16f609fb044b87c5c4c0f3de504594e81e105628071903c7acc1056092b054587e2c3e760a7b1f7d4a01e15161e631d3c4801e3e920d9106d48a9926ff70b7d06de88c2a77f71eb316fd825cc40a22b4d0bdd4b7ee3d6609db05ed82a2c1b161f3b043d8fbee3e262efb86f1825ca6df7080106bc829e42e4232fb857085e0245f70c01046485ec43f620d4904db4e3ee11fa1707064382dec2df61ee705a38240c3d7208f895bdc2ae411f1337b847e8391c4b760b7b0be98d0f24af708f91aed82d1c111609531a9e4f9ee10460902973dc20042d6a17e5064a87ebc106a0df10fb285ba419421f38923dc2d7416f9387b8b8585dca50f70953048b85aca40f709530b594feee12ce0cfb06a34deee1ba6177293ddc26cc2d0e0d8705bd827ec122e1697196585cca4b770e47106d82d1a53771ea918ddcffb414a217309f5dc236c2efa1f7d0f59828ec3e76171305818fcea797717d304814b2ee2ee63de504e982aca71771f2306918300a61771f5d06c7482ee3ef617a69f9dc2bcc16c52f3b86de8b4ea6e7709b30f738379c16f60cfb048b82a5c72752d3b85be85df4177a34dc9c9dcf7942ee60dd30559484ee140e37db1e11833ec17722a9c9d1dc23f42d0e098719cd82dec19f60e4706f3833e411f20ad91cc8480ee3ca2383c9fedc5acc5fb70b5304814df6e11fa0807050382dec19f61ee706a38856c120535db84d9823e41c8e0b7b04e38225c2d8a2edb865a85dca6db708c90709831f417a209d10f548f08c517a0a5105588351c183a0cfb04b34836e16f616fb044b85c5c7b19275b8b9e837ca76b70b7d06de82ef44cb5235b9f6e85eec14f60a8b0fc58236c12562ced1b2e4856e15b20cf89f2dc356c11b60b3d06be4996e3e762feb05458d37264b7285b0b5a4896e1b2a0b710ba4825a43e0e1f7b0bc34a16e17e216e9062e820d43da52f9b859482ef416f9279b8fa4885743d652b9b9ff68d84267370c010b438261c16f60cfb0723823ec4279299b8b6f85afc117e36110b9f4ba6e2efa0b7d0f5e85ad477ba1fe9182e48a6e3d661f3b17f58d26e15160e3d0bdd825ca51372ced05be4c26e151608db182e4fc6e18160b7c978dc298c4265371b8b5a87acc138a167505be8302c3fc609730b9d87a2c3f75391b840087df411b60cdb056d82a2c3d160d8b0f4d8276c1a960b9b064d82f3418060a630f9185c34115a09cd0fa082e425fd71f3b055d82a2c1716082b0b6d8b3b42ef93deb94f582df42efa093d071e8abaa53d71f7d046d85b6c15160b8b04ed82aec5ed60c029575c7d243efa1eb3102e82a2c3e762f6b060182f6c1b160a2b043d89e725ed71f23053182c4a4ed7093d102e4edae1c7a1e630bbe884b416253d6b921e85a1a5ad71f7d071e8798c2efa08db0b6d82a2c171609db055d884cc18053a6b8b5a859d459da304b0f894f1ae16fa177d1a35c7af477b9246b84f4839343dd9286b8600823f44d2636bd1b4182d0412ba0d7b0bbd823ec16f61f7b067d8391c118e17270b338305c122e0c670b738261c1b4e0a97067c823e4517a3f39046c82b6410721fc306dc8350c10460c231ae58b4ac13da0bed0f98832c43ca20ddf1ff64b4ae1192382b109588b2c2dbe362b045f484ae11920d3f067f8d8ae7bca3fed0b988794414a20b050be687aa41bea0de90f764e0ae1c260c7d04368af2c1a7e3fed0b98832c43ca20c1c95e5c8b2c2dbe3fed0b9887944521535cb8464826cc179e3de51ff687ccc2e620a51058287aa41bea0ab51965c254c2ee522cb846485ad413662a4b0f2887cc42e62081d0bf4833d47fda0b950f2a85b5c3eee083f058f82e7c12be17df0642827143fca1fd50bf18218c2e26244b055d85d5466292a4b8be68eacc7d16088b04a987cca68970a8b06e54912e40962ced1cb98c12e569a082a9025c7acc571609730bdd82a2c11b6365c95c5c36f416fa08db054587eac12d6097b057c8242c472216d3048f4fa2e2d6a1eb307098238c5c16086d148582e542dae1f77058f8257c1bbe09c50bf187f546a16330b06d9836f45afa2b0b932682df26617283d1185c2df42efa0bbd1dee4d42e1c260c7d0bf48f82a52170e13063e8ffb47c170c1d06584b82e119209b31e398882c2dae3873061b4882e119216b504d9831f445a632731f7982fcc2ee60a550f2a87ca4163e17df06ef83214138a0e35101185a44157a087d066e8f3f418320d8e9f79c7df43d6635b31cb98adcc18063f73101182af416fa08db054585eec12e60c630f9182c4a7ee716b5064f829fc138a0a630b894adce3d6609db05ed82a2c1b1608db043d89aca72e716b50fbe859d459da17130f89828ac16060d8b05ed8300a64e720331bd98b34a78e708c904d987ddc17ee38738bb98ffb4404617310fde829443d5137b38f598d6cc41660c6304b98f8cc14f63ddd16764d6ce3d661f3b055d82a2c1716082b0bdd85b6c59da26b39ac9825ca75671f490f5987b7413ba0bdd041f859fc12fa3fed16de85a442e6120b38b5a8b34c45a63b331899879da766716b51199859d4426523338b5a8f8cc6b2608db054582cec4326313384e2884ce3e4608929f19c5ad43d6609730bdd87eec15161e8b046d85cec16fa2193055e82714558627d3053f480ce13660bf305f182c7c2ee527d38fa487acc12e617bb0fdd831ec15161e8b05c58236c1ad6173b063582df42efa2193057c8ef7415d20ce90fc248b4e3e92) (ReplayFast.packedGroup 6 0x21269e2fc23c43ea620a718138d41c2e91285f8b5a8306440cd205f99d385e027f3f1f490b5a8d67c3cea08691be0820ac15160a3b0f9d8fa7a6b3f0c1b070d8e67e3d160b8b071d82aec7d3f0b6304494ba7e2d6a08db066d85b6c3db60a8b0f4582e2c3f16082b071d82aec123637c10449879d43eaa0b629b8fc5ad415b616db0f6d8362c17161f8b06d582aec12360d79044987fe43ce9211f84008c07c15160c8b04158df04127a177d056d8362c19360ccd0f6687c341ac21780980fc7c6c11b60ccd17f7c34b42ef937ef8b5085e024fdf0e2710ce8252257df08011af785a043d0217371a774d7be63de0db706e782cbc59d931ef84008ebbc15ee0cdf05808320468013aef9977830fc69dd32ef9a778383c2dfe3e2e9677c2a2c105534ef9077832dc161e093f06ff8f8ba41df1f490f5989cbc1a520b95042a8315415ae1ed70bbb823dc2f9e0adf0fef87ecc14e6098f11578224c645a1f3b045d832ec15161e8b06c58276c17360dab064d836545f5e086f07088daba5f5f08010fbe8dbec735e178105b085e3412f22741059c85c34180539af840082b843e1a1ec104e6879f4155936af84928ba324d5f081105f08d59c168132af8f8685e02455f0d9515e78276c15161f3b0b8985f8c1a3e0c250551821bc1c222e8c9397c35747a5d3b2f8ba482d242ee2088905a04f4be505e1f490fbe87acc3dba09dd05ee8a43c12f93e2f8fa482ca410560a2b04958e81c15160d8b0fc587cec2cf60bdb053d8b60a505f33cf071e8839c579e0893065d8362c193629ce95e7ce2ec3ef933cf96e787c8c728e39ce96e7ce4b4739d35cf840882f84168139cf8b5e825f2539f0e3d0b3e8efec1bc60d8d1c73830b419993acf842485df4659f2e2d0be548b3e10021f490b5a87df43d663f0f0b6487b241392093d104787c6411320a990b4c8595c2f6e0bcf041785cbc195e1eaf0f7e8e21c19b60adb0b6d8c99c3d160d8b05c5836cc19aa0d2b0b35823ac13761e7b0be582aec507a0c0504f98224c2fc61f4f07118333c3f8a16b505198923c15460b4f0fae8d23c18d2169115478298414920e150b294aa3e42763a3b1ff68eb1a791f0c110bf082d02691f0a710b294923e2fca16950b678c23e14e208a49047cec3c638d3f0f931b8ac3c19be0abf1d87cb85c41b92b0f8fa487df43d66260f0f6e82f74165e20611487ce4b419b639470f4587c0c1736172c9307c20043e921f7d0f5989ddc11320a99062b8373c1a020bfd1c438236c19b616db193382a2c3d160b8b06d9838f41056172b042d8596c1b760d4b0b3582e6c11960abb141e82ca4558e089305de828cc3eba3f771963832b414da0a1d192d4c3de2d6a0c151aab4fdde2dc21f4d05c882ab24eef1f490b5a87acc7a6e0b950bca87e5418aa0ad70f6b823dc3fbe0c3f049f8c9dc10de0d15100b891646fcd32778b5a8a1dc182a1e75048d87e2c3db620dc943bc797c5f6e0e231c96883725f6f3bb7068f85f8c476d3bb7859a82094157225b691dbc5c4c15760b8b0b6d883724b6f16b50fbe8837419b61edb1ca38e4b43d161f8b0441859ac12360c0516c385bbc1c2a0d9f046c85b543ef20e4706a382dec19f61687044b87c9c7bca3fed06fa4f4de638e08010fa4834443e2220dd0fbe8e51c64ce0cfd071e8b6f24c6f08010fa485f9467ae16810f4082c443e220e290494880dc132a0956901bcef5c1c7a218705cd88a1c708d3bd790738bcb466cd33d7952b8b55c6fce0a8b041585cac15560aeb04ed836ec65ae22d706e78797c402e1f1504374cb5e192a175e916bc7d2416520bbd1c4385b6c17160abb044985c4c2fc60de30f718ad5c192a09ce95abce3845e5a1ed304ca8b9ea5aaf0c9506af4d55e10021f490b5a87df41932169906e782cbc1652083506f88259254af1f490b5a826542d2a239706e782cbc2d9e37e71c4382a2c3db63267041587e2c2eaa0b29048d8bd1a472f3217040085ad43efa1eb30bfa87fd4101a0cdf055f82c041902179f170b8dfec722e0e3d053e8e39c1bc63bdd04b9820d41be217bb0fdd82a2c3d16094b040d8366c3e561e75045685ba41aaa08d105c84e45e570e0d7d06cd82ef415163400970bc336c64ce1e8b071e82e6c570d32179bf382a2c191609db140b835bc10de31c6940bc89745fce201796c38bcb440992fe79f4e8af9a6fcf081b046d8b61c57cf20611c434cf9e18e2178091f3c20cc2e6a0a8905f24d79e180208fd0412833e411f21eb90b5c8c8f25dcf1ee71b9d82dec1116287a9573c236c65cf2ba7062e48b9e119217750f9a85cd44f761ea89c73c5c4c63ba0d6c9873cf674119120e78f598276c17b60a8b06c587cec10f6244699b3cfa9c1125236784d987c5c2d2e2cba9ab3ce59c11f925678f48824c272cf0d7b0f7d8c21c6f1a0b7b04fd87c2c13a6091705f38ff6a64cf35a70f594899e3d6616bd19538236c1516179b0bdd8bbec1ad920678b5e835741b1a32a70fce8236c574f0a8b0b2d4ce9e10b20a59056a4f69e3fca0d550f3a4d69e11b616db054582e2c2f760abb12234fa9e3e763bfb05458378c1b7a179b0fb64ca9e1aba365c9153c391c168e337b05bd85bec16a608970b8b8b632414f08fd06bd823ec3df60b7b067d827ec122e0a9705f38f794744e0ab3184385acc13a62fda9093ca41c12913e2784788a41c2e9136278b8c8ba324c4f09870f544e89e428208fc9513c26cc3dce0de705bd833ec122e0a971ef28a71c2ee53027847e85c1c6e8e0b7b0f5185a8c68793bc7854b8981a578f0e110fb74cf1e12720a39069a4f71e180208fd15a0833e43f023b6894e3c374c116531c797638e51c710d3ec792a3832b25d8f1f231c968e21a4d8f22e1145e4eb1e6db617309563c87742d6932c78fa483324510e0b909663c7e5c3d2a09569263c3654132a0a8e9463c3654129d30c78fa9823c46e8e174897a3c20d43ce937478b8382a1c16f609fb044b87c5c5b193d478ba48b51e433a0e269aa3c33ec140d25479396822ea728f1f7d046d85b6c1516)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdab064d835e4139a085906465a1462e322d7ea428c7d24199209bd06ae9a64410025c9105be8302411b660211b8f82a2c19166d010bc05ae4613f20c84a5c8c336c2db6371f1ccf58e4613ea0b75187385a1c3d0e098705bd87dec19f6091705938209ce32169918fa499b04fd21719184198379411661f5305925fa4615d20b7caf48d9a442d696e91a6b0835fca9c20e23314859a463d56081b051d87cec1af21e75044987fe416c562918f4e8819cd9220cfeae48cab9c16f96c91840087d242d6a0d5d3288826f416fa08db066d85b6c3db60a8b0f4582e2c3f160aab04b58596c16760e3b055d8246c18ba1f9d044987c4c2ed20a090f5082da416c61fe30f3a8dc7c17f208b90fc25944610021f49250882a2c3d561f6b068d87c6c1ab608db04e685df4191a0bc1059e821a42f820aa506bc8297c78be1f6ea508c300411920c8b041582bac2cb60b3b1be0826a4cbc217070f8382dec3ef60d7b0b438211c1ace1ee7067387aa41c3a3a270fb79f78487c20b7d0bbe82af4147a53e105a087dc42d1a1f1ca9f0c342410620be8a1f0d9b045d3d7de18bea822d42e6a099f046f830e41ac965e1840085ad42e920b490438823c413e20a5f052e82d54109a0aa50bc0823ac19d61e8b06c58306c113608bb0f35824ec3cea09cd044987c4c2f8209c105b187f8c1b0a0804aa70c3004119208fd1ab39fc842e920b490fb882dc416820d0936505fd8618022ecd04645bd86109a1780a7b0c23f42e0e0a8705bd827ec3dce08970f8b8f79415663fcd0fe98240a86c3175304815f5861bea0bd50bb95b58610e24560a6b0c819cf2c1756185ea837d2aac30871047891586154a0a5ebcb0c2004180216b5067f9a8841c467aa126d0991843d6a356718639fc8414be1749043887dc4154a0b410fb5833ac12420a8b06c58322c10560b2b0bc08df0413220c68b230d6e84180216b51ab38c31cfe420a5f0ba482d2416aa1f7104f88df0416820c2b0f8487a2c11be16eb05b256e862d6a1e75060d87a2c11d630c73f908297c2e9208710552536862d6a0d692750926843cea091b0fc587b6c7afd49a18b5a828d4106a099f046f8309446322d072f1053a86bc4216b52e208287c1aaa38debd50c232411fa093d18638297cd6420d693f9085d2416e26ca18f5485a1c130e0d8705bd833ec13f6091706f385a5ce1433de50b5982d4c12a65b20bf90c23f42e0e0a871ba382dec13f60b5304a987b9cb643236704815ac86119216b51be0830ac3d1616eb3f1087ad41aaa0a1f07128f58415461f6f186f9510411f21ea9041c9fd041aca1735046f5f886d2825e21855187dbadc43080104988959c1c620b2d0bc085d443fc61712b510db3048042093d22108b5fc6f82082b061582a2c3d161eab0f9d85cec858144218fa4835a4e04266c12410c2ba4f88170219dff9be04143d6021abe085ad280431f490b5a9db0419925bc11ebf95f063db666c10fc58246c3ce95bc18b5a87ad477fe43c105458236c7afd43c184008322c16763d7f066d82b6c2db61e8b06c582e2c1bd60dab055d82b541af209790f89829643fc60a390bc053b061472205ebb60cb5fc62da66c1846d82b6c2db60a8b06c582e2c16760dab055d90b0612f21f130bc287f8ad98316b50fb7999045afe17d50f5a9a504c6820a1f05128c37c119254410f549fd06136617d129a08342416921707181382dec12a60847044b85dcc3f7a0be8a9a0cf1fc6d05634186b18bd043e7608bb054587a2c10561e9b05cd8df04179a0d9106565a5061002093d1be08f17c10560a5f054582b2c3ed60ca50552837042ce166418fa4835a4b8820a1f17a08effc15760ae905c585b6cf8830d5d05be5710611920a25186f87aa4a88308fd05b885d242e0e0a87181382dec13f60b5304a987b9c12063a2711b35be06180208c9047e828f4c3021f6f10538289461be35070f548375416e2225b0ba4825442e0e0c87181382d0416f616fb05a987b9c168e09031d1382ee411f16181840085ad489021e75040d8286c1c360a8b06c582e2c19160b3b06d582aec1af209790f8987f8c14721781052c8297c2daa08f1304088d7a89030955204082a2c3e361f3b0449834b44141608185f099c0281030801064582cecec026d010bc082484ce030c0104648204416820d7b047d82dec19f60b8704c387aa416e23e5eb680c200482021e8b0475837ac15aa33a706bc85a942f560bc10fc585a6c414141018400826ac11360d790be088282ec030801360087a2c135608bb06bc825e43e261fe3051c85e0446be0a5904788297ad80308eb06f582b5446be080106008232410e21f7105b885a943d5233a704c385e0419f60921047d82d0277ff16b506b18bd043e7608bb065d82aec15161e8b06c582e2c3d360b9b06d58386c2db60bcd0f3a825541aaa0a5f1ebf828f478be1f53047887dbc1af217990bfc82994115a09270586827ec15ce169c9ebfc26f41af92d7f8b5a8a9fc143e2f410f9d82aec15160b8b04158386c6f821f550f3a4a9fe1bf22c7e993fc200416c232fa9e3fce624744d2c7f92df87dbc4f7e1e8b044d8336c1176089306ae8defe5fde09cc93dfc5ad4185637c1049e8d37c12361f8b0f6d8c5b24b7f08010b5a8d0fc15160c8b041587a6c167637c105e6824f45a7e1e75060d8286c1c361e8b06c582e2c17360dab055d835e412f21f130ff1828e42f0217c10f6087cb25a7f1f490b5a85ea416aa2c3f0f45832ac17361f2d111f835e41b560d8b056d8c5b2447f08010be087d62587f0cdb18b64d0fe2d6a1eab04f58206c1b3608db0f9d835e412f21e750f898f77c6f82093d18b64f77e10020c2b0515838ac3d160d8b05c585cec1316099b0ff182f34147217810be087b04674e093d0f964d37e3cea0b551c6fcf17c14bd28df84b687c4a61bf0987067d823ec1bce350713afce89c74753b5f865282a941b820b5891afc23242e9217070f8382dec3ef616870bc387aa47cbf0a5104b44b97e100209790660829e274bf08f10fa9832241066) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86906be52da6180208c906bd85a1c108e0b4129f087aa2dad30a8b06458c9faead370490415555a63efa1eab0f9d9e5a612f20cc30f895a5a63efa2ced1d35820ac19865248a0b4c20043efa1f3b065d82a2c1b160c8b06d58326c6df609790f6182ce4d2522740a934c7cec19760a8b06c58322c1b560c9b1b7d911a412f1646986ea87aa288d308010fbe879641b0638ad0bc05c1a611920bd1065a87aa41baa0df4afd4c7d243d665ea90f6e82774157e6cc904be5eea6f2920b7cadd4c336c733e16daa5d4c7a2c1c760b62a9d4c7e7410ba1e650f695f6a63e9216b50f5982bcc3de60893055d8996c17160e1b0b6d9fa443ce971a9859e825ccc3530c0b04be506a641760c06bf54c2cf42ef95ea98fa485ad43efa1eb328e49b324b05217e9040c821d4e9920855047b85f3c3f660e25251482cf412fa7329054587aac3ed61f1b051d87cec11261f1305b1836542d060a830641835e4194a0ccd05308367c2cda08f105ef85d249d623610b994c2004191609db193f924a419760d8b06d58326c6df609792294c27343d9a09a13494c5f042f0149298fbe8224c3e26662906c5824ec16c6168305418dbec695a09ccb314c7df41b56171b064d93d246df54a298fbe8356c16b61f5b054587a2c17160c8b04d5822ec1a7636fb044985a0c16c558298fa487acc2efa0b7d3be487b243f662d872fe4c2cf418364fc98f4582d6aef931f490b5a87accd3920a8b0bdd977241b660af30f798d37411260ae9158a577263e9216b50f59825cc40ba0c0b0705821a4562a1f12b4e4c7df4b6921eb2b8e4c2bcc112551c9840087df43d6617f50ffa8337c2dfa0ccd0f8d8226c19360a8b0f458362c10560e3b056d832ec59da08931f9d85df2d9933e9d05709d522e9931f7d16768e9ac10560a2b05458362c3d560d1b0f8d87cec13160bdb1b7d8224c9e93168306018330c11862e5f3da4c323419995b498f55828ec3e7608930f8982bcc16c60c0b0b41825cc5cba36fabaa4c200411b63e9d05459f922f2931eb30f5e826f469ba265b05458224c14763f3abf24c2d8460595e49860587f8adc930b3d05458356aec93081d0f28822c2cc93081118ec519263e360c9b2d24c2a2c1b1634dd056d85df2a4930a8b0f55825e284930a8b06458ee72b89308fd05b38279c1c3a090305a98327288931f7d0b418318c1af256313824c2a2c3d555049840087df43d660a3d05799ee24113216af06bc825ccf8621eaabdc4c7df43d66588904bc87aac13560dab0bd582a2c3d160d8b0fc58322c1896082b0fd582cec2f76166b058d838ec15b6169b04b982bf413fa08010fa492a242f027a8924108df02f513093d2c848216416c54a89840087d2414026c890594824f4191a20a0b644c7d242d6a0a35047485da43fc6178d06d05622610021f490b5a87df43d660cc30bc2944241af21eab04d582a2c3d16082b055587eac3d36179b059d85eec2cd60e3b0ff1825cc15fa59091be0820d415d208e9065c8268485e159098fa4824f43f526ad105b15442610021f490fbe87acc2d067671064982a4c2d261e9304c982adc2e1e09af069f821fc17fe1fff3fb88253cbde27bf12bf882ca4127a5ff105458322c167617810ff18216416c60e3b0f458336c654d5ff1846d8a31c15ba32a7241855fc618561e8b103397342f7e308010fa485ad41ad2083505748237c19720895055585aac15161e8b046d85a2c16fa178104ae8296410b21719052f8287cdd2216d5304057bc610021f49050082684194274f1066482ba4b9e20a8b0f4d85e6c16761fe32178c2db4125a0dccae78c7c6c4e820d2d1f2d5d3c63e9233c70bf587fac15161e8b068d87c6c18560b29049e832342d997f71840087d248ce245710594824f41752757105b18216486e216a119e385e24689617eaa1b8c20042f020c8b05458372c70397571871d87a2c17965bb0a2b8c200410560c2b051582a2c3d160d8b06e587fac131633c70bc083704703976718fbe8bbb43d65667186c582f6a8ce31f49057485da416ba4a7186248cb3c16f95271840087df43e7608bb065d82aec15161e8b06c582e2c3d96082b055585fac10b6165b04ed82c6c2f960dab064d85b6c1af20979103082264ed6271b139d856ec63e920b2905d48e072e7630d5d040087d243efa0b7d0bbe82ba44d0e59b1068782bf46f82093d3068566c63efa693106c182732e3631f490fbe822dc1792268706018360c41414eb19aa38221aed6316b50f59821cc10160e0b049a838d4186a0b7d28589d2c43efa68b1060187b0c167258b0ba58c20043e921eb104d885e243d6d58b185ae9e4c2d16308010fbe833f4fe6150b1840082624ee627f31865c87c04134216a12c985dcc63efa1ec3059c934c28e630c011360832c4100e0a0705bd833ec2d0e08873e98c2d247e9a1f0905a0534c610021f493c98826c41762165cbc98c2424b2630a1d0b2e5a4c610021f7d0f9d832ec15160d8b04ed836ac1806089906bc5d8c610d20b3cab18c7df43d6609db0bdd825cc5b0e2017050d85a0c1b160dab06bc5f0c6151617baae18c7acc13b60bdb05458362c10361f3b043d8b61c53ba0892a418c5ad43efa1eb30bfe87ff419260a930b4987a4c132616730f3982adc1a7e087f05ff87ffc15fa09fd05d9821cc90a26ed11be0820ac18560a8b0f4587aac13d6081b06cd87cecb9a20d7904bc87c4c3cea3ddf2f485bb462d6a46510f5a99b0462da093d06ae9b342b5a33a5f046f5ab461af2080506d585be41b160d85065d87c4ab9a3173b21a85b34610021f490bbe82ea43f527f51059d82a2c3d560d1b0f8d835e4c1a309cd0be083232fea343510f45832ac11d60e3b2ea882a9416c60893065d8362c1b560c9b06bc888fc1399435184d5822ec85815d518b3582c6c8aa21f13065d8362ca8a145518ff1836142f0a080504bc821642f560c8d0fc585a6c13995e518b438261c16f60cfb047385d9c7a0d46518fa485ad4d0a24b9106ae85df410d23f9f0f3a8306c14361e8b06c582c6ca8a3) (ReplayFast.packedGroup 6 0x16cb0be58232c16520e310498826f4d7096a45840087d243efa0b7d0bbe8ca9c137a1ebd0594820ac18560a8b0f458252c3e960a6b06ad87cec2e760e3104989fb642e261fe3328289e6c77ba0b85044c83404be721f90adc2c2cbcc8096b8585b4929c43f120e150b60879c2870b0db90fbc5f616dc420b3caec2d9614135e0d3f0fff9d4143edd6585a4c28295c2dae17373a828255a930b16b53e4287c641b6e0dcf05e782cbc195e0b4f0bf69c7e411f609951bc69f9e419f616cf054b838547bca76f92a025f2162d6a17ed0f918348c3eba64053f8282edc3eee0e0f043b91ae42fca0e1538fc9f9e41aed7f058b5a96414fa0a0b950be78337c187e2bcf38fc8265413b67e7905458367c10360e1516c35f416ca0a0c2f0b6f836fcea0b71f92a82c2654414d65058fa487acca20a2bceac82c7d243d66086f24fc9441613b60bdb21dc82a2c1b1608db0515821ecac0b177d04de87af461b97a05a102831bc2ede0a8f0ba79cfa2a40b0e1104c7588161c220b8ea102c3844191e0e4f06c79c7e4132a3566aa02c8c1c139d6405855f881844a5a2bceac02c24f42ef968058b5a87fa410320c1905519d7e4dff25ff995e38253adff31f492dfc821bc1ade0957043b8f17493f15bf9b9fc94fe41c221eb6b9fcc38443f2d53f9b2fc82f6c1b160a2b07088263c189e2cecbafcc2d3c1c22088eb2fcc2004579e0b01064089e84171d49f985378af3ae3f33c8f0600547e63fa27648b0fcc5b5411b21fa4bf7cc312465ba1f69059453be63ca21684bb7cc2d74101259d8b37ccd73c180146f9abbc823f2f5f30c01047e9b3e4dcf23de504458225c6e760b7b072392ee2d9f30c01047e8245ccf721716b27cc23f413ea16f5187385a1c130e0b7b067d8391c122e0de7067c823e415667ad90b5955de6faf209f5187385a1c130e0d8705bd833ec13f6091706f39bee2faf37a791ef2921e4b8f208fd0b838245ca8f216b304c38361c2ea60d53067d827ec1bce5b20bf3cc23ec6b9a4878b73cc5acc8db25678bb3cc7bec16815679a7dc823f2ccf30b7b044b8f792f4f30897054b85a5c16f60cfb04fd85c1c11f60d872a3c571e616f616870f7394ee4a8f30c01046482d242e92177106b888e7290f308fd06bd87bec16f609fb048b82f9cdf735dd90b5953ee6156616b30be990d82cf730b7b0b7d87b9c168e4bb8b5dccecbc18014bb9867c8913411f153b98543827ec87b143b984ed82f6c15160d8b046d828ac513555b98b8a879d2cb7308010fbe8226415320d011b4c526e66c22092eb8dcc29ac2cd60a8b0f458336cbd730b7d04de9dae29d730da905245dae616fa177d0f5e8d3728d7308010fa487df413020d810f58826c4180608493e5ccd12c13b55cb984d9827d416ea30e70f438361c3ef609fb06cb85a5c70f548b985bd85bec1af60b47104e502e63e867f39846182972be73096315635bce68e720cb1055882f4413a2382ca39cc201c140e0b7b067d835ec3dce0d471af358ce67476213b1ff68c202ba730b51101d5b4e613660e4706a382dec19f608970f938f794fac16939a09c8bfaa92731eb306d98798c45360892a09cc7cec15760a8b05c585b6c16fa1ebd04de8d3728c736c390bbe8bfac11b60adb0f8982a2c1b1609db064d970e647da2710b61cc2004ffb20b7d046d82b6c15160d8b06458276c193670399ac89bd843d996039846187d0c3f397fd98fbe87acc3d7a09bd23248996c3d9a09cd044987c4c11860a83057993562a7b309cd05418224a87b308fd1ba3977661aa617532d9053766b1b20c02baecc5eecbb9155d9a32499766173a1ecca2ecc230c3d9979d9846c85e92b3b30c4925388372c2f9609bd0f5e9692283b309433bac5fb663e921eb30fd482cb4ceb176d98f59836ccfb5166d98b6085e028db30d531b9d5eb6612863e7aad6cc7b641b720902a56cca7043d9972d98400822ec197616bb0f458362c3f160b1b064d8332c139a093104e083232b1b31f7d0f598224c3e2616e30461825cc3d9a0af3064d8b8b42ef97759847e8bb9c79756759857982cf28eb31f6112ee5ed663efa1eb3044987c4c5e361e6326ac85b8c118609733e188c07a9ab31f7d0f598300cece209db06058ac2ab2b30ab90f725a56611fa0947068b87de4c2b316b305598208c5fb55e598600823f43d32099906cc87edc2f9e0c2f071787cbc155e0841070185c6415461f7d0f5997e6459da3a6b0415828ac12560a8b06c587e2c3e760bdb053d8224c80b30a630f318e5b2bf33581933cc82574d9922e9aabccc24f44f3567998464826cc1c4a5a99044987c4ca2322f1b04318798c15c629ed052882b3c91321fd1066282cc44be20dc70be382dec3ef609fb046387a1c134e0c97053387c143d5217cd057682f543f7a1772ad4cc20043efa1f3b065d82a2c1b160c8b04ed836ac1936327f04bc949a418060b390f6185e043e1a2740a44cc232411261f13178d8218c3cc60ae314f682b3c3fa20cc512f88371c178e17c705bd87dec19f609fb0b838231c3d0e09a70b538299c3e0a1ea90be687dd41692170912355a4667d8e0892a48cc224c4a8e08aca88cc2324136608930f898218c14c61e6305718a7b44fda0acf046385b1c3f8a0b7b0b7d85a1c138e08970fc38231412ea08b5065a87aa42ee60b71045e825a2b0330d2f1c968e21c1a5d7019841682b74154659e8a00cc5a1c130e0d8705bd833ec13f6091706f385a5cf7d308fd06ca9c282d7d373e925f4c3654a9c173e98600836544d5d63e984d9835ec11f60b7b067d8231c3e8e0a9704fc85dcc3ec60c84acf4c3574bf5169e9855a85dca93d30dd505b89cba2a3d31eb3051d87cecddd23f3b04495bba63e9608db0f9d828c451be0d7ca374c7acc12e60b630bdd82a2c147572e98f9e825a2a5d30b6d06be90ba64c9a179abe74c7d242d6a0a1b0bad82b6c3cea763106be513a616f63186bc74c7acc9ed20972b474c7df41916178b054587e2c3d561fdb053c8330c18054f698fa485ad43d660a0b0605879d47cb6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d5052f87d4c199a166d0b8c833fc3fc617490fea85e142e0e2907046f829e416f61fd30bcc8ba0496d16b758fa4823242d6a17e50bda83454142a0815063c8253c14be08df056e8c9fc1916098b05458362c14d608db051d87cec1456086b047887d4c2efa0b7d0f898224c16520a3d0fd4824f4157a0ae304d4835fc16c608050b7c85f8c19fe1e9d0b8c979442e9263d50f5485c1c1aea0b090be882deced897fb5a7da8362c131667b4a7dac2b6c16fa0bbd241859ed61b560c9b3ddac35e412f24529040052ed610021f490b5a99854a56a0a8b064582cecad6a0d8b05f58286c15b60cbb0f3a82df43e260bbd0fb487f8c18921fcb05c582eac1af24ec104bc55ad6100217cb06d58292418920d7904bc837046fdd52b58fa48372c11b6289cbe5ac2004d16a0d8b04c585f2c1b560a490624825e418e237eeb45ac7d242d6a0a1b056d832ec2efa1f130449821a4a0921e74bb9adacd4a9c15735841582a2c3d560d7922b8825e2d66b4019187352cd62d6a0a15040a96b4414bd43358fb79fd54129e1e952ffc9d4d6bdaa47d4aa9ad6f54f7a965358b838ef6411fa1707064382a1c6e8e0b7b0b7d827ec112e0b470f8b8f79419f208f93d6c82aca8c6b09253d1ac5ad46c2263a5252a8201c42764739067c823e416f60a1f04cf820e41af65625046f87f54806a0a5f06aa87f943cea344d06b2500d61802244d047e57f5610020e0905ce85e0415820cccb3eac59b4199947d58b8c9ef5615ba4be8adeac2b74c9f16bd5867482df297ab309b06455cf5610020ac1064658f5611923611040e8201c140e26c105bd833ec2d0e0867044387aa41692359d0f7485bb2a3ab1ea905a485d241a1220ccaf6ace89c3d4616a30f738379c17ce0b7b067d827ec100e170705238391c130e1efb187382494e9a96cd5be988300299ab475904005d356180208c9056e951e42e920b4919b48f71c18420d0905d08a6ec3fb17f558b5a82624c62a17e5060a8385411be0a5f05ae9b95414c2761538aa8e89cb42a0c8b04c58249415160d8b046d828ac2efa0b7d1be0824f41afe63a5370a5c5563e925c550594828ac1b16098b2d0a5b956ec2a5654a72ac7cd42ee57655a32a823f2acab47952e2a916528cab63a5252a8e8b4b5b208f8a52ac391c1a8e0b7b067d85a1c140e2b9aae2ac2324136609a90fa982494f12a71f9104e8391c1a8e7ac505bd833ec17a61687044b87c9c2ee61ea91ff68f79413aa3f5ca3cace89c3dce0de705f382dec19f609fb0b938261c152e1efb1ef28819c19fe092538fc93a528b2b1f490594820ac15161f1b06ad8236c3e7609cd0bbe8224c1a5a0b3ca74ac7d247fda63a506bf972541652082b054587c6c11b61f3b04e685df41a5a0892ae4ac23241352093d0f5498d042e6a358d050f5e256119209b306bd823ec3df60b7b067d827ec2e4e091704c382a5c17ce1ea91ff68f794744e17350f9992c561bea0bd3298ac27542ee56315b50a97452862b09312a629c312ba2b0b5d3b0a87d241652082b051582a2c1b160dcb0f8d8236c13160b7d2f0a82e74fc2b5a150f6657856b42a0c48b70ac5af419fd4e15b2ec83122ec2b09bd05f897242cc2b1f49057485da494e15a15955a82002d42b1f490664826a4124a08010fae9ef941afe093d17f585df4112608db056d8847c15160d8b064585f2c19362ab5200ac2004189209cd0f508caba9fcb0987067d823ec1bce71f913af5ef962d6a09953ad28819c19fe081d2b728ffb42d0e098705bd833ec1c8e08fb06f39c7e4744e63391af3823e4ac4a0a1f04cf820e411be1f55040485d943faa6464ab72deb94c74a3a2727325eb96100208c90b5a82984e3f217e106bd85dec11f60b7b0fbd833ec100e0b0706238319c130e1ea90be89d924143e1f5522b28237c2e6a7b65046d82b6c15160d8b064585f2c99897b6585be8cb74157a0dcb0be582fa415160d8b04f88596c19760a5d0f898263415c616eca2b2c5ad42cca08090b449724418920abd0be582fa41b1617d5050d879d29ccb16b518409bce4c672080705038267c143e0b7b067d87d541af60d472b12823e411be0839040487f54789964659a26879d288cb08fd10539c7e4c74a3a2733d28c204100e0a0705bd833ec112e0d47058b8f794a74967a5847e827d47fda168705bd8391c122e53a5b0ac823e2c74b1ee706f39f69616f60cfb04038261c573575a5846e8829ce3f272a530d28e89c3dce0b7b04038d844914961a58b5a9ebe4454e2ee721128d79c14be08df04cf829c416aa0aa50fea8c2b411d572a5847e827d47fda16870f438261c16f61f7b067d8245c1bce3a2705599a56483b216b2a452ca17c19fd70a5847e826cc1c2616870f438261c1b0e0b7b0fbd833ec13f61fe7048b82c9c104e16971ef2822cc3ea61f8304a982c941346177305e187cd413c965258b5a8345414f1792585588c70418a20b40a492c2654169d71258600823f4745a08f93f12c2b6419b2284cb712c7af412e54e259ff69d922ec4b17f30f8955896180208fd04928e8b4b44b08f906dc826e464797225848b922e42e2d62259c2c8336a844b08fd041988b9cb04a0cb3055982d4c3dea090306dc823e2b04b0c010464823f4122e0d1705bd87dec2d0e1fc706938389c3d520a8911f38379413720db9059282d0412061f53367c85bc42fb208f505325b7163d6609730bdd821ec15160d8b0f9d82f6c5e5a5569044991124ece161c5860082de413720a650b7882d029d8b0c9b04e65db1611921687042382fa43d517ac5872382d1c16f616fb044b85c5c7bca1f32a162c7acc2efa0b7d069e8c672998b301d19f382922a98b0801062482924114266d8ac62c26f448f568c5b40282a8ca18970c58ff6838c2a18b5d853d025831615e6205ca062c391cccf216b2afa2df2e4579d6f458f59995141b9e1fb305398af3c13b60ddb0fed82a2c3d161f8b0fa58356c11b61f3b0b9d85e2c2efa32a73ec25951610021f490b5a9a91411b60cdb056d85b6c15161e8b06c582e2c1056) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7b0f738389c2e2e0b4104818340c13b2479d05458206c5b0e0e15276e8367a93bb30e73f6e5c776180208fd044b8f8f4152d7edd9ef282b74739a6b9ca76ecf7942ea61f33057285bc418c97add8b5a823f4136608f907238251c1a8e0b4705bd87dec19f616fb06bd8349c3dce0897071387c9c190e3fed1746828642f8a475d1ef29057417a61fd30bb98240cd83a495ca3aec367c96ba098f056e9b35296bb16b50fae85b841c2a2d87040d8286c1c360a8b06c582e2c191617cb046590c52b2bb177304819257613aa1ed90fd2833941be9415d84d99eb141aa617730f9a837d41b4a09e4b32ec5ad419f22d07047c92e742f320d1f041c826e41b720d9f04e28fce41c2a2d870b778206c18360a8b0f4591e742cd61663060254176180208fd0b438261c16f60cfb0723823ec1bce5a25067c51e763efa09db12c68b0c2d73b4f61366a52e7611fa0cf9047c882743db20db9159c57676b42a4cd51b138263aeb3b703904005567613b62e91054582134b33b1f1b0f665a6765d220a8b0ba887d2ce189619db01c87df2833b7ef90fa45fa761aba6f6caf4ec5c1c3e0e0b7b0fbd87f1c1c4e2486a34ed0a742e0e1f0705bd87dec3f8e781d07138d21a853b09490ba485c24111266f90408984741af60afb0f6a82dec2df60a2706138921aa13b08fd070987c1c190e290727b087dec2df61fd306738205cb892084304d15ac761af608fb05bd833ec122e7aed1de35f4763efa345d0f595b47618c60c02a68ec7b8c171a0d6caa8ec2bc46259651d84439b3528a3b16e30f895e47616f6080704585a47611fa09b305d187e8c59b9611d86008cc0411917e1d8b439587416f60851040382ac2ac3b0c010b438261c16f60cfb0403823ec19620dd105a0588762d1a0e20a10edc064bcb17c1d8712829442e096c1d847e826cc3dce089704818234c2ee5781d84d9835ec112e72ed337c9aee413aa37bb14835ffb63ec674ecaff6c3004119208fd04d985f74107a0b370507822bc137e1eff0bff8293c10be1f5f040f87d4c2daa08f1044e8239c19ce0ae705bd87dec13f60d7b069387b9c1a2e0927053282f641bb2090305a087f4c3e1217b937365ebb62e0e0a2704a485b9410c972ed846485a1c3f8e1ea9187385c942e1227ef04325d3b613663de513ad85dca89db08c7066382dec3ef61687060393892a1db1f7d05b18300c48b20a3aafb6c9114a3f16f6d840087df4e6da0899064c8373c165e167935b6d1734ecd94b6d86a8927a2e6db542d21b654db612ea0ce5043250db6de5a09893f368818411b60adb0b6d82a2c1b160b8b04ed836ac19360abb0f8982734d0da1eccbf36c5ad49f5a752cb736c22cc2eea0be4bb36c7acc3d560dab05458362c15b60cbb0bbe82df4c18a0892b136c7d4c11e2169d04738339c16f61f7b06bd85a1c3e0e30e7337c85d22d0db08010fbe89c44118609a106018360c2cf15fad846d9f0c4a6594fad840087d242d6a1eb30bca831542f921fb30539952b4102a79ad0f9d832ec15160d8b06458276c193633ed1ac885e02f35b1f130449906b415161f1b2e1c8cfb45d2141ad840087df43d96085b0b2d8276c143a5c39044d8326c2d361e8b06c587e2c19560b5b056d85eac2efa0b3d17a08298ce79954ad8fbe8b61c10360a1b070d82a2c1b160b8b04ed958c41b560abb3cb48300ade5b16b52196934b4131e0d1516c38206c14360a8b06c58322cad69532d8fbe9e3349bb1432d8b5a8313c40c20d151f4e534b62d6a752d8f59924b41a2a3e9d0bbe82df4edb2774ca496c5ad43efa69390f898224cb85a08db056d8fa7415160d8b040a8216c2cb609db0bdd836acdb9a502d050e8300c137a6038ae16c7acc2efa0b7d057989e6aa85b1f490f64827248c71782d8f8387dec19cd682d84fa8c39c7ad608b2a816c20043efa08db066d8d87415161e8b0f658216c2cb609db0bdd832ac143a6dcd39e6c300c7e421f4304618280412120a5cb6e6c7df43d660cfd063197b3412e545cd8f55836ac15160d8b0bdd82b6c197661cda16287c4a839b0c8931c88e97abd9b1eb3349c9d89410021f7d349c87af43e26089305be82f8c2d0608db056d82a2c1b160aab042d836ac143a16792e4885a84197178cd8fbe82b6c2db60d8b05c58326c157653d8a066c7df49ab20c030f898ad3413b5774dbaec9b714ce9b0a8b06058b782f69b1f7d0f5985ff43ffa0c93054985a4c3d2609930b39879cc156e0d0f0b87826bc1a7e087f05ff87ffc15fa09fd05d9821cc866a73f53e2682574f49a464d056e9f2d4129d464db52685ad2f49b16b525269a9361a2a424ca526d893415ba408d04a758936976a424d856e8253af89b790d3a2685f94911a28c6ba26c7d242d6a688d0bda83454142a081504a78297c11be4b8d0594820ac15161f1b06ad8236c3e76089306ae85df4167a0d2d04e652e36119209a90b8c92cd41aba08f10fa98819c19fe7e8d0bbe82df4147a0abd2f2887aa4161217350be882524716276c4bf46c200411b60cdb056d85b6c15161e8b06c582e2c19160b3b0b35836ac19360abb04e68cfb43e2617810ff185f043e1a09c10b3c96ea4130a0804b446d4234911b0b5d3e5a90232a11b094f1033920c2811b08010fa485ad41652082b051595cd415160d8b2f488372c3d5609eb040d87cec13162f4106bc825e43cea33a7056a85e043e4a16a10bc45e4363e920d69066483574100208c90b5a9afd4f7ea0d15050a8253c14be09bd2e4882df413e20c09046d82b6c15160d8b06458326c2e32178137fa82d242e0e1f0705bd87dec2d0e0ce70f54835c4139a0b0d0f86835fc3ea61f3d0b4e5bfd6cdf20be106bd9fd8416f6170704a45efd6976a7fb504a75afd62fca4bb514635cfd614c20d5d3efa92f5464fd7df5b5ba937d413c2094ea6fac2624518e0add3cfa9b5a411b579f58bbe82df4157a327f0fa485ad41916168b04c582a2c3d160d8b0f5587dac10360d1b0f8d87cec2e760a2b0f8982ca41352086905d4824f43cea55610552835fce7aa) (ReplayFast.packedGroup 6 0x55138b5a87acc12e654131d139444c3e260db504855444e1bc6772304975044e3d661ec50412828943e260893066787d3c12c63fbcbd09c5ad4ee463fed38fc93d8c4076092f066782d44138a17e306225304e2d6a0dc52f9c5504e2d6a1eb306d985fcc3e260b1306e282d8ae0273c450bbc5404e2d6a1eb304b987f8c138a4938b7f1c26542d461ea32ef155f8e3d660c8b04c582a2c1b1608db0f9d821ec2efa0b7d058982bccdc495de3847e87c642cae17b705e7820bc2e5e0caf0f578333c3e9e09032e3e93f943dce0de705f38ffb416f60cfb04fd8391c2e4e0a970f7d8f7949ec60a2f1db59338c151608db2e71c5df4af320b7ca671c23243d6609b3041582bac2f76097305f985dcc17aa0df5045a82cd43d5209cf04d48c3da9ec70c010f28880ec13a20b411f9c8c9942ef16b63840087df42fea1ff5066658d8e2d6a5ca30bf2831d4136a17b5068a83854182a4c630bbe9258c16f96963871e89daa92c708010fa487df43d66693938dc97ae4b18a1ebd0f8985c4c151646491dee8348c3e460af32e168faecff0676710fd48226415320804a631c236c15b616db05458362c1716096b064d82aec3e260e233fc1820043efa65050f8c83264153216570bdb82f3c105e172f065787abc169e09cf0b6782114199e0b35055c82094eb4776a338fc835ec11f60b7b067d8391c2e4e0987054b87de47fda3de506fa87b54174a7894bb51c26cc973a505d07238351c7fda0b7b067d8349c112e1f271ef292c5482b95ca3a0be9e48ad9470bf10ff89a28ae947080104509710ac94708bf2251c5af441ba42e906b65a28e10021f49046d82b6c15160d8b0645820ac2f96341d0bc05dc8e17ce63a504fd87bece3f17b23aa9190ee42d6a0bc52a918fa7413b60bdb05458362c1b960a2b20ce5d48e103a4464aa91c5ad4178a2f2d3f4e5e48e100264230415828ac15160d8b06e58346c3e3608db295a8262c14920c493fc185df416fa422332829288e139a1ecd05e087a842f014223840087df41a021efd25e182b3468d60c8cb211c20043efa4cfd3fc19e10c3e3216570bdb82f3c105e172f065787abc1a021efd23619af0ca8f947c3be188236af78716b505e2985f2d78773c325e1c2e74b3b173c38fa487acc159a41c320ce8292411b60cdb06d482ea415161e8b0bdd82c6c191a1ebd0b5e825cc3cc63b2ca0e1c2f2c2f961e8b06c582c6c15b6177d049e832328d870b7d25388236c19b60adb054587a2c1b161e9b042d8596c2f76097b058d82e6c2f960a4925218388c15460b4f24929d50c124a4b4338fc9b50c14e216cf050e87d4cedf21f9d04e78334cf58a4b9ca5a1db50c13520a710b6787d4cf12a76f904e75b50e3e920bf105945d50e3e92094d06c6824bc179a179d04ce9d854edf20b2904e7826a414e20da905d485b3c3e5a0a2f0fa982494d486789538fc5a90e124a7654a521c5ad4139a1ecd0f8982c4c1b6a4c42ae21c7d2416d20cd0a621c7acc2f3a090b04b98798c191978438fbe9de0cca0a0b7d04e687b3416260a833ac15fe0e10021f7d0bfa87fd4159977838b5a87df43d66650504e687b343e260b1306e282a0ceb06177d20ce834b415e64ba905e55d60e100208db066d82b6c15161e8b06c58322c163617cb05249005417820c8caf41c7b341626401505b15da0e3efa1eb33e4185a4c3d2609fd04398819cc8061fe305be8993416757c83840087df4cbfa0899064c85a64195e1eaf0f7e82ff488060e2305518328c1a26091305a7924949fca71f906bd823ec16f60cfb07238231c2e4e0a971ef2935f42d9e560306f19540c5a760b7d1a2590672aa071f490b5a8336c3db632670f4587e2c2eaa08eb04dd8246c3cea0ca5045299854691e0b28ab01c7acc1366640305be8236c15160aeb059d87f8c17e60a0b0bf985dcc1aca0bd504e782cd41be96403a77e87aca88071eb30f669c00c1816166d3b7e5c00e13660b7d046d82b6c15160d8b059d836ac3cf20b4f38fc835ec11f60b7b067d85c9c152e0d8d0ff19dbe417e609cf0bb987c54166a088b3ab0597f63efa650504e687b34a3fa08c30b3696bf2a3fb1f7d0f59827343d9a08c32d7e93bf6181676fd8ff182cec15160dcb046d90672b5fb08010fbe82df487724a71046d8300c3d420a8b04468c0b299fb0c9b054d8362c17160adb0fe59e9f2b1fb3ded056d5a3f6180247391d1d89b1c1c8e094706a382dec3ef60cfb06bd82fec2f0e09673ebe82d0413a216b90b988c6ec7a72090512f85f5f619b26648aebec5e043e1a0acca6bec23242daa08d906fa87de4116a09453e0e87aa292fb327f28be5c5f69f920b3ca8bec5fb4c2fb0aa33f4e505f63e760cbb055d82a2c1b160b8b041585f2c2db67a7da0ce82df2b4fb0aa3193f99ed294fb08f9201a833e2a4fb0d7b3ed2823ea84fb35471b085f1f63fa231baae3ec201c42764c7d85bd87b9c744d547d9b1687d22c8fb5a15196e511f63e821f90bc3ec7df4157e2061243ec94b41805707d85458362c15b65eb8a03ec7d74ca097fbd9daf82002bf7b1eab0f8d9eed29f7b178b193f5def62d6a0a1916c39fa748492081aaddec2a2c1b160c8b04ed8326ceb3963bd96c39fa74dad2081aaeded3354eb396dbd9d1387b9c13ce0de705f385fb43eba0b7b0fbd833ec13f60e47051385c9c3d2e0dc705938261c3e8e0a970f7d8f794a57a0d9f152985ad42f8a4b5ca95ec3004119216b50fbe826ccb27a17790bcc85b6411b20b410b7787be412420dc51ea48218c2cc60d6304ef8ffb45d1a16e117488300cc67a09750f9a85cd42ee61ea906a9832f41be5633d84d9837d413aa177305e98300417ca0ba10fa28347ce5b228acac9ec30042d6a083904dc82de415720b41068f85d04138a3431231e833d43ea661c4a31ec7df45d1a16e13e1e85b542dde28751bac9a67418057c3d84d9837d43e6a08e50bb98354c3f49643d860085ad411fa505d0bf69eb74107209b906dc82ae41a3e09c538ee92774131e0c19332e8391c128e0b4705bd87dec2df6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94706a382d1c16f61f7b067d85bec2d0e0cc705038321c4076170505a487ba4c8d160aba7e585d3a81570a613f4e838442e9d6f2ba0c587ea4f9160930ab95d772cf6560a6139f95ecae80561e950492990ac2e32552b05f782bbc11e2174924958221c84fa17eeaa95d14ac12fe774aa295c7944dc5608f1062f9dd2a92571eb32ff9927cc46b6177d044982bcc5bf56e2b8600823242e9217070f838221c16f61f7b067d835ec2d0e0bfb0bc38281c96da17310f5487b4416820cd9310e590ae11fa09b306c985e4c1c3e165f0b8c823c47a8e61f8a015d3f2c1b2a5ccb37e5d7fcc654d4fcb8f59925f41916098b2bf182a2c1b1608db0f9d821ec2efa42c5044982bccade55dcbb2a59d72c1b2a55cabae5c3844f7e555cb8b5a9672c142a6cc92c145672e11fa09b323259732c124a60cb06d185e8c183e097f047f85c643ca2081d1b088301c140e1f7b067d85e9c110e0dad05d685c742e915ccb860082324175e1e6f04b7820742e320e2518409f8744d820c0720658281ac19709253ba55032e3ef60cfb0bc38221c96da51d4bba5c3004119220a7388585c6497d2544105a485d24744e1f7106f382d0419f60d0913135352e3efa1683064187a92ca971f490b5a87df43d665ff324f985df416fa08930f8982bccd5e62f3b060582ea410d2558b21625192e3efa08fd0f59826cc1b260b93047782dfc1c3e682d04929fe2c15fe5ff324f985df416fa08930f8982bcc18160bbd0b3691924b21646e8bfc5c23246c22081d04038301c140e7e1d05bd87dec19f61787044382c5c96da0b490ba4822cc3d521f710bba827a496d1558ba37482a2c10f61683064187dac1b161ea504d285dacae15418b8fa487accade60db305798224c11760abb0b5d8996c3d160b8b0fc58352c2db60ccb35ea9dc2af9171f4b04658332c15160b8b0fc585eec2db616bb30e65622e1696174b054587a2c11b61f3b0fdd98732fe1708010518824c41a4216d0bb85d9c2c1001570b8ff283492ce170a31223e838c2f6171eb30f898fb74e5a617f305fb879dc16ca081d22855742e3efa08930f898fb74fa3a40b90ff15142e16ee1fd123985642e15060cccb485c7df480b21eb2b885c5c1c98fa6534b085ce89c6bcd410bbff98224afc1709b30b8285a141bea09f90fb18bb6acc171f7d0f598236c2db60a8b05c58276c2f760abb0449901643e255c0b847e826cc3f46097f047f87a7c3ca236110fe88201c89da0b7b06428271c12ea691cbff9df4743e255ff3846d85b6c15160b8b04ed85eec15763edcbdf9c2984f78608ef29f99cfce1aba4638a9f9c388cd18963f38fbe835e4d2d23e1caef9d99c45e596df3846d8336c15161e8b0fd5859ac2df24c12acf9cffb4764a67a4a4f9c2aec7c5a3b5aa8f9c7af4ece161f38464826cc14aa16550f779e764173d76f3ad0a9d672ade76af3059e82df416b61e8b066d5abcedc92205ca579c348415a172f3b17987acaa5e70a8b1d3c58bce1056092b054587e2c3e760a7b38795d3ced2720892aa79c7acc11b616db054582e2c2f760abb3879dcb4c12e550f384cb837cc2ee540f395e78f734b4295f73840087df417020899064c82a642d3216570f578340411021efd05fe9c14cd7a66d7304929a5cadae716b50bf287c54152a09cf0b678c3dc16aa308eb4b9c5ad43d6609b33599836cc3ee64c130fa79c1cc138a0d13066798d8c14c23a3b109d89b1c7fda0e4706a382dec19f608970f9385dcc7bca7069065a8fcf46376173106fa85ae41a0a25f0b839c5ad4e36609b5070a830542d9e09cf0b6a8236411920c31352993f94d5a63fed066788e443f0a0b510568835a43d520a513e0e827e42e8e1f4705bd833ec100e08fb38fc85cc2e3670c3127f28ffb4f5666363141e82984169a0a2f06e6884ec1ada49b8bd59c244cf1661fe30436912cc145e0dcd3a5982984169a213b2e9c82db2e9670c493a518363416d944b3841688b3af16717e3049782f34ee660a2f040e98ce414c20a4906249d50c191a0accbb99c7d241c7a3b2d0b9682e443e9a4eb8b599c7acc12e60bf32fe985ad4b26609c506e28344c199e1f4f31b193f9414c23fed3019564ced8661f4f351998d8c2e264033053082d341ac60ccf0517837341ada092f3b9192954a4fa35e6b519c5ad43d6617f3050582f8c1aca1e7520e98333ad8674fe51ff69a0cc17c60ccf326989b1c14c27682b419d8d8c14c240330667980cec9a626c6a019c5ad41c6a0844afe9c5ad418ea09b5070a830542d9e09cf3569885f4199d6bd38b5a87acc822660d304b982fcce5a60ccf249299b4c2d6a1eb33b6987d3c1b8a2f410f899504c14160d650f3a9074e139e0d55059a82ae4eb4616cebb69c5ad485a666d3870a830542d9e09cf3569c2cd4157275a2b969c5ad4138a0be30f8950b4e199e4fe51ff69934c4d8e0a6122019728ac9a70e4706a39b4e416f60cfb0bba8225c3e4e4ce2b069c5ad43d660db3260987d3c924a615306189554c138a1fb531a9838f476d61fe3050e9b14ac6a70a2f3a899744c125e6363040e82984c67155538f598224c92720863047985bcc145e0ca5332985b3ac2a716b5063a83854112649390b678218c145e66538b6a82364b4a57a53864682732b4a74ef93529c231c198e0b7b0fbd835ec3dce094738fc9c492d8a71f4906c6821743d9a0ccd05f89d28c1b127f1306465214e9fca3fecb829c7acc1c4641133549825cc9f266b933bc953e4eaa260a2ebbc9c5ad4c6c61f130530827141b8a6fe2b5c9c5ad43d660ae30bf98282c1bc60be304978333c924a3a270f738279c1bce0b7b0fbd833ec2e4e0dc704c382a5c7bca5693063a8bd043e9e3fed267155a4e1aca09cf059a82ae43fa216c4b549c7d242d6a1eb306d99304c3e9e4f13249c8edac1c7a09c50be287ed4a0260d8d0f6683334143a085d05f883624e9467f13859482db41c5a0c68a789c28bc924a3a270b5187b9c1bce0be705bd833ec13f6080707238261c3df67a12ae89c5ad4138a1fe33a89c3634f691) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55051a835f61e2d6a0c1905c798814aa69758786ae90a1c930e458785309fe0cb30f1f1b383e8326a930f518738c3d54d4171d51878b5a82494bd0e74870b9f57a1e1ac62e9b046d8336c15161e8b0b2d82e6c115a172d06c89a58ca50f340105f882172850f081b048d82a2c3f161edb2f5c5d21eee464a55293e8e8b411f235e72b12900d42e3e0d5f270385e7a810f5707053094fccd00a095d358398812ae0f16b52a9a82e3c18321f5d3583c7acc654e22670b5e8819c894608db066d87b6c1b6617e3054587a2c3f166df30b2d836ec1956091b0bac94ea4ac0e1ed2bf03c7e6411495e07bc9283002dc0f67d505be5381e3faa5606bb03c2074469956079ed385ad2cc0f4af304005181e3e927c0717cd5681e488a0866b503d982c1aba45fab903c2494ea4552078f8482c24c239420792a487c4af80f1f7d0bbe927cc1a7a08930f898b7ec2cc63f90bc03c221c169158078fbe87acc1806767133a68276ac00f171935f45001e112649191dde87ceadff70b5d2afd53fee180208fd047c9f89419f147fb84d985dcc12a67fecb5fdc322c1316178b05458362c3f161f3b043d87f6c1126690b0f89557eef3f6660b22fdd24e4b9c579fba0fd8cd74b42a4638a4fdd306c2d1d71fba87d8595ce1f641fba31c968541916098b2bf182a2c1b1608db0f9d981ec10f6177d21628224c18c656f2b17dc23f43e620807050382dec19f608670f738351c744e08f91bed87f0c18460cecb87dd306c10ad50fb871287df499b67b3b2e3d833f492f6677b2ff988372cef71eb3231c968541916168b04c585e2cafc60a8b0f458362c3f1608db0f9d85cec10f61fdb05be8224cfa3a5e48b4bdcea741975497b86c78293c1a9e0e4f0fc7921eca7761f7d04ca971f4f8f65ff324f982df411261f1306de82ef42cda0a83232483332f8f776bb0427571ee3efa7bbb3fdd981ec15160c8b04ed85eec1806707b243dd3f2c151d707bbcdd96854b1b1607b846d87cecd7757fbba75d828fc167e0d8f06ef826543ca253bb25dd5eeeebfe649f335ddd5aec2ef94bbb8bef82074c77553bb8530918e2c7771f7d2e3e87cc43fa20b1f3cdd87c4cad7609e3243e85df2f37708010f9d832ec46c60a8b06c58280419c209db064d89c44c6c54ebbad5d9f96aed7748531b0855aee3d6608930f8982bcc8b355abb8fbe8236c15b616db2ff982a2c1b160b8b06458276c19360abb060187c4c118609e3245d9f8541c9d48bbb05d9f854149d50bbae3e87cc2c1777e1506a787e3c109e1e8f04ca9214ca3f25c7d053087b32f67708010fbe8226419320bcf0b97832bc3d5e0d010f7e82ff4111e0a2f329282d3cb2764925281d564ee14c271f906bd823ec16f60cfb04038231c130e1f471ff6928ec19b60adb0f458362c16360c9b3d29528ee119216b50bbe82df4cfb6092f28fc9d92413f217d10f54826a41baa7c1d2b7982364edb20e150b67540ee97b6177d05be99f6c125e6fdbbb91949f494aa3a27389259f6e3d6649f306de8224c15e646e8a5edc7acc11b60cdb056d85b6c3db65ba9054587a2c1b160b8b0fc5836cc1696082b04b582bac3d36179b042d8596c167617bb04bd8352c1a56166b047582c6c17360e3b0be58326c1576091b2fb987c4c2d7a485328ad87f8a99b708010fbe87acc13124c1b044c832641532169905e785cbc195e1eaf0680822043dfa0bfd05179f06cde361fb92f2d9d7e42e327e5b046d82b6c2db65ba905458362c17160db3059d8392c19360abb06f087c4ca2b61fe306c687b32a2b717e30497971f46c217e5bbdd485df2bcb71f49234d829846a0e0d7b047d82dec19f608c70fa395e6c3d0a09f93e2d9bcac2ef97c5b8fa48236c19b616db2dd482a2c3d160b8b04158352c11960abb354d824c411260da90b488218cf13627ed046c85b3aaf371eb33ccd8236c15b616db2dd482a2c1b160b8b06d982cec193608cb055d87b34e18a1f130f3687f8a8b374e9b23745e66e3e92177d05be9062c1992588b3e4587ea4fe1651e905458bcea9d371eb306d98302cb7520b7ca34dcc37c61ce0add294d5aa6e3e920b290fa89dc2aa537710b0ba4821c4d2720893304d85b3cf1365ba923749126e3d7a0b7cbc4dc7acc15e616f3047985df4c44a1ea4b04dc23648df254790b518f602de3716b505a79bdb414f20a6104da82854102a16cf04e785b54136617190f289586c199e24310bf1824bc6c22080706038381c16f61f7b0b7d85d1c112e0cc70453827e47bca0c8506fa87d8c9ca9561b859a82b74f4f23de506fa9a86e2e4e1f2705bd833ec1af61687328e5f06e2fca1e95053c82d3a98370add2ef55d06e3dfe1e7f0fbf85a7cb8fa171928fc5a06e18020d7b04e382d042d7216c4a00dc231c198e0b7b0fbd87b9c128e3d88abf5c3004119217b10fd8837dc2cee17f704bb85c641c4a51f9275883922bbd70c01046490bac9ed60c41052082aa42d521f370b5b85d5cfdd60a613f4e838441aad7eebb77593f2c1aad6eeb851295bac2e323500ab75c201c140e090705bd833ec13f61ee7044b82c5c744e7be8a175c300411920e4104a085ec43f6208a906548243c3e1e167706ca9fdac1a9240eb27e5831da81d70a2538855fdae14c27e9d0708831da9ed75e6b3435822bc137e1eff0bff8207c3cfe0d953eb582984fd3a0e1105b75f5ae2e320e250f28955ac9f960b6eaab5d71f41562081d0fbf9952cbfda085f0b3285b5411e21f532f4e85d22bcd71fcf0f6f828fc167e0ddf0f77911ac1b2a4a6b27e5831ba94d70a250b8c8794498d6654b0bef971f4103a0ab0a635c2e7c11e2174916a3987ca88d70a613f4e8384418dd686b8600823f4c3560a0d0486834343e7e0def06ca946ac144a0e110b8c87944bb56081d065f97fccca96177d0fcf828f411e249aaaed5c2ac4180e1f7b0bd3836b4135a0863051e8bfac112569aba0d4836b2935717493c1687c72a3574fcb0b37586ae180208fd2b9587a6413320d9907178233c81560d95046485c641c4a1e51305585de41c8e) (ReplayFast.packedGroup 6 0x9b105d883172b8ef677b29db5b1de3e9217bb043d831ec15160d8b05c58372c3d560a6b068d87c6c1ab608db04c5831ac2efa0b3d0564821a4c8fa53b70b318b7b4b2ae16f9242b918e2a76f4c1b24fd85e3c191e09b738fd5b6de10021f490f5982a0412220b110f8882e5c14ae16d705eb824dc2e6e0cb7070085c042d927fd704b985eec3f76087b054587a2c1b160a4b056587aac3ed60d1b0f8d8356c11b61f9b0f2d8316c17b60a1d345b9ed64fd5168b7860085ad43efa17e9060c8286410ea1f970b388365415ba6007311b9d9c4b2ae29ed06a18230c19867b9704168bd043eae1ecd0666830dc16ae0c250530837841a5a1fd1053c825f42f320abd052e827c416927f970b838221c59120b7b067d85a1c138e1ea7050385f3451b208610f76588de3efa0c83178d82a0c2d0616630feb82cf4199a09cd04d282d5c12fa0a61046b838942cda5d17061b5ff5e2d6a1eb304d982fcc181616e306f182f8c186e1f572e6b8276c1bb617db054587a2c17161f1b06ad8236c3cb60a5b04be82df4143a0a3d059e85fa418322f41069687e5c16ae09cd06ca82b7414c20c5d04f882d242e0e1f0705bd87dec112e17731ef282f5412a66056ae6bc7df418062f1b0b3187f5c16ae1fc52fab9fd5c16fa5fad053087f44103a1e510f985fd5e2fd251f8afabc26cc100e0c0705bd87dec112e09970bb982f548ff56b578601832348f2d73578bf987d0cece1635785458362c19165a7caeabc24949aad6d57993f9eed29aaf1fb9290287a545d196557a511820028aaf40153f0a5e55e14c24e14acabc7df418060c8d046183332a2af1eb30bbe82df419e65e578ff9825cadcaf4cfd32fe98d8aecaf0da32e055595e3fc60b12b32bc7acc1b660c0b12c85695e10021f490f58826c410921eb6b12bc5de41c8e094705bd87decddce0cc706ea9f072c8af09db0fed82a2c3f16178b2fde5215e10020cc10fa082012c0af09b3064b943caff2f0867063382dec3ef617070f438c39c16914797856183332f72f1ee305c685db2d72f1fd1040e94a9cc3cd539784499001c11760b910f458352adb2f08f10fa9907348d395597847885b543ea66b1cbccbc798c1c7a6918b4cbc2d8ca1da46e9071d85b8c840d41978fa487acc10aa0c550bbb94a5aed2f1f7d0712830942dde0d1f10169aa5e18061663062c8f522a52f1ec90be487ecc14e6643d04375b25ec92e2ceca64bc5ad41b8a0bc505d75925e10560a2b049582a2c1b161f8b0f9d82f6c14f641e6a04bc2b743ea641cd3e8b5bc5e2d6a0e370ffb8818411b60adb0f6d82a2c1b161f8b064587bac1236497d2adc5f45ea13a1748ae8bd49f43ca263a51b0882074100e0c0705038381cfc3a0b7b0fbd833ec2df617470fe385f9c112e0cc707138221c114e3de52a3c8300411fa09b30b6a837d4fc160dd905ec82d0412060a4d3ff395f9c1ae217250432839241aa60d33071985e842ee60b0b05115ff9e11921ea92b73822d43ec66b90abf3c26cc1baa0df5059a87cd413f217730fb1898b2a7cf17ed06ae93f2a87cf0c01047e835043d320b9905db85f3c185e1f2f04d7836bcd5ce0add0b5a97b9c191d61e7840e8cd3283cf0bed3ab38e9aabdcf0c192be35bb9e1192168719f25db9e64fe0978ab73c232413661687044b9a7a43d516ae78b5a9b39c18320a7516768323c9ece17ed14765b39e2d6a57c7064785c641b2a6f673873828543d9e1f5328735c39efece4f66a873c23c42e922d4706325fd9e2fda335d24be5bd9e14c2517ca7b3c233c2fda421cabb3c23243ca251f9040388ae416f6172912f85cd9e13b60bdb05458362c11b60a2b043d9aa9a9acf61c70f595d59ed2160892aab3d099cbcce5b85201387ee4124a09953a82967ccca0a41678fa49819c3d655e678b5a9f49c804e17e5070a83054124a55053a828297c11be1f53104e9c894818942678b5a9319cf69a0c753e935319eb74e64c72be399e9c124a09952cf99db1c3e921eb32afd9819e2f2a1f95042a831543d9217c90fd9829cc5d1967a7ab93879bc1ade4ac6add3c5ad43d8a09c505e2831d49b4e1e6f0437835bcad8e4326a6d3c2654ea0a59f32b63881847aca58a73b7c96764c6c66ca3057190c9c16be089f055c87f444af576a78b5a8bcb41a2a7b230fed8b73444b96aa78fa487accac0a43b8a953d681c19d962a7b5b187c6c59de4cfcae53d629cb3b26ca305f89dae416fa0a8b05ce96672b14f1f492d0a8322c131657e305458362c11b60a2b043d96314858a0b28ab93c5ad418ea0d150537821bc3ede0b4f06b785fb4804e6ffaa193d631478d57d278fa487df43d661ffd0b4987a4c2ce61e7306bf85fb4ec2a5c273b13968541916098b05458362c11b60a2b3c135d89e1002301d06249a28c16fa419d05ce820ac14560a8b06c587c6c13165d7cae13c7d241b9617cb05458362c10560adb3c13d601416515827869187c8c5ad67027a6ac9d9c453d6449aa013c5fb41546086f0fb782d3c1ade407cabe3c5fb413c27bc2a3e3c5fb4f6997bc7840087d243d6616810714824a4116e09570bf6827847d3a0b7d0bbe87af4db8a0af30449832ec1b1617cb064d93852a38f099539035871ecc167b5905be85df43e761ebd1a4d5db1e40c256c7846d82b6c15160d8b06458276ca98d4ac78f599bfec14e62d872e188206c14360a8b06c58322ca98f0c9b3b795931e14c2750537b6835bc169e086f37fd5c31e2daa5e9ca863c2a8c19460a6f04ca9f61c970e458721239ad1c13de0a2538c3830c4e68d6b47a0439d61c117d734784f78e8ec4276485322a385df416fa32a72c6287af477ba299aa2a3c236c19b60a8b0f4585e6c2cb60d4b05cd9591c2e7e299b101d85af416a20b6cab23da91c2e5a1f2d04899c91cc9456a47b4b1824f4a50d7247846485a4465da0b90a123c23242d6a1ec504e2837142f8a0d130b8f827bc8e723a3b13639214c1c8e68fd05bd82e3c138e44a3045f87f44f8fa286b0f5485ae4116a28d905099b4e2970f095d0fae82e3caa6a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8b0bdd823ac2f960e1b0b6d9455cb4ae0b7d06ca87fcc12e6699f0f3a82a9415ba0d77047887d4c520e682d0ba48f17c14c25271043b5e77e95be5edf0f9d82aec5fd60a8b05c59db64ebb22a2caf6fc7df411261f133dac87d0cc6be329d0b318258cb00e0b7ca56fc5ad43efa1eb30ff48b3b474d60a2b049585fcc3e860d8b0fc58996c17b60a7b1c2e8224a91bf1f7d0f598276c2f76097b2aaf5fd7eee464a55293e9842a9ebf63a51d139d952aebf0c01047e83834121a1f3f06f787c7c197e1fc535cb58d7ed6da6ffb29db5f57e1c225c7caeafc7df42cb609db1f4882972aabf0c0304b985b8c3d7a16b505be82ed41215715f8fbe87acc3e360c9b05458362c13b617bb065d8300c8a3a0972a32fc20043e921eb321c7836cc3ee64cef0b5887ac413620db105d8820a42f2e0bb70fbb85bdc101e0e0f0587824043e020ac9240f9e07c11261f3b045d832ec15760a8b0f458362c17160aeb0b2d8276c18760d4b0475820ec13760e4b0be5836ac2db66e1f06819a67c18ba0abd30cf5a67e2d6a1eb3043a87bcc2ef9619f8fbe87accb63e0a3d0679859f4154a5a5706bb8365415ba08f10fa99927c139a0b0d06c185a741af208e7043b82dec78be168718735927e14c246f9278f9794414ba30e706a68f17c812e0b83043b82ddc10f21764a78fc23f4544e09030be98370cb9726d96ad8fc5ad43efa177d132385fa418320bb5042987a0c3d6e0b6506bb827341b2a0add05bb823c478be0a61204b5c47e1c7a170d04be85cb4199a0c6d05e65b87e2d6a1f7d06019a07c1c7a177d060c8286410ea26470b2982294883e3a8106f0821e4fc0e09c305c883534171a4006a20fdfce43ef9781f86318798cd03f7fef04fb5207e3e360c9b05458362c19765aeebff7c7df43d665def23f785df415e645cf044951fbe11b60cdb0b6d82a2c3d160b8b04ed82c6c15767defacab87c4abbdf16b50f5985fa4183208750f5b8365493de606f197387cea93df65cf38f7c7acc11261f1304798258c14ee0e252d7782a2c1a3652ef06468298413995aef8b2d8276c167617bb2e8554bbe3ed60d1b0552832341aee53770666533be100216b50f599873c2fd21fe9040c8306414320bb5043a905bc59da49391d358996c10560c2b0515824ac11260a8b0f458362c3f160af306318346c3e3608db04e58796c2e76098b062d82f6c14f6595704be8287414025d0b138897f541211416f840087d243d660911068885c443e220b97052b85b5c17ae09370b9b832dc1c0217010fcb8365415ba79970feb94abcf75e706f064d8362c15b60cbb38e4825f2e0df1eb332e7981be11261f130579825f411b60cdb054587a2c13b60b1b2cab5eebe3efa1eb306318224c11760cbb055d87a2c1b160b8b0b65859ac11d60e4b06d58326c2db616710502825f416ae0cf3071299abc139a0d8304d2835e411ae3c5f04ab59abe14c20de13ba59ae3c11ae08f10fa995cbaa55f1f7d055e859f48e5e0c630449822ec197626470f458362c3f2608530f418260c2cd60c9b046b9304c139a3c5f047882d5c14c2572f8ba49025ce18d472f8fbe988bc3e36089b064d85a6c15161e8b06c587e2c10b6165b04ed82cec2f760b1b065d85eac143a0c032e858fb7466da0c8d0f8989964198609f1061b82d5c3eae51c707129fd5c12ae0a0704bc833ec14c27806b117c2324cb9e08930f898258c15c60b5707129df3c15160d1b064683334139a166d0530830dcc7aa172906ea82dc43e7a235ebbe7c7df410b6165b04ed82cec2f760a1d06019742c7dba7d1d0461827c4186e1f570f669fd5c14c2275cb2e7c7df48b9f1f3b045d82a2c3d1609db058d9473e971e0c02b0e7dfb3ccc162aecbf67d9b3cdff676d935b694edc653a177cb367c20043e920911068885c44172e0a570b6b82f5c126e1737065b838042d921fd733a782df411b60cdb056d85b6c15161e8b06c582e2c13b60b1b064d82aec11261f1306319655ace9f1f7d32a78236c19b60adb0b6d82a2c3d160d8b05c58276c16360c9b055d92e3cda3a0892b2a7c5ad43efa1eb30bbe82bcc19e61ef3044987cec11760cbb055d82a2c3d160d8b05c58276c2d96166b047582c6c2f960c9b070d828143cea0b57071292e3cc89e0c02ba27c360c1bc209ccb227cca9c186e081d20279ef1c132a77231d139e55cc671404f8fcb859c41b2a0add0b8c9471c12ae527105309745c11ae6b8f8b2c82692971f1f7d067e832343f1a0ccca1c7c7d243d664d0f0f9d822ec15760a8b0f4582e2c1056165b04ed85eec12f60b9b05ad85b6c12e66c8f39479ea3c16fa177d059e85b24ebb17a8f8b5a82064167a1ebd04be5ca3e3e921eb3056482cf412fa488f0bbe5b23e10021f4925879c23c13620bb126b3831743d66488f86059f43ae11f730f040087d243efa0d110f888861c115a170d060185b8c9ace16b505da859f412154b0fb48590c3ae61f2ced17f59d76416f9430fa6b39f43e2d6a0bb53687c7af412154d0f840087d242d6a1eb3044987c4c10c60ae336db915dc2fd20819060c82ed410ea440f364b8bc6c13620bb13e078376c17b61e8b06c58796c10f60973060583172f81f1f7d34858300c3f7608c30f458796c14b9440f8fbe87acc86ee6bf71676820ac1856320714769cbcc15161e8b34cb8356c11b6173b067e82cf4c3521fe2b5fbc20043e921f7d0b5887ac413620db10bcb82edc3eee16f704078383c161e090104fb87adc1b2a0add297b833f42cc64cf7053b8236cbfe654f33c668389415160a61057582cec2f767b0b0ff154bded32e336d0bdd82a2c1a361f1b2cab533de3efa1eb305418598c14ee0e2527bb82a2c2f7609731f6e9f47417e60bf70f3b97d5ca3f14f778fb587c6c1ab64d4b04e683334167a0d770530825f4a6ef5d170b3682fda86ef1eb304ed82f6c15160d8b06ad8236c10f671a8a2bbded64fcee09db05ed82a2c1b16081b046d821ecf1d17e77840087d243d666c7704b98fb7466da0a0b060585b8cf9d20d8b06d58256cb8ee) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8f06cab748615ba5ccace90f3485e1029e20d690d629d8581cd2186008232418820a4104488324415221f370b5b820dc2eae0a3704caba203324316b10bcb821dd53829e20c490c20043e920d11058887c45a182b7011953836342d7a08db1bae82db33c43b3c106caad884176e16f70b8cac1036c4387c10600823f42e32f2214e1087a6413320d9904578233c1c5e0acf069787f44aecdf22184d9826fc177e0c7f0f9f87c7c197e575f3b038284c89d20806ce10f508417de081f060f8387c2fdeb421bfaf833bba84308fd04d9aa2050842765764106108611fa09b306c982e4c16fe0aff056e9fe2b90434fe52e3eb808414fe089f4810c7f45e281e021b0f3880ec193e09d1347e8e89c2d461ee704f38e6247e720b7b0fbd82ccc59123d390b9382c1c15723d78c3e0c7df4654e16bd046d90ee415160c030f4d85e6c1b9a4d1cd9e0c7df43d6e0e4f052785e3c1a9e1e8f0b478323c3f1e09953faf87944b8fa4853042785cc4654e0d8d0b5e82d4411b643b905458300c3d36179b0f718fcb3538308010fa482625858258a706b087ac413620bb70b7b8203c1c1e0b0f06e49695c3cee0a77235c8eb3c132a0dcb2429838f4b8fa0a8b04fb947e416961e9b0bcd82fdc19a20dcd3dcb72b063efa08db056d82a2c1b1609db064d8ea041805c2c184c4b2304b4ae46b90fe587e3417160a9b0f66733061c22084f0fc78393c149e178f06a787a3c2d1e0c8f38fc826541af648532fb67a306654e0d8d2c7e72306ad8e59d905be96314abb1d0c1871e8798c7a7a177cd060c20043e9208fd5d40a36057882a2416220b91058c82db810f888295c17ae09370b9b832dc3eae0b570fcb826549fca48535320830dc3fa2f14105309c7e42fc20d7b047d87bec16f60cfb04fd8391c122e0a9705f38f794744e702706a187e347e7209030f6687de416a61f1b041c82ae43e660a8b066b8334c15d608090fb27c50611925c7d3e3e85cc43d520851045abb9041c8e6d3905bd8284cd035ee41860089b1c744e16a30f5182f9ce02609fb0b5c9d9e34c830d8d11337190610021f490f59826c417625a570f5b91ae41b961f8d05458596c2f765d5f2f2b82173448316d70fbb8363ddd021eb2de20c365558820a5705dbb6e035883fb816220b91041c22f84105eb85bddb701e44184ab821ddb701c441848885e5db701f841860085c656082db81049b85cdc196e1f57402082d5b60830c0104078383c161e1e77053ba0106d1fa30df2e3e8e89c2d461ea30f7382f9c16f609fb06fd82e1c1c8e16670f7d9f5f45bba7012fdc0c5b5c3eeedb818fbe87acd7b020b7d21dc8236c18060a8b0fc68216c2cb617bb050e825cc15a61f9cdec0c7acc4f361ebd049e825cc8f86177cc6c0c300411920e4104a085ac42f621fb105cb8243c3e1e167704bb831dc132ade81070885c641c921707064382dec2df61ee705a38e89c745a0ad91c7d77a063d6609b77740e5a04b42a098b2bf18362c9ab2087b14b665a063efa6363372b9356411864ad904156ea07c602b2810f9d82aec15160b8b0b6d9237be5030e1104db6ca063efa1eb368409d9c412e646e90bdd82c4c151608c3068d87c6c199a73d50f66632063f9e1edf051f82cfc2fbe0ddf0f77831bc163e0995040e879443fa250baf440c2074c5f5a8818bff8207ce8360b6ef840c2654afd609b6e840e0204151608db051d9995c16f980818fbe8276c12f60c030b719b43bde037d5f28fc6bc06100217810646831341999b701848882e5c14ae16d705eb824dc2e6e0cb70fab82d5c12ae1fd7061b826543fa27f5f24299d925260334e138fc78c063d664c7f668082c4c16c646e9071d87fcc3d160cdb05be734063d661f3b055d82a2c171617bb0b6d825cc3fe60b7cc280c20043e921f7d0f599197c19a66aff0540824441a220b110b8887c44172e0a570b6b82f5c126e1737065b838042e0216c96c00971fc2d6a1f7d0f59836ccf32ef401044987c4c15e609630fa18300c13b60ddb054587a2c14961f1b046d981ec1ad6173b05dd825f418320a1905da87b4c1b3a16bd0f6699bfc3fc5f4018fbe87cec11760cbb054587a2c1b1609db058d8326cd6add8018b5a87df43d660cfd3d7f87f5cb7fe0db306318224c15760b8b0b6d9a67cc39e17e9060c82864176a1f9706ca82b74a55e7baeadffc5ad43efa1eb3373f8224c3e260a830bf9825cc2f761fbb054587a2c14961f1b046d835ac2e760bbb0666827343da60d9d06c682df43fc60c19050c82ed4cdff1f85061c83782f5ff0a630b8692462d5ff08010fa485ad4f3be16b10f58826c41b620bb10bcb82edc3eee16f704078383c161e09010f8082b241b92653f0bf48306414320bb5043a87adc1b2a487f213f905fc5e360a630b8687cec11760cbb054587a2c1b16082b0475820ec13760e4b064d827341bc22bef29cb9f81c18b20a5305c1505fedcfe0893220787c4adcff1eb30f9d822ec15760a8b0f4582e2c2f760b5b0b6d825cc3fe60b3d04be509fe3efa1eb32e3fd31fca8fe1f12a63fc7df4e6ae1eb2aa3fc7cec151609db0bdd8300c15a60972a43fc7df43d660db3240f9ecfc3e7608bb065d82aec15161e8b06c582e2c15d61e9b04ed836ec1a96166b047582c6c17360e4b06d585b6c957e0e3d0f318991ce23e1f93056e9801c18062907056185b0c3d9a096505308378416ee174905a487ee4e14a3f4d05b89481a957f1f7d0bc891cfc19fa0c630f698259415ba773f053b83894d17e0a61070897cfc10ed68bfbba5821dcbe7e08791543835dc3ea63e26af9fc7df4139a0d8306bc5dcfe3efa0e05062c9d13a8e7f6b570fbe5ecfe3efa1eb3044987c4c3cc60af3063187d0c13ee0c0304ed82a2c11b671ef04be594fe3efa1eb3321f8224c3e267b590bf987d0c9c7e0c6304b18300c48b2607aa71fc7acc12e6087b06c582f6cd8ed7a3f8fbe87accb87e09733b3885eec15060a8b0f8d82732b87f1eb305799207c18c647ef0bbe590fe2d6a1eb30f9d822ec19760abb054587a2c1b16) (ReplayFast.packedGroup 6 0xc1d1b4b198d7b03a31f490f598215418aa0c3f049f87b242f921fb3053985bbc10de0a252ece79b462d6a1f7d044987c4c5e360c630541ba34585a2635f0b6e8303c3e5ec8d1058a95f1dc5a30815050a9bc5b85a316b5047b85f3c3fbe0c3f049f8277c2ddec8d12be3925f4142a098f06458367c2e320a8b07129745c3e3608db370382f7bd1a31ed7069b98d7b91a31f490f59bdd44c6be0855062a830fc127e1ec90be4829cc10de09252ece8322d5ea30a8b06ad8236cfd51f7518b7f837fc40c20d6f046d82a2c1916e450c3a8c7d242d6a1f7d0f59828cdf0a216dd0f6e827741bba0bdd071b834dc3fee0c0f0f97820fc3d7e16ff06ff827243f9217b30639825f411b60cdb056d85b6c15161e8b06c582e2c19160b4b041585e6c2cb609db059d838ec2f960c9b055dbb1443d8a09c506e282f142f8a1675054f888041ade0995242993f95a4a20cfd5d28829852042177f06c694ba4e946085cdd28c20043efa1ecd04e682a0c111a0b130bc085e343fc5d2518fbe8300c9a3a177f4810829841c221ecd06278230cbd05ec518fbe9b3243e260d6f04cab91443d9a78cd12f07914614c25a153a9a8313b08a30add3ba57e1463e9216b50f59a7f84172a17950fca8215418aa0ad70f6b85ddc11ee17cf056f87f7c187e093f0f6485f243f660a736d48837e41b8a9a9104c7a764410deb3910f3a8306c1c36091b0f4582e2c3f160b5b055d87b6c5e827ea8d9c8c5ad42fd20a192eab78e463efa166304498f52419760d8306c593b133b231f7d31deb3844ef7a17e93b4baea4413be9991354b87df558221f1304618330da4221eccccc8c7df414c20ae105b08c9fc42da168b043c831643d1621791aa68300c2dd60d1f0f8987d0c1aca3ef9057187b8c3cbe0bdf059a8d844100e0b7b0ba38271c3df20ac4dd48d6a645e81da91fe4885bbb352316b5060c879d410360a1b05458362c191617cb064d968541492655706247f2462d6a1f7d047e87a75b222098f060c95f1d58c256c7580885df416fa086f05ef82af4144a099524299059c14c271f90bf0835ec2ef608fb0f7d82dec3ef60cfb04fd8201c1c8e091705538319c1c2e0da7054b82f9c7bca3a274288827141a3e51f90fe88277c2f9aed1151888300c1a86090307268fce416a61eed0fbc87ccc14262fa2d188c276c3fb60a8b0fc58372c3e36178b22ab7b4463efa0cfd0b868298c139a1f1b064d82a2c1b160b3b065d9595b0a2316b5256397f243ce9d9118b5a82625b02217e9050c859d4baae086f4a08a70459c22be117f089c06413bdfe11ad4c8bc6b7c231f7d7e088300cb532b6110f89738463fb664570fc593ef36c231f7d0fc68330da4221ecd066682b8464fe0c8b347482a2c159608ab0f5d859c4447e0c530552748463e36169b054587e2c191617ab3b737f04616c68c1156088224b38230a3b31ab824eb58231f3b36b4905a318231f7d0601943b4a5e609daca08c7dac11d60a8b0f458322c1356089b36ab760462d6ab011071285c649aae086f05e298ef3602316b50be2879d410360a1b05458362c191609db064d976f33fc316b50fbea14043d8a09c506e282f142f8a167506da87ed5d7420cfd76f085b5c13ae1f77067b87f3c3dbe0a3f059f87bbc18de0b1f04ca9729d09c2dce106c78377c2fbe171977807b787b3c20957043b859bc1aae0b6f063b85d3cb94e84e10547b73841b2af7216e9076787aec2098906caaa3843d3a0e110b8ca0785f5c216b105cba1385b9c257eac0f0c300411fa0a0d048682f5c2dee0def0f8fa1385b9c21f3f065fbc884103a76070f2887d8cd355fae1840087d256ec282e1048887c44126e1737065b87d5c16ae8921186fa990520420c36c170e1385b9c2cd214e1077386100232a706c685af5d1829561046d82234151623990f4d85e6c1a422610c270c5c3414c63deb4ab0bfd850ac2177cd470c300411fa1e9904cc836643cae1fb704578233c159e0e11312b7fd8611b60cdb1c8d82a2c3d16093d0f4d82e6c179a172cdbb0c5e5d6081d761f5b0b6d85f6c25ca70bc7826dd16c1fb6185cb82f5d16c1db618b5885bdd16c1eb61852b82edcb94e0c8ec5b0ea9842e1a0a637cb087e5c1c9e0a4f06a787a3c2d1e1eb7042b8265490a64fe54ab08213d20420a612cc3827332ac332a706c682b6c68b20cccc2b0c38f46e35f961840087d2558c288614730824441a221f11049b85cdc3eae0b57061b822b4132a485327f287f441736f1410f4582984113609ccc730c20043e925ca70f58826c415925a571d678e46c2f960e3d06c58dc6c19762f6ad530c265560c288615630adc04b94e179704078383c3cee0a7704fb82fdc90a651f94980a168358c308010fa48ca9c1b1a16bd046d82b6c15160d8b064585e6c13b617cb064d9695cede60b110f8882db310c30cb705879729b60c308c907278293c1a9e1e8f0b478215c3f1e485327f2b3e8414c2e8c1666073e86b8fa203b7bd0f5e8417a26468ebd0c3004119209d105e887aa5b7420cd91fdcbb903b743401b69d09f073d7431eb35060836cc3ee6e9a14490b7683a7430b4506a285de41a8e6d39067d87c2c3e4e7068eed0eb68585421f7743e06b687cb42f5a10637b0a83eb430e11615087ddd5a420d8ef2d0f0a8413ae0cf746406168773420c1f5a106e68611fa09b33b2b971f3d34308010fa487df41c7a3b6b0f3185df411b60cdb056d82a2c3d160d8b064582dac15d609db06a5832ac11d60b9b04dd879ec19360c0310c3827cc11861ee30fa18330c3d9a0ccd1d9687c342ca60b9105648801c2f020d25059087d93854308010fa487df43d3a89217f90838f476d61e630bbe8236c19b60adb656082a2c3d160d8b06458216c13b60d4b064d8300c3f1a1ee30fa183334765a1f0d05c882b24143a178105909757bfe438b210530ba3058582f7217940b33041c220856fb90c59bc1aae0c770ba7879bc151e4c970bd7825bccdf21e510b8c87f44103a791d06bd62c87324287c15690a74842cde0d5705b7831dc2e9e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8130fd687de41a62382d061187ef42dd9dc498464826cc3ca251f93b2485f443d521f3d06ea825a41bea63e9058e8342c3e65f8498b5a83054edf1d84984aea61277fe20e23069187c8c579e09db06ed82f6c15161e8b06c582b2c1b960a6b068d87c6c1ab608db0f2d82eec1456087b73846de272f1217ed474465e261c4617ed069187c8c579e09db06ed82f6c15161e8b06c582b2c1b960a6b068d87c6c1ab608db0f2d82eec1456087b06aeb9c23bb130e4706a382dec19f60d7b0b438281dcb11b589847e8240c3fb24384f2c4cffb4bc0da5898fa487acc172a17950fca8215418aa1ed70bbb8373c2f9e0cdf061f838fc127e1ec90be487ecc14e6be88ff44c5d75f111be89d244824942fda09957b448388d1d130d5d5ff87da262d6aa6890bf483064baae098ed344c5ad41ababff115e78276c1516081b0f3abbc24a40a71f9060a838541af608fb0f2f8367c16f60cfb051385c9c122e0987054b8ffb47bca8c898fa99e2543e660af10f6a94db41be9a4898b5a828643fdab888fc44c328d7fe1b88986aeaffc4579e0d2304ed8376c3fb60a8b0f4587e2c3e960d5b046d87cec2e76178b0bbe8ca9c99aa7d84f784c5ad4832e41670f2f85fa42e321e75060a8263bce131f490b5aa54243fd20819060ca1425aa12fd09059485ac42f2e0bb70fbb8203c1c1e0b0f0f5b826541c225534fe84c2444172e0a570b6b824dc2e6e0cb7166387e5ce7f25534ea84e94243e9195098bbeb642416f9a50985eb85bdc165185098fa48255c10ee0b28ec84c20043e9216b50f599609da4120a810488834442e220b97052b85b5c17ae09370b9b832dc1c0216c904ab87f5c191a0b3d04ca82494d33e0af3050282d5c654e0c37040e98ce414c273f9056682e743f120c49070a879c3a4131f49510482b24d54da209840087d243d660b3d06d99aa9c2d621eb104d882ec42f2e0bb70fbb85bdc101e0e0f0587821dc132ae8092a9a82b7414c250c4f404c5ad43d6e5a57060a87e243da60b4d052e640261aae08570b8c824941c2256eb1a806ffc610021f490b5aa1d442fca0c75053a826d42f6ad371048883444162217110714824a4172e0a570b6b82f5c126e1737065b838042e0216c90f599359c3faea6f10530ba305ebe2f4f165608224c3e26177d0579a41c3ebe31f7d0f59833f4f19ae39105be82d5c3d7a89f1044982a0c18c609cd04b99f0c43e3589f18b5a87cec15160aab04b5838953de209575b809cfe43f0a0c15045c67bc62d6a0d15040a828543f2e0cd7046b99be415ba17192acb69bc62d6ab4f104ab83454142a1f97046ba33c5f9e20893045d82aec3d160b8b0b3585b6c140a32a7567882d5bf9e31f7d0b3182a0c16ae95615678c30dc2e32d670c678ea3c5e9e3e4f10fbe6d3c63efaa0f15478b93c63e7608bb065d82a2c3d160d8b04ed82c6c193651ced478c224c3e261eb3613882bcc2efa0adb1a2c91fbb41e31f7d47b88224c2cc60a8305aba5584144a5c7d3b5d830db1ee308bb055d87a2c1716166b05ad85b6c2efa32a7059e830dc18c60925050292954a4fa63a505ab8e89c9ff5d371840087d242d6ac0710b5887ac413620bb10614828a42f2e0bb70fbb85bdc101e0e0f05878240542e21eb7068a830541c2a087705bb835dd22e20a6104929359c13ee4f5f37e582fdb22e3847134bd87e2342e316b5713887ee4102a0a1505bb835dc3d3a96714238829842e3208f1204b759c61c4a5d16cb38c32ec15760d8b05c58326c2db6177d051e82b743ea608f12f288c39c812e0a6104e682c34c4d9e271843b8384504e1c271a1bb94bdb04e316b52a9a82b74744e20a70f738379c16f60cfb0b838261c61ce3c5f366a835dc3fca0b76c238c7df43d6608930f899ed6560e29071067e9e3347e367a3ed838c7acc1b665c3ec838c7df4819a715f22ec701c63e921eb36a18a9ec413ba0ddd10309e1f411b616db054582e2c2cb60abb30ce87c4b4f631f490fbe87acd76620a61415882e5410aa0c550f6b823dc2f9e0adf0fef830fc127e1ec90be487ecc14e6c1b104c7be6c492fa1ee1064585e2df5620a8b0fc587cec3fb60893060187e34603df9b18fbe821bd85624cd5064585e2c15161f8b0f9d87f6c11260c030fc68c07ddd61c1b18b5a83454182a57270f2f824954561eeb184c7beac499aa1f61064585e2c15161f8b068d87c6c3e761fdb3ef77eac78562086f24be82b8418f20c8b05458252c14d60a3b0f9d85e446e220892d158db6f4832dc2b18b8c9755b05631f7d0f59a974451da335d194e933542efa0b7d2303a22c411261f133dac82bcc18164d5904619c57c12e60ccd0bdd82a2c1a3673d4c458c7d243efa1f3b045d832ec15161e8b06c582d2c3f56096b04ed9a58c2cd60b1b064d8300ce7aaaf01066687b0c90ae08c30b7c8391419d26606dd98dfa757462f33131af9982c2efa7fd905be7ccc63e921eb305ca831543dae08f70be782b7c3fbe0c3f049f87b243f6616ef043782895806208930f89b48c5f2620a8b0f8d8236c6f7df931840085ad43efa0c8b042d8596c13b60c0310288230c3e8609e305ef87b341a3ecac1044d85df43d160d2d05968212c19560a1d220f9214c9fca902129028385417121ff106ac8bd7374631f490f59918e418aa1ec90fd9b00c43e262f416918c7df578620a8b0f8d87b341186559d06016f0c63efa09db06018230c3d9a089b656087a2d4062177cea18c7df419faffd13c66881842efa0b7d0fa487df43d667fd90f6487ecd80620893178d82a0c139a717d044d680c616b60b3ce018c7cecb77a0cbaffe8c7acc14c2e7d105ca820fd2fa2635f3dac9982c7bd63f1b114d65f462cc674f2f3e8c7d243d66d5d10b318224c3e760abb054582e2c191616db24be881856ba26939042a831543dae08f70be787f7c187e093f0f6485f243f660a73043782494bb39b5d1856f9a4e3aba3c5d1056f87afd4ba36a0731af71747cda21f3b055d82a2c17160c8b0b6d925f440c2177d05beb07443dae08f70be787f7d03a1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16750fcb85e3c111e098f06278323d74d1bb19d30c83575fa32e319730c82a3c14de0b4f043b8255c10dedba8f18cc7c6414ae17cf0617a9fa3fa3316b505e2ad4643e320a5705db85f3c185eee4906476d46610021f7d7f34b046417ea17f50ffa82034181a080306eb85f5c15ee1ef7066f85afc3f7e0b01064085bf41bfad5a8e08cc20043efafe6969d48226419320a99062b8595c1b6e17b706e7820bc2e5e84a8f30cc7ee57431a619859782afcc80aa66906276e8663e9216b50f59bf9a4124a0d5d620c85e5415ae1ed70bbb823dc1b9e0cdf056f87f7c127e098f5f24a96257fe21e8504ca8371418ea40f30b77b67a490a63d64e20cc20042d6afe695bf485a043d02091105cb82f5c126e0cb75ff8b16a4132a0e2304e2837143f6a0c750fab82d5c9fca485347f482985b3d18fe9ff3491ce5e551b7e9ff34af2a54fd20bf555f469fa62d6abff162d48348c3e460c754ad491ae43d6dabe98beb82bdc3dee16bf0fdfb96a3a7d317ed7af4b67a43e320a5705db85f3c185e1f2f04d785d3d2b520e110fae8323bebd30b950b6b87ddc179e16df041f834fc18de95a907088c2ebb3d3b1690bf0830441c22d6e968f4821fc17fedae8e8f4f7ba417ea0bd70b7b820bc15be1ebf717485e3bbdd3dae90b6e824dc101e172f0fef85afdc5d20a4eeb74c24442f2e16570f6b85f5c1a6e0ab771748215bb5d3ed69517485ac4172e17b7047b87bdc181e170f04dbb8ba63eba95a8d174c300416820d7b047d87bec16f60cfb04fd8201c1c8e08c70b938261c152e0be71ff6a95a412bac5690fbe87acd11d217fd0b4987a4c116ed968c474c7d243d66fe69051982654744e3de57db4821541b9e0cdf0fd98347c2ddebff126be8af3c3e460d9f04ed82a2c11561f6b0f5d8314cff79fb698400a8da42d021e815ff88af3c1a461f2304ed82a2c11b60b7d4490947cb46d308017f34af2a5cb520d812d2b97d157fe1ed698649832dc161e1eaf049f87efc1bfe0d4f0faea6ea34ad3fe693a82715a6165e0abf04ff990157fe1d96986878253c133e0a1f3e938819ca3f20cfed8b4c29bc169e087704ab835bc3ede086f4b347f9a62e6e0e0f0657830fc1b7e16ff0fff85fb42d6a94690b3aa59a61aba95a8f334dc42c45f5a6698faeaffc38cd30d5d0bf6a4ea574d308010b5a87df43fd208194a3485fd43fea080d060685f5c15ee1ef70b6f85afc1b7e1fbf0580832042dfa0dfd1a0082a2c3e36d6a906ae8333328d3a4697234c3575a751a4698519ade2388d316b505fa85bdd2f5217e9053a8b3b410560a2b049582a2c1b161f8b0f5587cec17b60a7b5fd4835758b51bfa9e0a48bcb4d92e1f1304499042c7dba0ae331f982984aebd97a986aeb1ea3cf530aa335fd925f38f53bff170a4b16a3f753174f055190f9bb753407d5ff866ea7975263630689affc397530d4f04db8393c149ee5a8e9d4c2a8d7fe193a9840085ad43efae5a94ad485fd43fea080d060682c04190216fd06fe829bc178ad5a9f0d487acb2b5365055ff8796a63f7296a942d4716a78c929848c2d4c28cc10021f7d0f59ade242fea1ff504068303416020c810b7e837f5c353d6a935b187c6c19360a8b06c585eec15b60cbb05be85df411261f1306058d773ad530e23286365aa62d6a1ec504e28371418ea09954954bf2a413de171f5554d3f9490a68aa9ae3ebcaa72042d3c97bd08232325530a617e5498814c6c60d1331537f2a6ca0a8750de54c20043efa0b810f8c8226419320a990b2b836dc2f6e0bcf041785cbc195e84a98f578340411021efd05fe83575ae920b4f6be4829842d6a09957e9487b14138a0dc5063a8333c3e9e75f938fc9214c9fca0d7b0bbd823ec15f61efb05bd87dec19f616fb04fd8391c118e1727059382a5c184e0be71ef28e89c9afa0b253b7c96764139e09f1059a96563fa531f490b5a82494e3724287349cab8a53c52088f31b1b132441ba914905be97ae4b85a58c50f5e82a2c11260b2923248346cde8a0c2b064687a2c159a174b06b585cec97860ad10ff1826d43f099e299a8382b74414dae2984d487d24ebf217e106089c7e5f0926363308e835ec2ef608fb04e782b8c12320b7b0fbd833ec2e6a08070b938365c152e3de506fa825556852177d106ea45243f52092f0517820142fa276490fa76d0a63d6609b3046d8336c15b60a8b0f458362c1696082b04b582bac3d36179b042d8596c167617bb04bd8352c1a5608eb058d82e6c1c7617cb064d97dcc157a0c0b04b987dcdfc921772ebe4c26558f92ddc93a9a8223b8f9308c90b5a87b14138a0dc5066787d3cb8fa4fe52429a4085ef42d3c98709831f419621731101d82144183a3fbb7720777263d6671b921439a4e4186209256164aeb2411b60cdb056d82a2c3d160d8b05a5820ac12d60aeb0f4d85e6c10b6165b059d85eec12f60d4b0695823ac16360b9b071d85f2c19365f730f5e85af412e6092f05e697ce43e9e5c7d27f29214ced7672476860828bb75931f49195385df52292092f043487ea4145e0805040e98e943e9e3a27319c70b263d66c4c9195382df42efa91492e16824bc4f361ef305178224c180a081d071198ce43e9dc4c98fa48236c19b60adb054587a2c1b160b4b0415825ac15d61e9b0bcd8216c2cb60b3b0bdd825ec1a960d2b047582c6c17360e3b0be58326c165209bd2fb975d262d6a0bc50bf685ad4af8e088f68a485f942f6a0815050a8273c2d9e0aa328be9adb56c920a610b8c9c6e4d27208937aa4953cc199e0c25056e9e9e4d4363de542a47d5263e920b7d0bbe970b57b0256bb0fd4820130a931eb304d98236ca9e60a8b066785eec166a097306fa82fcca629d1498551a852322930b5d219378526e6ce2f2cd0a4dadb414f1c1498515977cc51d9fe4985e985c2b7c9316b57324827141a3dee49bb53957eb5c931ec90be487ecc14e6c2b0db24d24e54c9209631ea47992615bea588d324dc7ec3e9dc6498bf6bfa230c9308fd04d98384c3ea60953048e82d4c1a3a177304818338c3fb2) (ReplayFast.packedGroup 6 0xded10336cbe7fcd20d95056e9dcd3c5f316b57f3487b14138a0dc505e2859d43f6a0c7504cf8287c3edee79904caaaaa3a9f3a4f90bf6bdc65f971a4f984c4afde42d620b970bdb823dc3dee0c0f0f87a1de42fdaba6906cab03e541f21fb97acc683e7eef20c76e07cc29841c227bc3063b6fde614660d955bbc87abc127e1fbf06ffb1de3eef3867962d46dde776f216dd0b9787f7c2d7ec779dcdca1de62d6a16756cac6ede62d6afe6972bc85fb5a6f21ec50b3ab65659af20d6ee9bcff9a586f20b4f3afc9d4d386f38d7956bc821dc12ae086f06b7ae9a5ad31ad79ff34a3f639af30e114228635e7fcd20dd7057b8337c157ec668f2bcc5ad43efa0bc5673c829d41546897904018375c19be0abf51ac625e610021f7d6f3ca79e411320c99062b836dc1b9e0a793ab48b3b3bcf30b2f4f3cc5fb41aba8750d73cc2075f4f1ce798b5ab36641c6e0b2f055fab0e42fda09b50bdab8b430cf3095d44cc7e9e62d6afe690416b66e42fca0a7504da85ed568f20e370ffb82cbc157e09ff06ff85fb440c25b85046db4dc41516095d0645925f4a38e0d6eda3cfa1e415ae0dcf066f838fdf97209890b8cb28e42fda0d5d608c7a1e610021f7d7f34a3ee42fea1ff504068303410060dd7057b85efc3f7e0b01064085bf41bfa17ed06aeb56a31f73080163dc85a04116e0a337e5c82625ac71c7b9fddcbe8e57371fbb98fbe87acdfcd20c930b498264d677209890b8cb04e3677316b57f348253c1a2a0c15070a87dbc11be0a5f04929dc8c744e765538fc835ec11f60b7b067d82e1c130e3fed0fa99e2542ca29d98dcdcc28cd7971d9b9d41c828cd327282b9057a85bd47fda168704c382dec19f60e47047d8379dbd7208b77e5c77ae62d6a1f7d0f59bf9a42fdafcb93da685ff41926169304c98343c129e0e2320139c7e4a0ba4fe5253e9fd7c11f208df050f8297c133e08390fea83594689a5606c15cf72e5f97317ed5d8c6f2e7db32b788ee5cc7df43d66fe690bfe8324c2d261e9304c9859cc3ce608b7068782ecc129e47c70bf687d74804e0e2304ca82494ee467a3505309c7e42fc20c113462835ec2ef608fb057d82dec3ef60cfb0b7d8201c1a0e0b8705238391c2e4e0ba704738305c122e0b0706238319c130e0a970fb38f794119216b504d9bf9a5b89208dd43248287c1c3a1f333b0abe4e413521f550f5485f448aca08df05e99e2542ee6b5890f7885cf4151a0a9cfc9cc7d241652af510415664e63efa1eb37f34826242e320d954f1c8324c2d260993045bb04e68f8e0e23055187dbcbff24634cf1cc20043e92a6390b4087a041c5209296b1cc5fb51b32d8495f6c698e75872cd995d1cbe8e62fdaa998dd1cff9a59472b789057b87efd8cd1ca398fa487acdfcd217950fca8215418aa1777066f824fc3d9217c90fd9829ccbaae086ed61cc7d243d661edd04ee87fdc165e0abf06ff85fb41afa64053664affc41ade095d0708a2663507316b57f3485fa43fd20819060c82ed410eaf7d9059782afc13fe0dff0627836542fdae46906b7a3f661c227534fbecc7d243d66b3d9042a8315415ae177706e78337c1c7e093f0fd9829cc131efe6959c8bb66410ddb3d98fbe87acdfcd2a1d904aea47642ffa1ffd064982a4c132608b706878df0410560a2b05458362c3ed6098b146385fb4b4fa1f6f2ffc82494ee463a27293eb762419f24a7d0bcc8329414bd91d9856e85fb5ee31a1d9f36c828cd1db2a4d95f6cff9a4196e095704929dc8c744ec0d8c76cc20052db216810f40bb6632db30aa35fac79b663efa1eb30bfe87ff419260a9304c9822dc1a1e094f1be0820ac14560a8b06c587aac3ed61f1b04c5836542fdaecd9055183574daadecd9ff3487dbcbff209253b919c42c744e17493ebc9b58349b308010fa487df546b20899064c836dc111e0b2906ca820ac1516094b0f55829ad76b20aa3053c70367fcd20cb7300387e5b7eb3080177ac8260546b1ef598fa487df41652082b05458252c3d560a6b63ac8200d46b1c759f9ac8931d6f12bb59ff3487abccb720b4f3afc87d3c124a6fdaf9acc20043efaa359044c8326414f1a3598bf6ae9a386b316b505fa82f5c2dee082f056f87afc10fef5590b3aab663eab3d9590bf6a5ea3aab31f19052b8795c2f9e0c2f0457beea43f72a468ecacc5ad43d8a09c506e282f142f8a0db50fda831d5fcb2174f0bf6aec643d2aa8e0ff2cc300574b209410b5882e5c2f6e08f70f7b87c3c18ee17ed5d8ca56a413121e95070882575e131ba598fa487acdfcd2d459042a8315415ae1ed70bbb8373c19be0adf0fef824fc3d9217c90fd9829cc10de16ef0bf68265490a6bb1904c49755ba8b3e4590bf6afc63c8b3845906eb85fb54131845986008232540b20a41048885aa42f2e16b77f3485fb5763295a904c4825752011a059cbcc82f5c126e0cb704ab87d5c16ae09957f3485fb5cc324fe524298384515519799d3ccb9e6614c2d3e8d3ccf6e64132a24c7043b85fb5c131db99f5cc82c3dad31eb99e5cc85bddad31cb99d9cc8203dfb320b6ed9ccff9a5ad320877053b9214d608217ed730c7f6673d32095d0bf6a56a33b331f3d2a8e7b6662fdae468d6ccc5fb588d1cd998bf6a36661abab518faccc5ad42d620b970bdb823dc3dee0c7705e285fb4a2fab5190466b9ea4a7cda999862b8373d79518999846487ee53d3216b1045482e5c2f6e08f7060785fb5c1320925784c67a672d320b950b6b87ddc179e16df041fb5a662fda9668cb4ce8a641c4617ed5d4c82cbc157e8e88dd4cc7d243d66fe690618aec641312f4990400afc65c5321e81474478a6741328e88d14cc30c5fcd217ed5d8c82625d93216dd3b9a7b2663e921eb37f34ae265e93317950fca8215418aa0ad70bbb8373c19be1fdf57246e2677e32e89906ebbfc63d1338899049b8203d2cd18899ff349dcd3e13308c97f34832a5ccd20c76f04cf8ba541330bf5061785b7dfe330d5d6f8c6fc6618aebca8ef8cff9a42fae0af70f7b85afc3f7e93a8fb8cc5ad41832))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17d7069b82add8ef19405e1ac87df43d66d4f90bfe87ff4192616930f49859cc3ce608b7068785c3c17fee2f9061885ad537f20c19053a8b3b4129e082b051582a2c1b16098b53fc8298515f25ff90bf683574bf79a7f986ca85fb41abafe692d3e9d4d43edd9bf9f97c833fd5cf20d7f05f69ed341c46a1f951fcacbe4129da3f9a01385ad411fa09b37f3482494132a1f5d3e93830541c2a08df052f9559ca0ba4b9d0fa98ffb41c8e094706a39eb1416f61f7b067d82f4c3fa609330f738225c1c4e1f272cae687e715f216b57f34b2be43ede092504ca9c7e43eba0d7b047d82dec19f67d27051385c9c122e0987054b830541c2a3fed1ef28237d19120a5ee57cc7ee4804d8af9855197fe3e5f3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfa050b3ab5a63f40bbc0505ca85b5c3eee0bcf0b6f820fc1a7ed6995e0282e542dae0bcf0fe787b7c107e0d3f51ac6f017580a1f2f04d7a1de5aab1ac05ca028595c3dae) (ReplayFast.packedGroup 0 0x2d6abc0505ca85b5c3eee0bcf0b6f820fc1a7e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124)) (b36 : f 36 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [73, 84, 87, 97, 106, 113, 128, 145, 193, 200, 213, 249] := by
    by_contra hno
    have : (neg 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 73 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h73, h84, h87, h97, h106, h113, h128, h145, h193, h200, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R2.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b36 b42 b43 b48 b53 b56 b64 b72 b96 b100 b106 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6d604d6806b43d58155b01560e56832b40ff837fb82ff00ff43bfa0dfc05fd802b07cb436583a5bc0a5833fa09fd0f160716c3458145a022d0e160616e082c01fd0f7e87f303f361bcc0efd05e601e6f877301bf40b9a19cc09cd81b306bf4159a02cc1ccdc15f805fa08cd0fa607a6c39f8169a034c1d4de0d4c194d04a6833f02936024c0c4d0226801303e3703c60dc6813f43b181b1b02c6047e866302637e018c0e8d034686a302a36028c0c8d024687c3003f70fbe0d8682c343a181a1b07be02868643024378043078341c1a060c0a0d870301034101a077c0ff5c0fe837ea0bf50dbe01fac3be81bea05f419f5f04fa0f7a83bd40de835eb057a0e7a813d411e801eb82df00df436ea03741d75875f065d412e802ebc3ce81cea0a75013a063ac08e810ea007507da03dae1bb403b504da835f015f61ab40ab5015a0e5afe0cb4197d0f9a86cd02cd603340d35029a864d078d704be071a818d43468146b011a0e1a830d010d7820d000d43faa0fd4017d81f506f5417aa1e7c03d5c3ba81baa05d50cea04eac03a81cfa0ed406d5f0d6a056a80b5439a819ab046a0faa83d5436a816ab819f00d541aaa095401558795069f41ca814fbc0ca834aa027d012a0e2ac18a808aa08550e3e0fcae0f9407950eca8365031f60594199504ca00cafc3d281d2a047d043e003ec3f781f7a069503de0ddee1a940a9505de80ef072560c9404950ede044af004a0f8a83c540e28362b058a018a836f40b783a2b866f034540a2a1914091580450785413781c2be1a140a15010a87050305604140815000a87f903f9703f20df2806f43d7817cb075e035e80f90779783790179433ca09e401e586af02af4057a0ee406e5c35c815ca02e50e720672c09c8397a0cbc08e5fe00e407650db2812f022f600bc03650eb28359015970cb204b2805943cc81ccb03320d3280990719783190119410ca00641fa583e907cf40f4a0f3c1ba5c17480e7a03a50ed206d2c36780b4a0b3c033df0e9e0d5282a940548394b06520252822941a78014b87c903c940e4a1b240b2580c9074940a48324bc0a78124a193d00920f12c1c480c4a1a2505120112e1c24093d06128209000961fc40fc5009e03e2fc3788178a03c50f1e0ee2c1b880b8a19c5071e04e2e01c41ec5076281b106b160ac402c50e62031ef02620d1e8231401883e8b07a2051e81d140478368b82d1070f4068a1d440d458151030f43288128be043c01450f228391019161a440a45012287110311702220422801143f081f0b041e03c286e102e1780e1076140b0a19840985806107a141d0a0684003dc3508150a02850e420feec1108010a1f040f05fc0e08360a0b0501820682c0a08320a090500820f02e0e0406050d028081070160fdc07dd06020deef05ee01ee877741bb80bbb0cee02028201400083ff383fe01fe437f20bf803f98277077e41bf003bbe05f819f904fc807e07be60ef806f90d7c87b702be7017c0e7c833e409f011f3007c0fbc81de06de782de075e41af205780edd81b7005e43cf20e780679c34f014f202790e3c063cc08f010f200781fb9f83ee01ee437720bb81add80ee076e41b7205b819b9c137003721eb9035c055cc057039720cb80adde02dc00b9079c81ce02ce603381d39069c814e073770c9c066e824e4027009bb046e0f1c818e068e7c147004721c39061c021cc01b83eba0839001c0fece0f5c1bd905ec80f6077660dd805d900ec0f6cf076c036c86b6415b005b30e6c066c81d706d77006c07ac81d6436b016b301ac0eac835601567fc32b012b201590f2c072cc0cb016ba1a59052c01aee1d5c1c59062c8116021660d5c00590fcc07ccf03cc0dcc82e6407303b3306cc02cc866641330033387a603a640d321a980a9987260326411300133e0f181b1902ae8746065760518091904ae804607867070c030c805743cb81cbb032e0d2e82970306781060206400321fe8025d81fa06fa417d203e81de9c1bd00bd219e904f40f74c1dd00dd21ae80ae9f87170317408ba0ce8085d801707e7409d208e800e9c3ed01ed20b6907ce03cec3ad01ad205681969e09681b9d05ce839a00e761d9c0d9d0334869a029a701340e34831a40b3810d303d40dd482ea00ea7c3b50333a1ca904ce0654c03383d3a03290e94074ee069c1a9d0114870a030a6082800290fe407e4f054e03e480a743938379305e401e4877241b900b93832706724139201c81ec983b201b2435901593f80b203324099208c800c987d203d240e921b480b49c06903a920d4902a40ca4c129002921e48049de089c0e49032486920292602481c49062481120212700240fc483e240f10371305c4004e80e207627c0b103312098900c40f44c0d103e3a0a8901440e44e0c880f1d02448222002261f080f0903840d84f05840184874240e381a1302840c848242436380c1386820282438120b1c031d87470102410100013f0ff807f886fc417e007e30ef806f8817c433e013e3834701474323a091c1ef183bc01bc4023835e3c15e005e21cf106780278c11e001e21f7107b803b8e1b700b7101b8875c035c61970097100b80f38f839c019c434e20a700271831c011c410e200701fb1c1f600f620bb101d80f0ec3b601b6205b019b1e0e1c09b100d887ac03ac6061c1ab105580158e1cb00cb10258822c068760a1c00b10f980398ff0d980198874c404380a630c980e0e8307408380263878c038c40c621a300a31808c030c410381063c00603fa20fd103e80de8c17a007a2001d0ff607f6e1dd007ed06e881740674609d001d10f680768f81b406b4405a21bec0cd181340234401a21f500f51c0ea036a20b5101a80ea8c1aa00aa219500951e01500bed0f288394019461a500a51012887140314702280428801443f201f2303c801f686e402e47e03901d9106c8816406646099001910f4881a406a470548014887244192009230ef60448802407c4783c401c4436220b100ded817b067b43a220d101911c122002221e1101080e08c1820082200101fe1f07f003f086f8407c03bc306f002f08678413c003c387b803b840dc20ae009ed807b0738409c001c3c3ec01ec21b6105b001b0c3ac01ac205610cb004b0e01601e6107308198069860a6002610e300630fe04600861003087bb03bb61fa00fa103d086e802e8701d006d081684134003430f50075081bb01a8786bb02a8405421ca00ca181280228401421f200f21c0e4036420b2101900576c05d83a420d201cedf06760290813b411d802430f10007681884344014438088070843eda0c200f6d81080208400400edbc36d816da036d07e00eb6c1ad80f82056d05e001e0e1dc005c10ce0865b007061ec00ec103600d60fc15800582096d00b60f36c1cd80cda0f410da00d36e1d40054105368650025061e400e4103200136f0e360636811b43480148301200e208310408801083801007e041f0207801b8182e000e043b0010dbe0d80006d0fd683eb016061980098100c087a003a0703400d4082a04050039030640024082200020787c001c04160203001d0183400140432001203878001804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17bd17e44d4a6539209fc9294c37d417fa16f306aa8c22419960a1b056d8381c100a1ff90bc982e4c188617c30571836143e060b0d047d8212c7e913fc985de827f25f930ca90705823ac2f961f8695e4cab44100133c99600823ea4793094106c04f7261c260d131ae4c7c0c2ec60e0a9ce4c385414c929c98fe485bcc1ad6098714c4832a26d9308010bb0833841b012ac999908290265930801047082d841b012cc9854c87a6410d124c9860082f242f920e611fe84832610960b0c9fa4c272c170e0e0a9ba4c7e2c1c152749853d8332c2ef62fb1162448d2613960e6a9ea4c205c1a092d49853d835ec4a930ccb06e585dec130e0b0719b84f926101217c89724c2bc42f913649860082c141a0a0a390bbc8290244930ca90f488360258930bfd04bd835ec13960dcb048d82c1c47113f8985fe85aac135609cb0be58246c2e0e23898ffc820142f260b930be18e62618861f0294c4c29f41c15318984d58d222431308010fe485dec11f60afb06658272c2f960aab0bb582f2c69130db105d88264417223bb09844c200417fa08cb0bbd8261c66e20d0704e58246c100a1ff9046c833641b023909843c87c0a52130a7b06bd8332c1b96177b04c382c1c5f6233709504c2b443f4a17450fa287ad415713409865485bc43d91380986ee87b22501308bd07054c0263d12200986ee85b227fe30c6906544bfc61052169904cc821a277e30c6904344afc6118a1e8d0ba248fc610720b049ef8c5e4c172608e305718e7c617fa16f307098344c7de31f030705823ec13960b869d78c5cf41bf92af18634821a4196208709e78c7f241bea17190f8c832a271e30d6b0bb5823ac199609cb0be58381c11f61f8719b84adc614d208e499b8c2ff42de6179305c98238c15c639718f818304c1c15317184e58246a42e30ccb050d820125ce30df5059a87d64161a2a71856d87b6c199609cb0bbd8246c5f620bf89c38c332c2d960b1b054d8fec63e0a0b8497d8c2ff41b46303093d8c5b2c16753bb18654837441b0133b1853d8d9441af53db184da82ba25b630bd3060a4d6c6120e25b19b888311273630bed04f68346263630dcb06bd486c61396097a9f58c7ef419512eb185fc85c84100926b185da87d127563086505824aac611960bcb066585f2c1c0e0afb1190492c61802210104144a2c6179209610b5387d1c104d2f318f798964415e60cf305698ccc62e660d0a9198c200417fa1fb90bdc87c0c1b022931857d8c4c62f960bca9098c200417fa0d81046582f2c199617cb07158286c15f61ee10f8183364100938318404828245c0130318bd187c0a406317c91fe8c382414812fd1841482f242f9208490ff8821a267a33711070d48f4619960e069ee8c2b441ae12dd18558825c26ba3080106fa82264161a0adb0f6d8332c139608cb048d87fe455a31f6105708360245a320d105fc8286c12360ccb04e585dec1a0e23209068c20047aa223210bbd82bec199617cb050d82f2c42a13d5184008381c1a0e0ccb04e58232c1236215186c082d043ff12e518665829ea6ca30ccb06e585dec160e23209928c38e414723c518541823e41481345184ed85e4c1b960b069428c5d1c158e1f470b6382edc12ee279192c8833ca7723259105794ae464b220e4c99c8c2c1c47230b0d06e58276a5b2308690458892824b231ef30fa585d2c1a1531919d0082cda432317fd05418e7844d2136918fa38289a4d2308290bfe82a0c62220d37059b85cc4198e16c7043887c5c10ce08d105228c2825e230e070bc94dc462d960a9a9388c9a8414813b118b6382cda5623082905138389c3e8e0cc70bd382c5c10d20bb505a24c446180217fd041c830e41482261185418371c178e17369908c300410520a9305be830142fce1fe7040b87d1c198e16c70ba38209c2f4e17170fe38259c124e09d71170829042e6231e09cf0c289c53c31f47049b4c78610e2097111b08234415a208690b8e87e241bda09609170c300410520a9305be85d444f82087106b882884156208b10b8e821a41b5a0bb505744cd86176a0cc491b0c20a410e21f25046885bd410d1396185008394252c31f0318b0c332c2ef5216184658332c1c552e6185c285e142dc60e509d30cdc846f412a619f808c98618020829049b82cdc2e6e1f470b6382f1c144e16a704338371c634137a18600820a42fce0817060b87d1c2d8e09c70ba385e9c124e0da718d0c2904179217c90fe08d2826d4317e7068249a862e8e3aa18fa385f9a554328410bfe4ca8610d222a186428319c138e09169a50c7fc45b8124a1841485e9c2e2e30a1843485bd412493f218fa385a9a5e431f470b8b4dc862fce3f810fa385e9a56430b7905414cc863f1208689190cf08417f93d2186fa8329416260bc49290c341418420a6105204c48611f20a829090c37d417fa1f0306e1821cc2f66095506694c886163a2d009110c381c17253c2185c985e4c14261f630f814e0861482282186bc8341260430a271010c7d1c2e8d3fc185fe8268c17461f0293e0c20a42ea20e21043887fc41162086896e0c21a41832087092e0c7f242de6083d061e87bf243830df505fe87c0c2f8617f90ffc829542fb132c18fe485bcc18160a0b06544d3063f920b7f059f832a2518317fd0ba1832e24183082906b8825c419a20b3104344ed062e8e0ac70fa385b1c144e16a7043382f242f92082906b8825c411d20c1904344d906123a16e30bc94e906180217fd18c087d1c2e8e17a7049b829047f02284185828c10614c60c6305414fe0618020829040b8305c2d8e09c704938369c179217c9063087e2410e208e904344c606180216a70bf382f24160a0c0506318298479020a409140c271c182d3c818bfe85d1c1b8e1f4705e385f9c2e6e0b051f80c298c15052f01860085d1c142e171705208221419f2173104924b4061802082904b8835c43e620cb11080c7d4419a22e018520821a4158e3a018b638219a54030c01041482244192208709600c272c2ed53401840087f2411960d6b06c0821fc1951) (ReplayFast.packedGroup 6 0x3cb5854982df41cda2f3506df8bfc410e20971056885c725e6b2635049f8bfc410e20ad111ca4ccd610521ef306b7896445fe217730438823441a8a08690726827d46c6b16d30685498d610520df50f798bb5415a20a71043882c741632098d17f882f54126a080f04a782afc14be0cdf06ef822fc3e8a0ca50fca829d416260b6306c988b54160e1f3511c84bb56185a28e51caa87d2c2da61772996ac332c18d522d5926a8f3c4542a34d591e8835aa49ab16f317aa8382c130e0ccb053d8ff225eab087d04fe829ec19960b1b0f4d8251c2e0a0a4b1e90828cc10bd395586fa85bcc4b2a0e6d11ca82f54101e094f052f8377c3e7e0ca50589829d4772a3f9504f9821f45a0a20559728827f27f2b327917cac27f41bfa0c7d143c4ee5615260b7d058c8d652472b0a9305be8bfc46b2b171d04b84965610521ef317f28ba54101e2be505874ba563de60b3f100a88a541b16173f068548a561bea0bfd0b7989b94542a31150f818b4545a8a0dbd04fe829ec19960987070585d8c1b260ca5072f4b4561bea0d5f057f832943ec60d92988ac5bcc2ef608fb06658272c14f60b871c724a8561bea0bfd06868f3c41b260b930bb58260c139608fb0f8148056494a25e513124bf9610521ef304a78333c57cb0d0b17f88b51410e2097d1af2c234410d125e58b7989b947aca176307058e6943f0e2fb91e7849b962de60e0705838332c1b960d6b04c3835ec79e238e591628382a51cb1fc90b79820f4187a0a3d055f85bfc15fa2ff1130285a4410e13d65931282cfc2e9e0df505fe891941632171906868f3c410e2179306b585a4417060ccb04bf834ec50f20aac9232c37d417fa39a51162829ec1cf60ccb0b65828ec3ff60b3b04168e314194a179305c188fa412fd39a586fa85bcc1c16098706c38332c2d960a7b0403827f4718a0dbd06528a514414a0afe9252c7bcc1b160d13052f8342a414b1fc90b798382c130e0d870bc38332c2d960dcb053d8266c100e089b04fe837f4718a1705143c87fa42fd20dc49312c2ff43e06177b0fbd823ec199616cb04e5829ec1156099b040385dac3e360b87059f85bcc2e0a39c5048982c4c1c16084f04af8f3c475e139c58400837d4718a0ca51cf888b142e321ff51e78837142e020a309162c27f41bfa0dbd0b9e8a51415fd38c58f798297c2e260d8b06854fd1616420d8097a2c25e41565374586008289c124e1f470b6385d1c102e257896a2c5ff4588a29450f9183412528b0c010bfe8c114588a0b050682820e415460a41060e8231c198e16d69622c2a4c3fce2385066387adc2fc530458bfe8c44415060b051d50824da4f0b0a7b070387bf412da0d9291c2c30042fce1fe7040b87d1c198e16c70ba382c5c124e0a410ba8820e462f13a8585fe85bcc1b26091305098382c50f21f031c42c360c3d152885860085ff4700a0a410ba387d1c2fce0b0506828c4441946173f14284b4162de60b1b0f4d8261c2e0a0e0b068982f127c0b0d1307054b816105a0ccb051d4981617fa0a7b073d8332c2d96177b059d87c0c3ec60cac9c02c20a43de61751041c82c143fce35f90663830d4126a0b1705a248fe6160a0d0505bc8c4426bf30c010bf38205c3e8e16c70ba385e9c124e24f89b7ccff041746177b066582f6c1a7608cd0b964b3e615e609c7043b493e614822ff10ba8821c261f30c010bfe87bcc14a60e530fcf823cc176e08770fa38271c2e8e0c1712bcc8fc4148139798520824e41505317986628263410e13e79849b82a0a5cf31f4705db4d9e65fe20870933cc36942f4a169e953cc2444195d32798b79829ec1af60ccb06e58261c160e3ae8943cc7f242de6173d0f9e8bf225f7317cb04754dee63f920bfd0f7e87cf419520d6b05b585dac199616cb04e587bec1c0e08bb047d8364c7f82098304968218c3d861f6c915cc2ff451721ec31d9c87db444320b6a945cc2ff43e0608630fbd826cc2d960d4705254ece617fa1ec30b618ff6414960cbb06e582d1a4a730bfd0f9d85dec72d21f6c909cc200417fa16f30f7e821f41ada0e0b06718364c120e16cb0bed82cec2e5a0cad05c1880e6198208cc9fecc7f243e7a092d065485fa43ed92bd98b7987bf418fa096d0656834ec1676173b066585b2c1b960d6b04c3827ec1c8e2b6907054ab663dfa096d0b9648b663f9216f306b58261c1c16173d0f7e831f412da0ca90b96835a42e761e8b06e58391a66b316c3052548d66177a1efc9eacc2fd43ed12d5984bc823d41a0a33a906924a56610021fc906fa82ff42de60d6b0f7587cec2ef60987134c8364c120e16cb057585f6c16762d99070585cf43dfa0aad063e82e0c19520ab50fb485b0411992d998fe4837d410fa09fd0f7e85bb43e7a0ca90bba835741031269985fe85bcc13060ce30f818382c3d86087d0b764926614761f3b0bbd87f344ad1209985fe85bcc142609130b4987c0c1c160b830b9e82ab27a3308010b79838ac15560d3b06d8827843e423c190f7e85cf41a5a0e0b04768361c443316cb045d4f0663f920bfd0b79831f412da0ca90bb5823ac139617cb047d87e1c3e060e0b05c188fa62e7a172c9ef4c7f242de632e9043e831f419520d6b04758332c2f960e070fc38eba61b262ae986718382a65d31efd0596834b41b260aed1274c92a41c0d38e984c382e1c199609cb055587b2c65920db093b4c32d42f093b698bba8292a56d31fc906fa832a475520ab51934837f24ad323a905fe4e5a63d861f0294b4c7f24172625a90bb687e1c3dfa17cb05b4823ac1951326985fe85a4c3d160bb306c18218a48d308010fe482f442fa222489034c5bcc1226176d0705822f43df93ba9858982ef415d933a99d5085c5a47530ced06c987b0c13061f0292d4c2ff42de60b930bc98284c122635c89754c7f241bfa26a984b487b2275531fc90b79835ac130e280906544b2a61bba3fc89a54c8ca4176124a9866587cea71530c650f8a4a2a66d9230a9846587b2c17960ccb04e585f2c1c0e0b87057d8cdc246530d2104d84f4a63f7a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ea3053d839ec1af60ccb0b658372c11960d6b0f7585dec130e0b3b062387aac160e1f030705882642e7a0d91123485e44501a0d8106d8832a478320bf50590820625d470bfd0b798ac8c3e060b8306c18e88c19960aab069d8381c757a173d0f9e8a1e41c1617d104d88e3a41b223d189591c5dec3ef608fb066585b2c139609eb045d85dac170e2e83105e8d2f25c470a8312c887ccc19e53a238b798261c45b20e0b0b9e8af625847177b0fbd823ec199616cb04e58381c4d8609eb045d8351c2ed60b8706c987f241bea16f306718382c10fa2d990f7e87cf47fb20ca90bba8d40a4d873d8304fe821f47f2932c385de8dee245871f030f6182ef43f9216f30f7e8dee413fa27bd049682fa43eda22b9045d88fd41c15334387168b90c16323cf10bb58272c11f62fb1058f82b44780608709721c5ff42e7e177f187e8289c124e3c030fa385b1c163e0937053b87edc5f62177b06658964414f62f7d1ec1827f412260c7d1ad64f60e14f60dfd05fe85bcc17f60e0706c98260c66053e838f9982a0a5d072a830fe44da0e1a1625910699833ca550717d11034832a2450717fd05418c11441fa09369241c20a43de60a35049a8347c780626f506bc83414675209249581c331c19ad3303864587b8a46072fb114988db225a07087d1b014d40e12ba0a4a9281c7bcc126e0b370fa385b1c176e097715014d80e13fa0dfd063e8eaa254072591068582ccc19e53c0384938f9f46e8a16c7047c8f522500717fd0bd38219c641a1f470b6385f9c166e0b050682830e462413dfd86fa832642fa236fd07038332c11960d6b1b64891a4176136fd92d48261c170e0ccb04e5829ec3d9629691b6482ec249fb17fd06f185d0c2e8930fd85688d9e241fb1f4706bc8da825efb1edd15be89df615e63b7d84e982a0a56fb1ef30f6e833cc15e60d331b1a4d5f62ffa30411fde4e5f63e8e16c705138219c4db93e7d8bfe8289c124e1f470b63824dc102e276d05414f1f63de60d050bf387d1c2e2e0a770f92881f63dea0d0a9fdec2b446c7a0d79129e49ef61bea0bfd0b798364c6f720983049687c0c4ad216c3045d832ec2d960dcb06c382d1c76d20e0a9d5ec2ff44f0a0d930b968284c17061f029a5ec5bcc3dfa173d07058244c5b3120bd8555834ec14f609b10bc88f7a4142616931e0c48cf63e8e09c7053b821dc4f21253d868285f9c102e1f470b6385e9c124e26dc9b1ecc8346e8a26dc9d1ec2af413152a3d8bfe85bcc15260e5f06428a434168a1f45070587d0c161617e29feec5cf446b12fdd84fe821f418fa2aac9deec2ff42f2a0dd504ea82b543daa0caf058f85f7c2dbe2bc90ffc820143f7236dd8b6c87c0a4dbb360d17f8835fc10e232cd1116881b441da2fad17768fd7419960e071dae4fd7610520d6b051d87cec59d93b5d8fe4820a417fa16f30f798c474533a0b1304898284c1cbe0e0b0f81822c42e620b0b0bb1821a418d20bb50654835ac199608471cce896a43d462fb1058f8275447f217e7040b87d1c2d8e0a77072b8342c4b221ef507264e67674da2fec94cec7f24693a0bbd0f7e822f419520b6b0fb585b2c1b9608bb049d87f3415d9349d8414837d42de60e0b043e8edb43dfa0ccb0fdd82fec6a3a0ca5072f822c410d20c69065e4d47617fa25a906c98260c3dc5311d8414837d41b0e17870fc385b2c1b9617cb045d824ec11d61fcd1a60831a410d208b1072f8329416263aac97f6c37d42d4a0c0d058f87a2c13aa0d5305a985b7c2d7a0b090fec82ba4182a0d670b6382e5a5ddb08290fbd823ec2d9609cb045d85dac1c762ced9a6087f3418d2086904588eea41cbd20ed841485ba410d20bb5193649db618720b049db6c5bcc14761f3b04c387f341c1609130576495b63f760a7b13364a5b6120e0b070b658372c10f60d7b1336c32f43df93a6d859e889b254db1ea1040c4c9b62d7a226d971683774195d2c6d8bcb87e5c3e8e0cc7062b839dc5721206d8b5982ef479592fad8414829ec489a0ccb0589835ac1cbe34c104588efc26b5b16f30bbd823ec199609cb053d85dac170e0dfd14048d302755b256905c94aab61c0e3df506658eaa2795b1fc90414827f414f6244d066582c4c12260a1306b587bac15760dbb06438397c11620869063482ed419521f1d0b5e8b8b4195e3e2d9926837d25c5b0dd5060485f2415d21ea706638259a445b0df5044c8343479e20caf06b582dac2ed61f6b04758332c2d9609cb06e585f2c1c0e08bb047d824ec3f0e1fcd12d487a8c4ad22fb1058982c7c1cbe0dd50b988e98447f132cd86fa87b74499a08991a66c7f74195d24cd8fe4820a42de6218d04f98d13416260a13072f822c410d20c691fe4829ec19960d6b0f7582aec1b760c870654831f42d660df50f8e87f74195e324d85448206411ba0e7504994d1367f92244d8414837d414f60d7b06658372c1ad60a3b0f9d82c1c3f9a0aed063e8d30418d2086904588397c194a249905c9486362de6348d1fe4829ec19960a3b0f9d8261c3f9a0aed043e8382a691b1fc9041485bcc16260913072f8382c116209870fc3821a4199617cb0634829ec11d60ca9063e827f2721b0a89040c4a4361bea0d1305ba87f127c1b1fc91e9485bca6c1b097f0bbf85cfc541b2ff119104c836180217a7043387d1c2d8e17e70563895e2501b0bfd0bb18e2142f253ff58b798381c7bea0ccb0b9e8afd6130e0e0a99facf3c413f923f58b658361a7beb0e0705838332c1b960d6b06bd8f3c41bf921f586c4820627deb0d7f05588397a6deb2e790bd349bd619fe24f49d7ac37d41a1a3cf11a6a82e4a79eb09fd06fe85ef450f124f5860085ff42efe38051442829043dba1747046382b1c3e8e0cc70b6385f9c1a2e0c570f6b82edc2dae08670bab825dc160a0d0511fc8c4443fb20c390f5c87c8c3ef20cc3065182a8c666a2bb5050e8247414e20971056887cfc5fe12bb584148f2d44b6a2635049f8c6d43f7d25b58414836fc2ffe31b592c88bfc410e20ad1046883514185a08690726824641839) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8b1103cc3ac1b253c07873d88d62580f0bfd069d82cec199616cb0bbd8241c7ff71f0305098364a6ff7179305838372c1af6235899fdc32543ea923fb840082ff4129a0b4d0b96497ee3f920df50b7985f543faa0b0c9f7dc20042e5a0cc1065649bee14ee0d0a9d7dc20043f920b110f88832b279f71fb905dc87dd269f70df50f9a8239271f717a30b658241c2f2520fb90f58b1ec3ede256a9bbdc7f2418b617db059d8221c188e08cd0f4582ab456e208d29cbdc7bcc2e8e0ac70fa385b1c176e097706858964470e52a7b844e8367264f70c0107088204414812c7b9aad884ec50f61f6f1e1d4a1ee1bea16f30bfa87dbc5562315b119082d5414aa0e0704838332c2d961eeb0f9d8261c128e16fb04438daec7fba0e0a9b5dc20043f920bfd0b79827cc1226087d052587bf43e7a1f5306548e7ac1b020c3305ae825743e0608191fec85d343db20e429e9dc5a9c174e1f4705e3829dc18ee313b92c887dca42770d6b1cad85bcc1ad608eb066585f2c1c0e1f8714754f0ee3f920bfd15588c56c46420e070665835ac3dd61feb0f9d8251c75b61f0305098d76c19521f3d11ac4d76e1bea0bfd063e87bf42e7a2eeb0bba8e7ac1496082311684eb6e3f920df505fe87ff446b60ca9063e87bf42e7a2eeb048985dd473d60a4b1168828cc16ba0e7904188206246b71f3d0f7e821f442b5355b8bbd8cbac72b70ccb06718bc4262b73e5b10adcff745dd53e5b840087f241bea0bfd0b79827cc1226087d197582e4c3dfa0e0704838341c160e1f3d066585b2c13960dcb06b587bac3e760947041582d6c2df6088704958256c13b60ca90bba8292c73d60d81164d87d8c125a1f030fe187db25937249b16548826a49370bfd041987c0c2e9a2bea904dc20041bea0bfd1a8d87b0414660c330f81837643eaa37eb05864d46e1bea3a1b0586830cc17fa1f030ba68390c6fd61f65120d4e86e17fa0c330f8185d341c861f530bb28906e16ba095d040c87db42fa20d2d06f0827026fd71f530b5a827641c852beb86fa836cc3d660b0d07218376413b216b49cf5c20043fa22a6d0b76487ae13fa087d17ca4bbae2de632eb070588c8447a209869975c5bcc2ef608fb06658272c1c0e0b871475c2e4c61d709130705483ae100208050ffc821e43f720d81056c87d7a66d72bc90402894a42db216b49ab5caf241009256b840085bcc3d4636ab17d88368c2f46177b047d8332c13960c9b05ed834ec1c0e1f1b05c38aeac584609130b498382c2e7a2785156c880e419592bab86fa85bcc2dc60d9305898244c3e0a0e0b0b9e832d43dfa084506288f0626d570bfd0b798d5cc10260b1304898284c2d26256317ca87b745d96377305c18360c74460ccb069d8ab642e7a28790bbe8382c2dd20d870b65827ac10360e5b058f89dcc13aa0c01041485ff47e960e5904ac8356413ee0b8f05b787bbc1bde1fef0fd78241467a608650bf38305c3fa62d590fa38271c1cde17a706d38f62c5fe2086906178fb2e181217c89765c20042de63fc10bbd823ec199609cb069d82e1c1c16173d15ec89e1455b20cc11b7c4fd2e17fa16f30b598ddcc1d060b830bc18360c74460ccb07158326c1a762ad90b9e8a1e42efa0e0b06c382e1c2f0e16cb04e58372c145609eb040d82eec3d961ebb044d87c743e0a0b1f04ea85efc3e9e27730fbf8219453153d8b8400837d41cea0c5518794e62e166a178494c5c20041802388b170585cfc1cbe177f1605837744fe60caf06c08366474c20e411c104e22e180208290bfe832442f521fa9054785fdc72160ddd05bc82bdc15060d99049b8da445401390b86828f1f4182e1f4b0b698b3e25c1708010bfe87bcc1ca62a5306ee89fcc53e60d809605c5ff42e8e0dc7142887d1c178e17e70b9b834146fe70ca3054149fce10020a010fe885b341b120be106d085b7410320d15063c4a7ce10a21f8498f9c5ff42f4e0867053387d1c2d8e0bc705db82cdc1aee2e229e79c20041bea1795056a8387c1cea30f386448225410320ca1053c4ddce76e60bfc93b9cf5cc163d3b738f818218c2ef60ccb0f7d4f5ce59522a7896b9c377413f9357385fe8a9cc64260ccb0f7d8381c1b2616e304c18338c584622c29539c81cc3dfa0c7d19614f1ce16960d0a9639c274c133934738b69891ce176e0af29c39c5b4c15e5287384eb85b1c102d207385fe85bcc2e7a319316118aacc7f2a0e0b0bbe8261c1b0e1f871ac98332c2d9617cb0703822ec11d60d9304c18e5a47fb12ab386fa82ff410fa09fd1bdc87b742dd217751ac98274410623b9306658251c14961fd30b6187c0c1d060d9f058f899e452660ddd153c4a4ce426617bf1619484ce180217fd072c8256416de1eef06f787fbc1c0a09d519e94b0ce10523dd31869836a417520dcf0fe78313c13aa33d30682825e414660e4e99e9c5f9c467a0c169ee9c300410520a910f8782a3c2fee09d515698a804124e3e7d0b6382de47a912ad38bfe82934191a0cf305db87d1c2e2e093715908249261a709d515298ed4c74a61ebf12418297a76a71fff05af8f00c450626f5057c83414182e0ddd05198271c2d5e083f06d38366418920bc89d29c7dfc60a52a538bfe87bcc14a630f90baf823cc1af2087711408341260a7082914018f00c10d2379397f88234410e13b9385fe87bec1c0e0d9304c1824b44571359393de8cba41c0e0ccb14ac4c64e1bea16f30b718364c1c0e2fdd066585df4130e37b9070585dd410020bfd0b718364c1c0e090706838332c2d9609cb0465835ac3dd60b1b0f9d8251c15360dfb16cc8292c10621fd10b6187c141b0228b9042885e0c3f0932138fe485bcc1ad61eeb0f9d8261c77c60e0b0b9e87bf442720c7d14ac85e4419513be3843e8b6642fa237b891f1c20043f920df505fe829ec1cf60d7b193c8332c2d960dcb043e8232c1ad61f3b0bbd8261c128e0aeb0f5582c1c1b260983134c87c0c4a720bd10be8891a42d86092d06c0832a417620a4b06a08f5624ac708010fe4837d417fa16f304898284c2d26) (ReplayFast.packedGroup 6 0x2c8f072387a2a453f174f0fe4832a41ad6176b0475884ec199609cb0be58381c108e08fb0fc38ea12563f0c110bf082902463f08010fe48ac5c6fae23ef054083a0416e21771059485ca41bea3fef04068377457de0bfd06fe839ec510e29e719d885b2c1b060c470f454ffbe57de0ddd056489fbe1bfa3bef90d8839aa57df173d14f38b2a247df08010fe4837d417fa2c6f0514838a412521f3d12b7826043f320a5906808280c1a0620fb073d825ec1af629e70b658272c1b960ab506fd82c1c2f2616b31eb78218a56df0a110ff08290246df1ef104694f5be1bea0d551bbd4d5be13120ac892b7ca1bc41f6216f0f518cec242df0df505fe883ec510e29e719d882e0c1b0617a3055a8ec1a58df3b0f1837838fc10fe286f9b9b8b2a260df1fc905fe85bcc735e083d051e82bbc4b8233af99d8839ec510e16cb05c182cec2e5939af840082ff45c5e1f99042c831642dee096f06808280c1a0620fb073d825ec1af629e70b658272c1b96173d059582a6c2fb60b3b048d837ec160e3ba70bc98e4bc2d6608629297c7c747c59392f86fa835541bf216e105288ae9a5c5f1fc906fa85bcc649e0bd50bea87f54106a1ff706078353c197e16bf04df8ef3c123e0d55121b8c584606d3bcf86fa8973c18aa0b0d06ed85f2c16f62ca892e7c277c439e1ea319d88b2a2439f36cf062f82c4c559d36cf847a8369412f22cce9567c364c160e0dcb06bd8b2a2599f0df505fe8b2a41cf60b7b14438cec42d9617cb0bc182a6c1bb6178512fd87a7c1caa08df0fec87ad4140a17e7040b87d1c2d8e17a7053b8395c4b222ff107264c93e3f920df505fe85bcc751e20fb053d839ec510e33b114f38332c2d961ffd05c18360c3d4617a304f985cf41ad61eeb059d8ec1c64f20ca90b9682fd478320b6d1c864ea3e10021fc9058887c44411e2ca89647c5bcc3e76098707058244c10fa0aec9047c2ff4510e29e70ffe85cf44c093b0f840087f242f2a220f0440832042e221f110f94822a47c1e09d506fb4f83e541e173d1d7d82cec71f62c069507cc45c5f622c169107c93dc69ee30370665835ac3dd61feb052d85dec190e23f71efb825bc13be2437046a8247a47ef0ad50fef4f7de3f920ca9063e883ec1af60dcb058385e4c1b260b1304898284c65ee0ad505374cbde7f822fb104998275479e534f7856a82f7a49ef08010fe4837d413aa1ed510bb8260412de0aef04378c0dc41f60ccb05bd8a79c1ad617cb0f9a832a41bb62ca690bbcb1dc606e2337066587a8c1196177b161b8227c123e2fa6963bc20041bea0bfd0b79825341a9a0b4d071f821fc16021f01056f8dcdc43d628b70b9e85df44a2e0913143c8382c1cea0c8904c38361c199616cb069582b6c1a7609eb0586822b410320b350be882942516f23fb0f7e834ec18fa0ccb1a004dcde1cf629e70b6585cf4167623fa919bc37d417fa303706658232c2ef62c37044f8247c143e20fb14f38a21c6762173d0f9a82d4c17063b06961bcaf24506e243792fd8bec468a1283793a48bf5a606f0adb053d897ec5faf25c1107d4df5e17fa16f3058185c0c3f26085306298302c1416088f05e78200c1c0617f3194b87f245b2e0c290f9e8fd5a55af0c010bfe83694160a0d0505bc835e472f138d7849b8940c3e8e1f4b1a394fd5e1bea0bbd06ee8b2a47bea0a7b04bd85e4c199609cb06dd837ec11ba086304c4835544cae0c3e972bc29ec63ce08dc932bc28543f920df506ee8b2a47bea0a7b04bd82dec1b260ccb04e585f2c162608cb0fad839ac1bb61f7515e482c341cd21ec896cbcb2a414f60ccb06b5836ec65820c7d06ee82a2411b936978bd3821a24d2f0a970bcb839943d2932978fe4837d417ba17550fd985a1c3d0e0ccb04e5835ac12f609fd06fe831f43e7a0ca8958bc7f242de627a7041e85cf411fe2a16928bc364c49d21f6c948bcb324105131178b7985dec11f60ccb04e58381c170e2206950bc2cfc602d32178b698342c1b160e0a960bcb39c2f2534178f79831dc1aee3682940bc9f9c2ff930178ba78243c5fcd3fe786c882ec25fcf29e705df883ea4fcf174706e38e5ec50a21f4705e385d2c1a660bb70b9b89df253cf26e70b794c79e19960dba90f3c236415b216b49773c7e546dcf0b35058649b9e14f60d7b06658372c130e0b0711034b39e1c0e2eeb06658244c10fa1f3b05764839e2ffa174705638371c3e8e16c705e382edc12ee173712c88b99c19e6397b0579834cc76f921679e9d837227ccf086704344b99e608217fc9b33c5ff42d4e34a70fa38298c18c63e789e33c25dc62752c678bdc836e43ee92467860085ff474820b0505c08a9827f4f244706564be9e676220fa9bd3ca08447f127a78fb78ce9a774f276906fa4ae9e119a0aac99d3cdfec3d4629471e538e69c1baa1f2e9cd3c869c534f0dd504ea828ba434f17a311538a21c4b820dd50b47833dc165e256a9153c37543d5d3ca7847f89c9a594f0e7505864d29e2d4e0ba70fa382f1c14ee0c771dc84fc9e1bea1f591cc54dc9e6d920db09393cac9c46b13b278b638249a564f0df505fe85bcc14f60e7b04bd835ec16f60ccb0b658272c1b9617cb06b587bac130e0b2b059d8311c12561eab05838376c75f623fb06c9897ec510e0b13048985e8c1706172d055685f3416da096d07058a03417ea0ab50f9a832d4658e080105288958c1b62170104f04cb1e10021fc90480832a410320b89065787d3c1a1e08ef0bdf85cfc2efe0e5f06cf82c7c2dbe17df06d2824441b3209790fec8c842528f080106fa82ff4101a3847070082404160208ff1c4385d342f460d83059f8ec1a488f27b104834e11e780e16cb059582a6c16760d8706238ebec47f608ff0fe482ff42de6388705c18360c2f060aad0b9687a2c2f9a235906bd8372c160e0d9304898382c106a0e290bc287ac414a1388791ac8a21e17fa0a7b06bd8332c1b96177b05838ffea760f35070b9682cec2d960e7b12e08daaa6a0f16f30be689e144ad60ccb073d835ec130e16cb06e58311c160e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xccb0b658272c1b9608cb0fd5835ac3fd61f5b051d87cec15760dbb0bbd8321c130e0aeb07358246c1af608050ffc897043f32175933f08243cee2265e13208982441c061eaf2448835d41cea3009073c522463f920ca904b48e022c1231fc91d5487fa4dc215f118bf8836042db23908bb88c7f24802208ff3f088253c2d9e09cf0be7834a479f65d21066c85b642f1e0a4f0b6a87ad412120d990fd282f4c182a099706cb87d1c198e0a77052b8ae42fc2364110bbe9b84610021fc906fa82ff42de60e0b1d5485cf41aea0e7505f4827a43f9a1f1d2a0887ff41cf209a1047690582a823385f05fe5904610021fc90f7e87fa419522c6706c082b0411821f68a008c7f2413fa0dfd0ff4823fc2e9e3aa8abf0cec9c134d67e186fa85bcc2fe6178b062585dd416ea097504fe90784cbc25de185fe9c7843e060c23043c92782cbc308010fe482dc42ee208c90b47527861bba68e0b8f0c200417fa1ffd37705078610020b4933709bb861cf2170104d085a84c2c166e185fe8308c10f254e0ad70c30047682097105138249c3e8e16c70bd38269cd9c30bc917e883124148154e1840087f24d1c217710fb885b72d1c3178930b05238610021fc905fe85bcce8c21fd505df999841c0e0d07058397484199609cb06e58280c11961f5b055d836ec190e091b06bd820143ff225c10f6c836041b7217b904d085a8482c2178b0625985863e3a16dca0b0c7f243eea1fe9268087c7413ba09330b6e5998617fa16f30bc982e4c10962b7f3440897042d961f7b06c38382c2ec61f6f0f815d18610020df505fe85bccc9821ff30405827cce8426da11b2085b8c1c0e0907068382c1c199616cb04e58372c1676091b04ed82014161a1f9904c28c224129a0b4d04565b686177e1fc906fa82ff42de649212e9082e4c3f164ca104028286c12360ccb04e5835ac2ef61edb04bd87c0c161a1efd0f7b835bc2ede16ef06d7834d42ed20b3d065485ba41b32207ea650c20043f920df505fe87e644e921f030f7e85dec3ef608fb057d87cf4199616cb04e585f2c14360d5b056d827ac2ed60bcb0ffc82c34195221e706c0832842d420818ae90c200417fa0e0706838332c1396177b048d87c0c3f320804a490c7f241bea0bfd0fb185e4c1c0e0907068382c1c199616cb04e58372c14760b5b059d8246c13b6082d040282c34148616d90456835a42d6974218fe4837d417fa0bbf3f608280c4e9263c107038241c1a0e0b07066585b2c13960dcb184482d6c123609db040282c342db216b50bb485ef43df963c18fe4837d417fa16f30bc982e4c18861f8b040287bf41c36091b0b658272c10f651c18f6d82c3483831769065e5fb0610020df505fe85bccf08277010fcc820141c36091b0b658272c10f617fb0f6d8341c161a179305c987b8c3f1608b5133659306100216f337c09c5041be60bf332a08272c123608fb040287fe42f320bbf3ba0c7f241bea0bfd0b7987c0c4e9217630bc98381c160e0ccb06e5835ac13b60b0d0b4582ad47d621efcb2a0c37d42de61edb068382c3415161792b8a0c2ff42de668412720825bc15de0a0320205390617fa274912e09e104a4820ccb050d8381c100a0c430bc95490617fa16f30bbd8261c1c1625fb121b87b6c188609cb048d82012f0830bfd14b092402d0830bfd0b79838fc10fe0c032020c382c92025f8186658261adf03778105df97602ef03080105fe85bcc3f32096f0577820141436091b06658272c130e0d0736405760617fa16f313a489704b5021f030fb185e4c486e0e0704838341c199616cb04e5828ec130e0b3b048d820b41c1608050b9e8290c2e595a818b7985dec11f60ccb04e582b6c1c0e0b8712fd9b20655d21792a640c2014170a091b0f828272c3d8a0d0705c95a206100e0e1b04838c5faa10317a7043387d1c2d8e08370beb8a9ea9e030c850fa25dc061cf60d7b109f8d4fa8e030a4d06468a45c2f4e1fa7043387d1c198e16c705db87e5c2d2e5500a680c7f2456fe6900aa80c32cc132a1f7305e983992b2030d2305415a4063fd209fca480c37d414360adb05fd8381c100a0b0d0bc9836143dc5760187048302455916601972b827f28c031f890b5883462b4030c01041485ff4502e34ff0be482f241c120c09052087e2473fd740186008e0c4105164018bfe85a9c174e1f4705e3824dc14ee0c7712c8833cc5e6208b305414dffe10520a27049387d1c2d8e17a704d38f92410d135ff872685ed41a1539ff843485e9c10ce0a670fa385b1c178e0bb7059b835dc65ff2591117fc2bcc13a616d313bf4d3fe2ffa16a705d38d29c3e8e0bc704e985b4c126e277f9a0b82a0a76ff0ca106c04adfe14f6097b06bd8332c13960dcb0ffd8246c160e317f8ffc82e4c138a1712973fc25f41a31367f8bfe830242f9216a705d38d99c3e8e0bc704e985b4c126e0a8317338d05a40ff17e10600820a418220a410ba382b1c3e8e16c707338219c10d20c09125f4e6fe5cce280294dfc200414f60d7b06658372c3dd61eab040c826c4164223c8915fc339415ca0ac105ec4d2fe10d224bf846882ba2717f08010ffc82d0417f120bf848482f4c14920cb310b349cfe12120bd310738d99c64f617c89e9fc5b6c13b6353f8b658372c2ff60b070f7185e4a427f0df504bd835ec16f609cb06e585f2c12360b0706ed820142f260d8505864e0fe2d420d80941fc39241481303f975882002407f0df5118f85c643e320c99050682cfc10020bfd106f826043f320c590b7b8263c15de0bef06808280c79e20d6b0665834ac19360bdb069d8381c2f0a0d9305288244c50f22ba6906fc200462be0e0f05a7821fc14fe0b010f808d00419960d3b070388fec1b260913143c4c57e11fe0b3f132f4f97e182217e1140b829024cbf3b9f067e82dfc40be1793048385b2c16763afb114f4e17e3e060823061185b7240bf229f040087f242e221f1114cf4ee7e733e1fc905fe85bcc107a0c3d051e8cebc15f9399f848788a7a533f0bfd1d7d834ec2e762c0706658372c1b06) (ReplayFast.packedGroup 6 0x7d698b6f824242f916d698b798382cccd21fc90bde8a5b43dfa0dd50bb485f2413ca09090b6f585a62d4e09a70fa385b1c2f4e09270438827444db9666986fa827742f7a1f5314b685cd4161a08e504ba8299284d31fc90b7985d8c1c861f0b044587bf43ed23eb0a234c7d3c177e08010fe4837d417fa16f313a49d4c4a652179305c98204cc1520cc30ffe947242f860c1305098370c1c260bc3066587fe411960c2b0f95835ac1b360a5b0fad8386c123616cb04e58316c2ff61edb0f7182fcc2e160a8b06458f3c4161a1efd063a87fa43eea085d072e832a4142a1f15047783194895209e5056c8360412420da104e8950c2895308010fe4829a41be20bb106c0824c41b4160a986fa82ff48d927c0906218201414360e1b066585b2c1ad6087b29e485c643e3234c0a994c37d41c0e0d0705838332c13960dcb0465828ec123609db0fe6820143ff261290b8c87c648c1161298400897ec985246c92e90823bc2db21ed90fd2836642dbe0d810b6a836e42f720ca10bef8b23c1afe3ef5058e96b82985308010661821e43f720bb906c082b64fa6208ef0bef85b7c1b320ad1066a824242f9216a70f5387d1c198e0937058b9b622b7930d610fa7823bc939173c9a468835aaa7931fc906fa82ff42de6179305c98310cc9a208050fc58212c12361efd04e59470293930bbf13a492b22a3930bfd050d8381c3ff217c305c95bb2617fa3cf11d7a835ac2f865130a364c37d42de609f305f99fd2295930c0106fa85bcc3f4a0ad10bf0830441482174704638371c3e8e0cc705e38345c132e17372b44827cc17e64c493fa4da5242f260e0704838341c199616cb04e58232c1ad61feb0fad828ec3e760abb06dd85dec190e098705758246c79e208050ffc9dd0417ea7e10b4a4c37d417fa16f30bb182a2c19161f030bbd87dec11f60afb066585b2c139617cb06758286c15b608db0bb582f2c100a1ff91e789b126c8220b0ca624c7f241bea0bfd0b798330cdb12179305c982a2c191608130be18284c1c261ff9050d8246c199609cb06b587d6c3db63cf1058687bf418ea1fe90fba828541cbe3ef535e85b626100217fd07038341c199609cb04658246c100a1ff90bac821e41b020ad90b6f87dfc3d6a0a8306f183312ad1308013c8491c241c0e0d0705838332c13960dcb0465828ec123609db0fe6820143ff225fb0bac9fc24f812087906c082b642dbe09090f5a85b545b617f09840082ff43ffa1ed906c083284591e48e0a384c2ff42de6179305c99f4243ffa64d104058212ce8417d098b798f4fcf8121ee312fd8304c17f65f8107055e4261bea0bfd0b8c87c64cc127c09230485e4c17261ee30be185fec3ff216cb070d59826f4124609a9048381af4130bfd0bc98310c100a0a1b2904c332c1ad634c0a104c2ed410d17c0985fe87c0cba42177b0bc98332cca6164098b5e8b8b288130829045887bd410d20bb507265c02616fe0bbf3df8580262d1a0cc4a004db2c413f97ff1873d8d4fc1af56ff186fe8f7d41cf617930b6585fec3dc57bf18b7990dc413e60bf326789a7c4c7e31fc906fa85bcc1916168b0bc982c1c555a0dcb04ed835ecd2020b0cb4f8c200417fa0dfd1efa829ec12f627490bc982e4c199609cb0bb18232c15760dbb0bbd8246c3e061f1d0be18370c178638bf06c082c8419b94cf18400837d417fa17191d7a8f3c4555a0d6b05b585dac2f260ccb0b658272c2ec60a1b05dd87b2c3d7608fb0f8187c742f860dc305e183374717e3f450ffc50dc61bea16f3059f9f9c43e323af51e78835ac11d60ccb0be587eec14f61f87065e8382c3f160afcbf38c7f241bea0bfd0b79981c419960a1b056d87eec14f60bfb0703837f413fa179305c9832f43dc61f8b0bb487ff418860e0b058682fe41b0e09c50b658201ce1a1507195818389ac0e31fc906fa85bcc3fb60abb06dd85dec130e1f1d0705916c4b56209fd073d835ec16f616cb06e585f2c10f60b0706ed832f4172617691064516c617fa16f306fe8f7d412f6179305c9896a413961f8b05c58304c12361f0306218c0fc3d9a175cbd58c5b2c10f55ab18fe4837d42de60e0b14e487e2c1896176919c882e4ad96316f30bde87ef475522aad066585e4c17f63302b458c31b414da1eed0516542c618220870b058c30042ffa0a27071387d1c198e1747050b824dc162e0a41064282a0c2da2173906f18afc2c6630a7b331889d22fa630e5f04d28367ada630cbd066587eeaea630aab18b08fe22ca630bfb0f71514c6163a0ad10738564c6199609cb1d54825ec1bf951318665984c614361ff8a098c5ff43de60a9305298394c110656318731823cacc630ccb04658db22f4630c0105e482f041b914a31841487bcc126a0a5f04cf9f0c657e209a526185b0c6a8626dd0a618d3344e8631f47068b550c619fe1f7f060085ff41b3e097f072f8269499a21f47041b9af44198e08c705eb834dc1482089d054183824159a5dd0b5e8c279c3e2e54d0b9e8c5ff417ae0d37044e82a0cbba309d305ce5b7461052092f07178269499a21f47068b83314131a46d10f9285be413ce0de705f38331c2d8e09c70fd38239c154e5cd0a368c20a43e2e0897064b8331c2d8e09c70fd38329c19ce5cd18434835241a314cd18f7385c5ca9a316f90f925934617fa0c430bb182014a48248d186658286ae1a30bbd0b895434610020bfd0b798322c8ea21f9905f7820141c165f81050d51d462de663510ffc8286c19960987047f8382ac6a308010fe4837d417fa16f30be182714d8a20805050d8386c199616cb06b587fac16360a3b0f9d87fec130e0a9b0bfd85c4c1c16080331288cb041cea1fe905f4839e413425450b128c7f243e7a0b69264087b8ad8a30bfd0621823fcb72154518476824b43f99445184008360411960ccb06358e022e0a3080106b582dac2ed60ccb0b658272c18d608db0f658b19c1b020ac11c0456e4617fa3ef10b7952e46139608fab9c8c5b2477de09fcb1c8c2b041b0143918400837d417fa0e0704838341c160e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71c5864d82a6c199616cb073d9bb12bd8b0ae30f455bb1613fa1fbd04fe837f42f7a3aa8a362ca9e4163d7ac58fa38271c2e8e0c171b245cb1615c63ba6a962cbfc45a0162c5865a87a2a858b1fc906fa82ff42de61fbd0bde832a41c163aa9055a82b8c501a0d93056187c0aa18b1fc90f74827a4537e0db0afa2c20046d9221c10bfc95d1611820bb0b3a2c20041bea37271b6493be4c6614b458f7985f9c102e1f470b63829dc1cae25911aff535162de61fdb055d836ec2ef609870f8e896a41c1617bd3efc54516e40a3df4b0a2c2ff42de6179305c98322c2ec6170b06fe87c0c12f60dc304e59de12d48b7f8536228381c160e3df506658372c3e7a7f78b622c5bcc2f260b930fb19f9e418260e0b04c382e1c199609cb0f8385a1c11f62120bfc2c5bcc13e60ce31ffa85e4aef0b1e870bd955e1610021fc906fa85bcc699a0c55072a83554b10a7205058f85e4c172608653a028322c3f161fbd1f068382c7552287904b482da4170e0ccb04e587f2c18d60bdb0f65833243d120d81072099214d96239f10fa682a141382175906878397c2fbe08f504bc8bc0475420a04b242c2ff410860c4304e0562163f920bfd0b79837f47bea0a7b073d8b5242f260b93066585b2c16c674050409835ac15760dbb0bbd8261c15d60c4705de87e2c3f7a1f1d0705832a4501a1f03070982f0c1b863ef5066e87d243ed216912082c367c1cbe17df0b6f82c7cfa6208f504bc87ad43fb21f2506629d0c42e2d7205870382c1c19960dcb06bd827f42f7a1fbd1d545d01613fa0a7b073d8332c2d961fdb055d836ec2ef609870623896a4cff17ff9840087f243d220a6906c082284199167f985fe85bcc3e3a7df907058322c501a1f0331fcc2f0c1b86175cbefcc5bcc17160c130bae823743d121eccb2fcc7bcc2f2e0a77199882652d3f3173304598342c15063b1104bb507e62ffa34a72f7cc7b4c1ba6277ea77cc5fe410aa0ca1073c59be6130e5ab0a37cc37d42de60987168282dd41c1572f98b649ce4418d60e6b0fde85ef4b2616cf985418374c2ee574f992c8833cc15e609d338bc5e3e63f9216f305b482cb4c2f170f98b79827ccc7e160f98fa08360281f308c31bf95fde61af63528afbcc38e43ef20a82a7bcc20b484f17779840087f2443126d7919b88261c170e1f8706658272c2f960aab0f65823ac69116d79840087f241c0e1707066585f2c11960d6b18c45a5e6173a0bad06ce5c5e62ffa38d71f41585e619160cbca0bcc272cda717e7985fe85bcc3e065b910bbd87e2c40a9667984bc85a528cf30af306798328c76f96a798f7c9cee294f31f6306718e5c2a4f31f3d1f06589e67f4e1792a13cc7f241bea0bfd0b7993ee43ec60ce30f818382c18260b93048385b2c16761f2d0f9e96ac41952177506198292a9f7317931223822b2af7308010fe488c0c6e4e0bb11ff385e44776173b9871687f74b1721ea30fbf8366493716db98bd38219c14ce1f470b6382f1c176e0b3706bb91ae293735ab90600820a43f0208f106788375469fe0dc8a75cc2ff4177e34c119e487c0a8d7317fd06ea8cbfab57308ef355cdcae495730dd52d005cae618020dd51f2f58ae63de61747056387d1c2d8e0d17070b825dc190a0d0b05f187d12b173700905bf924e291730a23069187c92a17309f50685582e6176a0c092b9c5fce62de60e0b0f718261c19960bfaab9cc5af415d167398f79829dc3eee3c72ad9cd9504da716b398fe4837d4160e296d06e58276c1af6759905865b4e63f920df50f6d831ec12f60b0d20e087bf2b2730abd0fa389bea92735bc9223482efcc7d2179305c982d8c10265638a71cc5bcca7320e0aab1cc20041802082906fa82ff42ffa0b3f0fbf823bc3e9e6ad9058c8283479e20d6b0bb5823ac3f4a0ad106658272c2f960e2b050d8216c3d9608fb0fc3896a41afe322105138389c3e8e0cc70ba38209c142e1717049b85b9c162e66d90f5c827e42e4217c306c087c0c1c820d41074187e0c14822a0904f282a0c3e6209cd064285b7c3e4a09610b6a828646ffd66d985fc8e2fc2eb260092e0c5ab6617fa16f3224c949642ec60a8b06459d9643f4a0d990568985a4c6b20ccb0bbd8261c3e0625a90be18384c1afe3ef505fc82c746442091b05138272c3e8e097b0ba382b5c3dfa0dbd040e8375449916359840087f241bea0bfd06758286c15b60a7b05fc8c0fc161a1efd0be1836043fd21f0306a08250411f61f6904e585dac1951765985fe8232c17960ccb0be58286c15f60bf90be187c0aa4b30d99040082ff42de6559906658286c10b60adb053d82fec607e1ee30fc194e641c160b8704e587b2c1b020d410fd282b44c2d20dd506fa85f24121216df04f285cd47c1a256ca9ccc7f241bea16f3042587e2c161a256d3accc5da43df9559985fe85bcc3de6177b04c3896a41c160d7f06c58304c3f4a0ad130b482c7464421f0305138389c1d061f470663829dc2dce0b17066b8342c2f6a0abd0662829b4159a0ab9048485b542f914499840082ff42de60b4106219bc643dc60bfb066585dec130e3970b78cc200417fa16f305458322caa321efd053d8332c11960abb06dd85dec1b021f1d0f8187c8416420dc30b6e554661b320801060082ff41baa68190f818284c1c260d7f3e9896864199608cb06c0824841a420ad130b4983a440615a19871597062d4330c01041485d1c2f4e176705209180410d15c19860087ac415a26169058e87b842f923b4104908ff42d0331fc90bbd823ec15f60ccb04e585f2c1a560ceb0bb59950417961fe91b64832a412a21fa50568985a45c921f68b1f4c200418020e0704838341c160e0ccb0b658272c1b9608cb06b58366c2ef6098705758316c2df60887048d8276c1af60b3f0fbf823bc3e9e3cf10fd28366415a261693fb485d6416820d81049083484c1d20a41070482b341c4217c70fe387d1c198e17a7071389b72c1d317471cbe82b1afed3080105fe82fe4607e0d8106a085d0412826d69213487c0c3f720a650bef8d3ec19aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc914e487fa4ca815f7586fa85bcc15c608b510648382aceeb080105fe9f5d43f32085904b782bbc2ff26375bb9a955d286eb1ed1305c5f5d6bf6a6d74aebac278c13156d7585bf837d4167e7e74aabac5bcc1436091b06658272c12f60d0706fe827f48b4a1792a0bada4942f917e758b79919d41aaa274906fe827f4e1f27fd4a33ac37d417fa514505c985e4ca0ea0a7b04bd89d24199609cb042a82aec1b76177b04c38246c816a6ab50f8e87c0c3f7a63f8a83ac5bcc1bfa09fd06458f832bf6b1fc906fa830a41c5209290634920d42f2a0d55052a821543e9e34cd3b9a832bc2efe0cff2ada5b6d6149a29171b7a87dcaab6b173f042e85efc1a1e16df05e9824241052514505c985e4c2fbe0d99355a837f413fa0b3d06de82ef4a10277d506bf5aad610020bfd053d839ec52120ccb0b6587eac15760dbb0bbd8261c2fd61f1d205a87c0c43820dc305e1828042f120cdca05ac2ff42de61ffd0bb198cd41c157735850d8246c199609cb04c3825ec1a0e4b35acf282e4ae66b0a492380882fac66b16f328a29e8548c695d358600820a42ffa0e5905ac827dc16de0e6f063782f4c1212081504cb8365c3e8e0cc70bd387a9cbba94e35a8a282e4aec6b16df0bef83664417d4635840082ff4a28a17bd05c985e4c13fa0d130621829ec12f60ccb04e587fac1576091b0f8e85fe4cc0216a1073c520d62de6274906fe827f4117a7fd5b37c93054dfab0ccb0fc588882efab08690424833d419620dc91f9096f92d7ab16bd0fce52f561bea0c7505fa90e44172650d10bc957756522e0869042483722ebab080107358246c3d9216c9040287fe41582383eb8eadbb54b40151d586b58332c14360805382887fe2ddab6db9148b53b562d4e29e10bfe85a9c1b4e0ba71a5387d1c138e0bc7053b8305c18ee259105828341481f20cf2ba6ac300464a217fcb26ac5fa413f944d58b9083602f1ab0829191082c74144e09271da087d1c2d8e17a7056b8269c10d20bc912648306410394755843482f242f921f891fe852d56d9c20c00b9aac2bd41a1553558bfe93a54daaa3ab12fbc83412daab17e7040b87d1c2d8e17a704938a832f2ab08290f7985d1c158e0dc70fa385b1c178e0c5705db8219c12ee173704348bfc44b222e67067a85dcc94ab0e4d0b99949561b6a0d0ab12ac7f24d0aa0ca906b585dac199609cb0555831ac3d960bb121729c592d0ab1fc937ca827f4e7220d7b0f748372c3d567164b7cac7f241bd217e93a7255e563f7a0a89330051e5610ce16c7056382cdc8e4a39beb9cac5ff441ce4725274a8b99c932a2d0105138249c3e8e16c7053b8205c3f6e2591374a526562ffa0a4d17f885e9c3e8e17e705db9ba568cf20d04a74ac24dc166e56958fa385b1c144e0867150656a562ffa1ef3054985e9c3f4e0867053387d1c198e16c705e3822dc176e1f970b4b835dc4b221f7305e98350c2da60e6507318342c1a460af50f4a53c561bea0d5505fc55c561ae220c1298a51c5618021fa506b8825c42ea20b31052054c563ea20a40b18ac2754135d4315860085ff475620d05061c820e478a155158bde8382aca2b1f51141f514565fe24530bc8ac32c41039591586fa85d4c11a60ab5056c94594161941158f6c83602fc2b0bd30bf257856128e6dc4b70ac7d442e120e20bb0adace418ea4391359c51856105a1f2cbd0ac2e2c17255a15860085ff410ca3ab1290ac34143ef217791cbc5f056176e7ac5043b5b056174a0924a60ac5bcc1c16098705c38332c13960e07047d8bec4a3921793326896e42802b0df50f7885cd415ca4fe5846482454161957e58f7982edcb2727ea4bdf2c278c74795be5841485e9c2ece0d19043454f962fce0c170fa38271c14ee087712c885dcaebcb17470fa38309acbcb0bfd06c982b0c2f2559e58b79837f413fa08bd1ba4547962ed220c91d545079610020bb138b287a4411420d80bb72d76943f920dfd175482da41cd60bb104e585aaae5cb0df5062a839543ebd42e5840085b243d9208a1307c5339613060d92ba72dc5942d9223490b55513963f7a2d72bc72da2948d4a1fa30bd1823fc121e0b3f05df87dfc11de0b7f0b9f87dbc2e9e2fb10bbd87dec11f60afb066585b2c139617cb063582fac14360adb053d87c1c108e09eb046d82e1c17964165395c832bae2cb0d1d06d8545961bf239c90472505961bea0d552d32579961bea0c89073a82324161a0b6504f888cc416295a658fe490994be4a73a50f7488022c4cb0b65058a509963f920c2923d2951942efa6ba517545519610020df50b7995e94161a0c4b07058e0242de21ef111b7836043d162c67057185f641bf157a58fe4839a4701147a596b99ae941bba16fcb5d2c7f2411fa26a8b9d2c7f24be4a1fbd1c86827a440115da5853d835ec19960dcb046587aacf34945a586458a722f34b1fc906d882ec4fff20b6913f7546962fce52250579506963ef20a04bf52c2edc2f6e1f4706638375c186e089d04ce51a963efe08ef0b9f95294163d4aa58f649f2942d9152a58b7e82c342d160cbcbe52c200460120a8906c085bc4698154a5a3929929613aa20e6a252c7f2414d20d690f725a2961bea17190f8c82264be4a46c4a052c26bc1222082eaf92c5e8c1b4608ff048787dbc2e9e4eb8a392cadbc18017b258ff285f9415e217590f6482014c64b096b06e58346afa4b0ab12298574963e8e17473492534962d922ea906f4832a2ca4b0b9d0b5e87c22f24b0ddd04c49cbe2d24b2b1f060052496844a259137e29e0942ffa16a705db9c09415e6086705338374c3da616c705e382cdc4efd4a2586e382902e44b1f471239548963e8e0a7712c85089614ee097706bb87d1c2d8e0bc70b5382b1c14ce7024bc12c7d1c2f4e093735e29c0961802082905e485f241412080915645bf162ffa174706e387d1c178e0bb70b9b97be415e56bc585d382f1c83f173c58bbd823ec199609cb053d85dac67e96dc585fe82b0c66b175c585fe8260c2f061784a2e2c200417fa1f99062c834045cc1) (ReplayFast.packedGroup 6 0x507516548baa418d2176906bf831541caa08652bc285f7c2dbe0d7317339e5548e4a4e94bbeec37d417fa16f304f98322c151617630571837f41b3e0a7b05bd8332c2f961f5b055d836ec2ef6098706ed87c743e0625a93fce82f0c1b860d7f072f95e5419ba0ab1056882624820a1f75072a82c32f5bb4d250fe456b763df26addb3ba87b74167e1f6f05bf985b42efe0df504779de742f2a0d55052a82154195e173f0bef8343c3e9e17bf0b6f83664deb97f5d8bfe8320c82616f5d867f821743efe4b5cabaec5ff415261ea706d38f4ecf2ba6400a5aec5ff41526090905e99aae4e95a09b520ae9a4942f921ea706d38f4ecf2bb0cc704e3822cc186e0ab739e882d0c1cc5415d8ba382b1c3e8e16c705db980b478cd565d848482f4ce95a7a5d8668826d42d7a2e2d1ed89a49440420e66a12ec20a4176e17b70fa38331c2f4e0967043483344df39785d85138249c3e8e16c7053b87edc6275605dbe929cb342e497f9d85fe8f7242de56f9d85848f6c29f3b0cc707135de7610021fc913a4987b49ada0ca93d4e90274ad3a541d0f7e87fa418fa654104e587b2c123608fb040287fe4ee82087905dc87ee41b020ad90b6f832bc1a1e1f4f0b9f85f7c2daa7eccab4ed305414fa4d1d0f7e5ea761bea0bfd0b79883ec853a5d8104f99cfb2853b080105fe87ff4a3920ccb0465828ec105a411d06fa85df4a83a4c150bba9a87418260b92a04ec20043f920bfd268e87bf414fa0de90ff493054d5da50ed32a0820143ff208c904e582b043d9617ab047d97c429a3b0df505fe85df4a83a4c1514b685dd41726179335769f42418860804a08ec7bf4539260f506718272cc4f2091b040287fe41182087906c05a87617fa0e07068397484199609cb06098251c12360a4b041187fe2a83b0df50b79827cc1916168b25ea8ce442f25701d86008b8041051601d8bd393fb43e8e17510513835c29fdb0c010bd38219c3e8e16c7051382b1c12e21f3105205cfb62eea0a7d249087c0c994221710bbd5b7b6100a4ded8ffc85b6415b22330b2f6c20a4144e0e270fa38331c2f4e0b1719b0821a2c3db16f33a968c224100a0ccb066c8381ca3920b930bc98d90415c642ecb576c286c12360ccb04e5983d4b67142edadc88212cf0815ced860082a4c16fa08710b9882ac41482171d056683882d1db1f5f066c82364466150ed86fa831ac14d60e6b04b58332c2d9609cb06e58232c2ef617eb05ad87b6c1a0e6541068d82c341726080510f38cdac43814d6d86b5823ac199617cb070387e1c17267ff50bc9525b615620e70b8b6c7e9411a20b44b0b6c7f241bea0c29063494b342f2a0d55052a82154a4d9466d8bfe87bcc126e0a77054185f4c1a15526d841487bccc0da0e3d049e85c3c3d9e1eef063f85abc3dbe0bd30484836641b3a083732d6830dac0db7fad05c79c0b2ff5b1f4f23d695eb4935a67ad066f55eb61a5e67ad85e996eb28f5b0d3f24d6822bab75b08290f799a6b4186a0e35050785cbc19be090906cc87f94132e0d9732d6c7d1c198e17470f53905d2d35b0caf24d6c20a42ffa1ef329568294c1ca6095305478220c19060a3f231687d1c2f4e17970434833d410920994a956dbf342f7e0d0f0bef87dfc99596cad851d820b2995b16df3a56c5ff415266a2d0484832cc1166712d239687d1c2d4e0997045b82edcc05a0dc906c682a5415e6662d040a51cb6105217fd0bd3824dc10d20a830424837243d4e6401066382d0c186e73d0ba96c286c12360ccb04e585dec130e0d0719b8524b617c64dccb896c5ff41526098d148b85e9cdb721f4704cb822dc182a662d8ba18398a8c5b0a93045b82edcac616a2db6da8f4ecb85a1f4705db87dcc189a4fccae16c3004105217470bd385e5c96aa0869067a82124172a7a3128165c0b6ba6a0c2ea816c7e841481602d8b538265c1b920a950ff25bf3617a616dea7e6c20a411e61f732d4a82a341b1a259104348b1b412ee08490b6383724132a16970484839929b9b1ef312c88e8f41a1565cd868b82c5c3e8e0cc70bd38389c8a2971cd84a887da2a39b0c0105209d7941a217ecd84bf8367c1afe7d31072f85efc163a0ab106cc914c4b5c25d2505135cb365e420a26a966c7f241bea16f313a49d4c4ad1a0b4937a687bf42ed208bd0f9e95c34982a0b9304258304c161a78410b6d9eac4a7916f4d8bbe85ef410020c010414837d417fa16f3260a82ad48d920cc328e48332c11960c2b0f95835ac1b360a5b0fad8261c61120c5d05de829741cba458d05c985e4c102617c3070982d8c19c6170b0ffc8386c123616cb04e582bac18b61edb32a0831d43eea0a150f8a83194895209e50fb485d6415b2169106c0824841b4209d133c69ce3410820da905d487f3c119e6a790fc759e36180208290bc082a442fee7c3105fb5ce361802758d062082dbc3dde1fef0677962e4175d758da51885dfc2f7e53f4a2c6c241c1a0e0b070b658272c1b960aeb048d8276c100a1ff906fa85bcc9e1a0e0aab46c37d42de6720d04e587b2c10d60c1b048d87aec2f7608fb040287fe4d61a179307038241c160e0ccb0b658372c1ad61f5b04c382bac13b6570d0f7e9dc3413e64f0d855a9b122ee1b55150b7955c363f92177d0bb4822f43e7a7614b586c200417fa0c430f818208ca39217c305dc821e43f720ccb05c9836041476098718448241c11821ec1056085b2c15d60b3b0bfd9d8342efa5de0bb06c37d42de61efd0fb482ad41c161ee3043e91852e41b0cab0b758336c3db60d0705c382e4c2f2608132fba82d8cffea0ccb06ee87a3c115e0c2f0b9785abc15ee53f4bffac2ff42de60a1b28e48201418864bf504f98212c3f164ca13e8452fd62de66949070554fd610020bfd0b798232c18560d9b052d85dec4b5248f50f7e836f43f160e0b34a4821741bba0c5d052e8397415160ce30b8599504198617c30709831d43eea1ff9050a87c541c360c650b65912a418b61f6904f285a441182175906c0824841b4209d13618523d63f920df528f285bcac1eb))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x987058385e4c94f20b92ba89dfe7417255513853d835ec19960dcb0bbd8261c160e25a8b889c30841571511386b091b14d5ba0cff2f09c7a8cf1c96e1386fa82c64121a3cf106b585dac11d60ccb04e585f2c14360e07047d87e1cd3c61ea305c985e4c4b52337104099fe74dfc60d61277185c7c3e3e081f060f82c7415a26b7d34925bf8e12fe08293cf187c7c103e0c1f058e82b443f4a601d2dde8389c124e0cc70b638259c134e4375043483754f1aa0e1905e45e78e19fe58b906cf5a78ec3c60a9f064f91b14957161e397d885e4c9dc60d610fbf99b8a9dc70bfd04029bb24731166e3867f92ae28dc74b9117d85eb8e3d9608fb2a715ab8e196a5ec4a571c37d4196a0ae314068a21a85c72ff118c892652b9c70b0718d88bf7299c708cb0bbd9538e5f624ba2b271c37d41aaa437d387c8af2452622fb0b871c2ff42de60a7b06bd8332c1b96177b04c391be4160e0e0b04e18344c99ca1f02b5b1c37d42ffa16f306b09e3943dba674306898e7c41c160e830bd18261c3f0e0b1f066585f2c13aa47250635829ec11d6174706e3827f43e8e0bc73d6e85f9c2e6e0e55062a82a0c2dbe17df0fec90692c4c76ba306cf85dfc3efe1f4f0bdf833fc11de173f068787be410ca09d523ca97e8c1ac24725107387b74fa795fa38fe48f00c595244e506bf832a43e7a360cbdd1d130cd7455ba3a5be8b99ad7470b1f25d1caf24d5b973a38b798232c3d960ccb04e58381c170e52c2a6d1c5bcca3461ea31ef88381c1996098707058344c1bba4e34a8d1c3774f14652a31f0685bcc13fa0a7b28a28332c1b2609871f025ea8e89460cbd04fe821ec2d960e7aa951c7f2417fa176905b494514e38a0c4506c98f7c42f0639f0a251db4c4539178a38fe4837d42de608e30b718e7c4ce860d61291182fd42fea0d75053a82dd475520e0b2dc88aab419960b870fc38f7c410b60a7b0f838272c2f9609a306d185e6c11d60a650654825a45952175305728343c2efe6e23067f85cfcec456e23856a827541c3d76238fbf87d3c163e097f06bf85f7c2dbe17bf04779f1f2a4470bfd31e19108c13fa73c5053d8b5243e060ccb2f0a9208a8847682305c985ef4555968238bde9208e10020bfd0b798382cb7220d870bc387b0c138616cb06e5822ac133608bb06a3824ec104a4c0329e1c3484146163c38fe482ff42de60c293f618332c14f60e0704fe8f7c42fd20a7d070596e441b0e09c30b658266c10497ec385fe85bcc2ef6098704a38a7243e060e0b04fe9b7145a916ac3868587c4cce7172c386658bc42a5870e0b06fa832941a260b92ae61d1e545fe16cc386fa82a94e58974c390c883012a9870dfd293c827f28987177f0bfe8318c14c61f7f0fa785efc19fe08ef0b9f8343c1afe097f05418219496f9674386fa9100c2f2a0e0d0bfa835542eaa0e55062a9b10c1bfa09fd3aa187a8cb88575438fbf82c7c11de0d0f0b9f821942f7e1f4f067f85dfc2dbe17df28a28b2a489ca17bd06c9835fc50f2507505e9825fc18d2627ca521c231c158e0cc70b6387c5c1c2e6b3cae21dc81417256c4385fe829ec12f60d7b06658272c1b961e9b051d87cec2ef6094706fd82c1c17260d930f518260c16c6478304818218a8f07080105fe9620c17320859062c87bdc1b1e0d6f0bb785bbc13de17ef04d7829bc10de0bc50bd7823d412f20da5394191c942e8e0ac70fa385b1c2fce0c570433825dc140a2ff112c883934136a0be53caa5ca0e3de6773d345e85f9c102e2ff10fa385b1c2f2e0a77072b8964494aa4cbcac41c2ff43e060cc30f619300c2f7e0cff0fbf823bc2e7e1f4f0bbf8343c163e16df0bef835fc10ca5e030b999b40ca6aa097f193c85ef4db896d038f7991c94f1ca17470563831cc12e61f470b639e55416ee097704da8342c3d7a098aaf01c5ff4c40647250ba382b1c1b8e1f470b6382f1c176e09770b9b89644d9f16203a9aa9dcf412fe4b3d06c58c9e298070bbd0fb69b7147f2a1fcca201daef4177e1f6f34fe8b2a414f6097b06658272c11960d6b073592a929ffb080105fe82e4c1b2609831bb985b8c19c6269904e1822848df25c7ca1fec2dd416197dfd840087f2414f6097b06658272c11960d6b07358d0241b0169fd86fa85efc19fe1f7f047787dbc2e7e1f4f0bbf8343c1afe7a7d21be82c7c10ca7925397c82a24aafa6ec50bef837f413fa0ccb046a85ef418d628793d6e8baa412fe0b6b283a82c7496fa16cb06c9822ac194a0aa504988397c1b3e357d23ca82b448e4a2ff135becc084b7794b7d8b9b93a54178e0dc7239250df6d4fa517d39e2575f61c5a30fd05688274440d9557d853d825ec199609cb0465835ac1cd67ca50f64545f61bea16a5353e89d242ef608fb06658272c18d6176b3d6e519f6163a7394bd3ec37d43d4a72bcb53ec37d43df216a517d89ab72c4fb7c7d3caa91c92f8fb086529aa571f63f921ee90618531f6100209410ba0822b2c8fb08290f5a87f641c9a0a050b7a83094e2da0868b03ec31941629407da29882b44fa4a0cb106429c0744d620bb538b68378c15715bbd85d2925b2d77b0e07068382c1c199609cb06e5835ac1cd60d7b3d6e827f2eb7b0cbd0b7e556f61a0a74d50582516f62e8e56950563566f61ad6176b06658272c18d61ecb15e487b22fd7b0993070398af41a0d4ebd8f788d5baed7b0ab11bc955af6144e3c03235ec7d1c126e2e66ad5ec25041aa16abd853285b92957b1f351f065caf6edca6254a95ec8afc100162bd86658272c11965cbd95e49d752d97b1eb5134b532f63de653e50f698342c15ea0e4d06f287a52d17b0c010bfe85e9c10ce1f470b6385f9c158e0b37290a82c12ee7b17fd0582834146c920e390fbc89842d67b0885049252cf62fce53e50fa3919b2c67b72250bd350cf646921edabe9ec2dfca28a0b930bc98204c16c634cd0b9f87d3c2f7e0cff0fbf8343c2efe0b1f047782754e47a097f0fb18338cfcf24d4506098332c14f60dfd22728a1e2e47b1fc906fa9df749a8a0ccb0635829ec1bfa) (ReplayFast.packedGroup 6 0xd8b143c90aac1c0e0907066585b2c85160aeb0fb450aae2f260b93067187d8c102639f10b928397ac95708010600820a416fa0869380e87e9c18ce0921073083184198e09c73d2585b5c1c6e1f570ba082504185a6d8b067187d8c9c960ccb050d8381c717e0b930fdc8204cb7220c1d06c5835f2f257082905428d9042dc6558b36e58381c120e16e9058f9652c199616cb043496b7414760b3b0bd3820b43e8e4c7d0b5399e2cfad1422b84bf9aae4f0560d9f3ab987e94b6660b1f2ca5924e2f0570c01041485ff4150a752d18549072cdb960b1f2ca596b74f69616a70f5387d1c198e17470bd38355c3f8e08692c25829043f12614b049183732db970c01043289cfc5cce0c6305318e984126e3261123387d1c17020ae70b5c5072ebd967ecb8432919f2bd970c01041485ff43de60a93058f96b74b2967b4b0b5387a9c134e0da70fa38331c2d8e09c70ba385e9c14ee1fc70bbb8249c156e08691b0689644b096088d0f4682904d4321f8930a5825f412460d0b073185b4cf7c97b4b8400837d4179217c90704824242dbe0b350fac99e2c1282454b0bef9292c6b621792a2a5c31241092701caca5c37d414aa085537e6932b42fbd614b849082cc451627a4b0f5c8e2fa9c970d6b051d85dec130e094727bc5e92e10020d8110b087b8294970df505fe9ba2c15c608e30fdc96e443e065f8b04ba905e411f5644b86cf87e9415a26168ac25c20041c820e090fa882b341b020e210bac8c0fabf170bfd0b7987c0cb7226fd50bbd59e2e100230a9226a9ba2ab71716e906589562ca162175106cf58e2e1b326ab8a1c5dba2c3f72418aaec5c7c4c16956d8b8bc993ee45c0a0e06aac5c7f2471e236410b71832a41c0e1f3d06288332cd95a6278a0c5dd4b43eb2303f3b455ba2eea5a1f5905fc5da2e10020df51b2085b8c3eb20b3510988241c128225b0a945c2774d489628b86ee9b42a85171fc90414835ac16361e9b04c3832a42e0a16e90434823446f260bb53b5e827445479608b8414835c48e2a35e4af85c7cd41c156f0b8f798342c2da6492cab85c232c3d960bcb06658272c2f960e0705c382bec2f26509305c95f42e15b6254904ed5b42eaa165b133fc29530aaa17580b16a4837f46152780b0fbf8b2a48be61ef90fa7821941a1e17bf047785dfc2e7e0cff04bf835fc13aa4b7d17339082c1ac247253e9e8a05a84170df522de9b554b42a2ad70bef8397c18aa70f926d15e02e65927778ac05c367c11de1f4f0bdf8343c3f4a73730fb795bcc195e57f32a898b2a2afe745f328a282e4c2f26176329f9829ec19964d44a9f9c37f4f54659e505c387e1c139617cb0f65823ac89866262a2f9c2c7c1bea4ce306aa9eb8c199609cb056d829ec1c0e0b8706fe82e4cc9c64e38ab79dcbccd5e60ccb04659ae8c195d6af3853d8381cc5e572f38f7c85cfc85e562f3be79837f285e774f331b95f3ce2de6179305c98322c86e574f3853d9544c199608cb0fbf85dfc195e6f7304ea825fcc1e70cff2079d5af4b986322106bf5bdce1ac27d3d04ea91c9419fe7ba3140b5edce96fa45bd36aa8b99c8629737385a487dbceae56373a004837f286e77f390b79827cc3f167ff104fe5d5ce3fba4472aab9c20041a420e30a2b9c3934f2e708290f7985c34176a17b504348342c12fa0b4abf39c30042e8e17170520835e43e495673868b82c5c3e8e0cc7049b87f9c55414a738600820a411e20cf1046787e3c159e0c4f06cc87e94fa4a57e104e4511ce3e9e0d0f3439561cee0e61fc8b439c5cfc2efe77b2b839da74cb0660c2905b4822f49ba66bd32619826c2ef6717bf0477936ccd7667bb386b096b748d896bb3867f837543efe0d9f04bf836643f4a0ad130b49f5a29b67793332d9837548b6565b384889444a8b670df530d987be414aa0cff06cf946ceb172097eb0d9c5ff43de60cff3259821949e66096306b185e7c13fe0bff06cc82b44163a322107138249c198e16c7066b8269c3f5a086d0f4e85f22c9670c0104148207c2e3e1f1f058e836643f4a2d01300e8ed041c4e7733049353cce10ca5b32bb99c331c2d8e096704d390dd48ea95b338600820a441ce409306cc92ae46cfe0bc90be48b99c1c120b37052085b1c3f123e66bc99c7f241bea0bfd0b799544cb9c60dfd04fe85e4c17260c8b22518b40c3f1609690bb496794fe720ccb05c38310c3f06085b04e587b9413ca179b3d49530ce6d920bcb39d185f2caca60afb1efe560ce3f9216f33d51827cc19161793048382c1c2e0e2aad0b658372c2f960b2b06bd826acc9aa6d92b5e9c2aac3d5609ab06658372c2f96098706bd85c1c96694dd38f95822ac199616cb053d8381c1b0e4b34b4e9c2ff42de60dfd1efa829ec1cf6097b06bd82decaa26179305c98332c2d9609cb06e585f2c11961f2b06b587fac1b360a5b0fad85dec3ff60987059582eac15d617eb062d82d6c1236095b0f4387aac1bb67f9d2d499ed4cc28a6ff1070587e0c171617b2bda9c20043f920df505fe85bccf0a66ff1070587ff418861f830fc582e2c109667452d29830a4aca60d690f4882c341b0266930faa9da4c18ca0c95065085c841b6156538400826c417620d2106985694e3f920df506549b64ca18a0dd1053c9d14c161a0895355e85ad2e8a70df5040693a4cf5261ee4bc29c20043f920df505fe85bcc13e617630b8582a2c2e2617c306e197d149b260ca936c98374417d21ee906c082c349d261f95053287b9416825744b6c9d924c10014d93840087f241bea0c290fb487a441b020bd93b499fa4c161a09e51c5487dd2fd270df50bfa99a4c9d270c6519fd5da4e10020b2120f259a4e1bea44a53d49c7e5414c95a93840087f2485260d8105f8829a4695142938400828043e82789304d85324e3f921fe904f482b72c92709b12d5e836c2f127080106c0838c41a821f4105d85424e17fa4a790b795024e2d4e46bd276a57c4e5cce2ad6b789dd44c2f254f138f7982d14198a0e4d064282f8c40f95b1385fe85bcc14f60d7b06658372c2ef6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17cb063585dac17962bc9255254d1e1bba403b0716980ec121e08ff059f82dfc3ede0b1f22fd83584a28e1ed5056a94a1c2dbd51478600820a42ffa2817214387d1c144e172704cb820dc176e7d870579823cc151a0d8d0626829344b220e7704bb835dc198e16c705e387d9c2d2e17d7059b8299c113a75fb0520824843e6217a1073883344d2f208690f8485ba41a327b253efe836f412ca16fd045982cf486760a82bec3c5ff43de60bd30b698274c2dbe528725438342c1cee0977066385b1c3f2e1697059b83994150608b3067982a34132a1e95044487ae42d9263250ffc52a1e2e961733067954a1e17fa61db0bef50a1e10520df50bfe87bcc2f4e1767054b85e5c15ae0dd7051b824dc3e6e0a770fbb8bfc4113a543b12c89b81c17a616d304e985b7c1a160a83069987c4c682e0bc705b39a41c1696170d04fa87bd415ea0869072f85f7c18d2463b255e9336ad20f082906de825f410d20c69066896b6cbc0f5bbd072f5b81e180217fd057985edc198e1f2706cb830dc2eee75fb052087cc410c217a10fd094fec199a0a8333fd9e01c1a661f130b515e01e10521ef305be8342c1afa0abd0554824641b3a1f0906da9ec9412ca08b305ca59fee103a1fed0f8985ab43d5a4dcd0f46839c2a7f7082904ce95f942d7a086904be827d41a3175fb860082f04159a0b9ca2fdc20a43de6697b06de943ecd476084d062687a34174a1fa5072f8367cb5b6493b063482edc2f6e1fb70fa38331c2d8e17a706eb829dc186e17770493821a4113a0cb104be831c41a160abd0b698262c2f5a099ca87dc20a43de60b8d0bc685a343daa0ad5191085f7c144e0e270fa38331c2f4e0dd7053b87c9c12ce0c37044e9336c10d2097d068582af42da6099d06ce82b343e11697b8bfe926ec171a178d0fc687c342d1a1ed5274a8c884144e0e27049387d1c198e16c70bd38355c15ae0dd7053b87c9c186e17770fdb82274ff76787b3cdd8228c16e5787b860085ff415060bcd04e98333486760b8132925feee105217fd0f7994eec150609d33df290cec16e60d0b0b5e8392cf22a0868a9ddc5ff43de679bb05b982c8c1a6617ed068593734157a16ad04ce5e6ee3de616d305399ab0a937717fd0f798a05cd476084d062682234174a1fa5072f8367c92760bb70bdb87edc3e8e0cc70b6385e9c15ae0dd7049b829dc3eee0c37049382274fa76433b054195cec8176099d0b698342c1a665d8aa05dc3004159a0a410f98831c43d5a1fecab9dc30042ffa08a304e685c8c1482673905a582b342da657e4a19dc333458e57d3b8600820a42d7a08690658831c4b7ca1f5104d6829041cc21feca49dc37d42ffa1ef30579833cc17a616d304e985b7c166a463b34fc85f7a8c770df504dc829d46ba16a3b8bfe93a54a8762d012962829342f4e0a670fa382f1c176e22feaa1dc5ff4144e0927059387d1c2d8e0bc7053b87edc65fd603b84ea9fb2a8077090f04bf8247411fe79db05bf8200417fa45db0fcc8216412de637528a282fe46c8209af318a836bc10ca64a52171980747806621aa2edc2cfcc51579db86b095294ceea089f04d78247cc51561db84c485b2418d6096b06658372c1196177b068d8d5ac41d636dcad6dc7f241bea535b05ba835d41952176b28ea8272c3d962bc8a66dc7f241bea0c69066885af4a6b60ae9073a82bc4b37a0ca8a86dc5ff4189a0b8d067982bcc3e663b7ca7adc32cc3d29775b8fe494d6c13d20ca90bb5966f4139617490f659d752a6b76b1b315e9256a86b70a27049387d1c2d8e0a770fdb9d3e2aab70a4d17f885e9c63e61f4704e9891ca92b7509b38adc31ec12f675bcb0adc2004acb60df4bf2dc20041bea685b312d8332cacb71fdb055d836ec3e3a431b0f6693c6c1542177528cd5896e3f920df50fdd829ecd63616fd0bba835d417d20cbd334d85c4cbd35685b8400837d417fa16f3068187ff489360ccb0695836ac18d60beb064d8216c3f760a7b358d85b24159216fd05fa835d41cea0d41065e87c2c19160e510bf897a6cf9360dc305e185b2c17764c92a8cdc7bac15760dbb0643894babd3716f3053d8381c2dfa0c8b04c959a6e100e0c07050385b2c13960dcb0b5d85eec150e0deb12975f26e1596171b05cd8af243e0a0a65042294af289370bfd055d836ec3e3a431b0fe182372a1370df50b7987b6c12f60b0d0b4585bf29e370801358d8332c3dd61fdb0f6682a8443e96b1b86fa85bcc15b61fbb053d94a9286371fbd3a8d5f46e105216911578829429a370c9325a25d46e15121f5caa8dc2b6c1bb60ccb0be582decdd89691b84ba8382a92371f5904725c46eae2a0c00a88dc7f249c36476b220d8ffc2bc370b1d16e85b86e5dce0df4a70dc20a43d52476b0b975986e180208290554832c41cfa5be5328a831c2a43753c304005886e3f4a608aa10dc7f24150a2d491c78832a4fa1608ef06ea9106e1bea17bf067f87dfc181217c90b5387a9c134e1f47066385b1c2e8e17a706eb829dc3f8e0967061b8249c13ae65eb04bf93bac19a216bd1ed885b7c14aa0b1f36e59aae2cbd716f30f798d9041c0e0ccb04c3821743f7a089d0f7e82cf42e7a321706ce53bae3f920df504bf833442d7a0ae9069a87a34161a0d711b06835d417d20d7f072f993acb9da17593c75553ae11de476ab275c5e4c11c66f6abc75c381c120e0ccb0b6582c6c14760a9b0f8287f34d9862c8eb7b5c5e4c17260ae304898284cb721476b86879edae3e9e5b6b8bbf821742f7e173f067f87dfc1b320dd5355c908ac1c5a2fa706bf9e4ac1b3e1fa52d9982c7cb5ba594b04008300410527fab0b538269c3e8e16c70ba385e9c2ece09273045821a4b7160cb10520821c412421f890b489e92c2e824e4b36c58332c19c61f63050d8381cc2960b931cd88e7c42dea0e5ebfd5c300410521ef305e485f2415e20e0922a585f7cc95616e90fc48306414320e1905209a864118e0ac70fa38331c2d8e0a27068b8315c2d6e1f1704338385c12ee087112c885a441c9a0d350bda839141a16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7506cf90fde1bea0b3529b39b86adbef170d0600832bc1b3e77a7072f8fbd480ae6c15053087f74179151f7841487bcc15a20caf217b85c342f6a0bb50685821a41962097d230094bdcc1620c93266854bde3e260d333cb950bde1bea16f30f79839349e260c750bac9dddc190a0e5f0fa2826e417c60bf915388342c14360b0d06c58332c3e6a2bf4bbbbc300410521ef30b7a87bd410d20d0b04de82f8c13160ae905699c44afaef0b8d0fc687c342d1a1ed5056a8375492ee0caebcbbc250412a15977968096e9cb7794977b145828741c3a091d0fbf92b5cd76e0d7eb73bc7f24150a5a770614832241bba1fbd3f2d569de3f920df5065487bc42e6a50773eeb82b642db223310ffc8d74414360e1b04ba8332c2d963aa9059582bace399507786fa85bcc57920ae1046587b2c199609cb0695833ac15b60b8704a89b2dad76f1fc906fa85bcc19fe097f0b6f85f7c2f7e5a573f6b82a1415a248b706b08af2415c22d01046582b2c3d960a27066585b2c13961f470695833ac15b608ab04f582e1c142e0951064282b14aae654b7065487bc42e6a6cb78fb482c34117a691aaa5bc37d42de60e75208b82c3414fa5f0aa45bc7f241bea4c370634832a41cea0c89239b839c413a23ef5334b9e79a8e6f0df505138389c3e8e0cc7050b824dc14ee0b17064282b149c6e0805050d8246c1a36669706658272c1b961f2b052d87b6c12d60e310586823242f726264a71bc37d42ffa1ef30bac82b642db20cc511988378c17c635d105418342c3e6a0cc306c596e42986f1fc90414837d42ffa1ef33e739c75c144e1f470bd38285c126e0a770434832142dd20ca90f7885cd4fbae175906628378c17c60a8306858224c12fa0d33339c5f75e1bea0805070d8246c1a3616cb04e58372c18b61edb04b593f9411c971d78414839c4fa4a0cb119505fb5e110a0d9f050b87d64ef4e73970fa387bc4144e775706b08b40295af5b97067f825fc1afe16df0bef85efcb6ae0d9f0fac9de9ce72e0e5f0f789dd5c1ac22bc916808232c144e0ccb0fa38286cd1ce1eb9278a5dd5e1002080539d38286cff2e0d1aadabc30042ffa0a8505689cb9cf9ce1f450fa182f8cb2ae17c128e682ae43e6216e727ce914c2b2af08290f798b404c03a0a27043487d1c2dd20cb10b8b829dcb8ae0d0b072f9195e19261724bd2bc346c10095a5786b585dac199609cb050d87b2c6ad62bc926f65715e3f920df504dc918ec2e6a1f35065491be42ed60ccb04e58286c3d962bc90ffc5015e8f2e6c14bfcbc332c1b961f910465825ac1b021689046451e5e2e4a08930b7c56e5e10520aa93c8b9b25ae72f080106fa82cd43eb277a738cb9579ce74e0a1b070d99a5c199616cb0f9582cac72c20e30b8cbcaf2415c208cb0f658332c13960d2b064d87c6c1ca23fb0b34bc7f2414360d1b06658372c1ad61eeb04b5832a4822e0c890fbe85b22d92f0df5067f825fc1afe16df0bef85efc19a2771704dc918ecef4e1f3506cf91be49bce0ccb06b0984c2ee2f17fd0f798397c7dea5bbd05138389c3e8e0cc70b8b824dc14ee17770b928224c19260a83068582b4c137a5d74bc8bc3004a22e097f200b8367ae22f0e75370d5445e11a26e16b08bc37a4eeb5411786fa839d419120818b70bc5ff412fe0d7f0bdf85af4d82e0d7107138331c12ce16e7058b82ba44d620d090fa182ae2d82f0c010bfe85f04a39a1f312298997341c4e26b1066387d0c2dce0ab8b00bccb541195401786bf85b7c2fbe0cd13bd38397c7dea5bbd05138389c3e8e0cc70f7385c5c2dce67a70b92822e411260b810b7c5379e11a22b1106b85579e3ff208050fac9a3b2f3cf09b90ffc5679e10020df50b7987fe4100a16c906358332c11961eeb04c38382c2eea0b0d040c8879c76fd5ae7858e8f742d5cf091d37538ebd2e5cf7ce72bd354b9e161a0cb52a7350b9e137270e6be73c20a41a2e65cd0fa3832c46d2d54e7866c8361473e20992bc73d3d6c12921694b473c20a42f4e2d90b873c35ac16d6176b066585b2c13960a1b072d85e6c18ca7b66b3b3c366c14b6607cbdb3c20043ff238bf058a82c84f4955367856d85b6c3db60ccb0b658272c11960b1b06cd82a6c18b6091b30b35659e10521ef30bd3829dca1720868b0b3c20043eb20bf9181f820141b020d4104a09246c170a0a6504dc87c12d4cf080106fa85bcc3eb20b35058682b6c2db61edb066585b2c139608cb054d8316c110e091b04028c0fc1b020d4104a082794188a170b047185d4aef4f71a706fa55e9e15a20b44b3d3c2ac4d82947a785e985b4c10e95ba786b085a44e74d4ba78b78832a2e74f0df50fac82cd4100a0a1b1c388386adb4f1717125082c94d82a0c690409831d4a6b67ebd05718f832e34f0a7504dc8b9c2c34f0bbf06fa93a9c113276a6b753d424c2f254ea7b3539da9e2f7e638b065759a9e1bba17bf0fb79689c11fe0b7f31539eb1c818d62a786fa87be410ca09d52a5290b8ce18e0b3f04bf9831ca28a0a7b073d8332c2d960d6b0fed828ec15760dbb0bbd8261c16560b3b0623820b43e3a7327065282a94884d732786fa82ff42de65927216285b8c1b2665e53efc8ddcc1c160d830b9e98b12b24f0d9f22139c38c5006173d0671832b47df67d1aaf13c37d41caa0c550b6f85f7c17a636493e0a94692b44f08ff291382cfc16fe628aa913c37d4114a0ca5055285a94163e09d52a529c31c85c644278600820a41cbe0d9f1f7a8de9c500676bd137a85f9c10d20b810fa385bd49a367e72b3e3c5efcf38d47c7840085dec15f60ccb0be5831ac14360bcb180487b24c7220804b6e3c37d45f620d5521be82bec62622bc8bce3c37d4d58e638b28e382264195d51c784879871e195e0b490ba783774f58e0bbf06fa9031ca68e46c78b5282c7af58f0df506aa82c7ad58f0c01041482194c94a09d52a5290b8ce18e097106b8832c43e620a4105a88208410d23ab11d5085e9ae18f0a2714f0950eac18f44e51e7a5031e11fe1f6f058f8bec42ef608fb057d8332c1396) (ReplayFast.packedGroup 6 0x553f06cf9730cad7a47952e9f9dc7cc18e575f053d839ec1afe0ccb0b65835ac3fb60a3b055d836ec2ef60987059582cec188e082d0f8e9cc9aba7f097f20798cd0c13a232ccaa9fc2ff42de6771f38e29546cb87e60c70b7195d7c14f60e7b06c999794199616cb1bb9835ac3fb60abb06dd85dec130e0c4706c187c74858a6c9f3efc8382ab87f0df504bf900fc1afe2ca9264f829ec196a0ae306658364c510e0b1b058997c7a807f0df522de9a07cdaaa4e95072f96854ab7a17df397285b7c14ea36e6a5efc37d41c3a091d06bf825fc2e9e086522de9a07cdaaa4e9520799997c1cbe0d052d0a956f41b3e1eb90bef9cb942dbe0a75370d82b6c3db60ccb04e5835ac14b60e6b04c48d5bcde3e1ef107198d3043f7a615aae6fd937c1c3a091d06bf9fb2c12fd64df8ba782194c5161ea3107390b8ce18e5e2735af8367c8f2a0ddd3daf838b4dcbe575f85fe880fc1306719ebdafc25fcbafa60f2b5afc37d42de6415f04bf8c8841afe771f06ee8b2a4993e551b053d839ec13e60cb505868332c2d96571f06238eaa495c5415f871685b8c407e6e5fb0d3835fa9cbf08651a6696ccc195d665f84bf96e8c1afd7a5f84bf82c741afd6a5f86fa82c343d8a1784a92fc37d418d60e6b2a2f8332c139608b514e49c56aa8bf0df50b79831ac1cd60ccb04e58261c3db643fd07055817e1bea16f304c485b2418d60ccb06cd8296c130e0c650705825d414661714a5cfc5ff4150616b920d258e7e10021fc9047d82bec139617cb0bb582f2cd33d659f840087f2411960d6b34cfd2e9c1b01499f84939c46ae33f0bfd107d8be9c177a0a7b06bd8ddcc2d260ccb06e585b0c3d8623e30f9587cec15760dbb0bbd8261c160e1f1d27fe85b72d93f173d3e775327e59520bbd2c4f5527e195e5b6b063490bbaf13f711706fa5627e17fa0a7b14f38332c2d260983051d87f344a715f1f8f829d712de3f0df50fca82252ee3f0ddd28a255c7e3f920df50ff485dd417d244e504f4829ec1996449b28cd50c7e19262f44be8fdb47c11624208b68fc3004105217310458821a4d23e083913889707ad23f567338b683894144a0c05040b92d142d8e174b072b91022ec3f0ab1041495af4ed7a0871043485d442dea5c1f0bf392d143e8e0c933f395707e180237a717338318c14c617373a6182f1c1af24a24b40fd2df4daaa45bd2f895407e1bea08991e7887a3c2ed608eb06ea8272c2f9608fb0fc39fe744b524a72b5f7c7bcc144e0e270fa38331c14ee17772ef7c342c2f6a6f0aa6f7c96449e2575ef841485d3ca9d616a90f54826a418d21e99210d94a2cfdde174f3dd95fbbe1052174f17d3953ac2d521ea904d487a6411de17bf06bf8367c3efe0cff06ea904ba85df1e99210d5f3bed5c60df4ae77d486c3ff16cef9e78835ac2ed608eb06658272c2f960e07047d87e1cd5cd70ef866c8238c17f209930b6285e12bedf1fdd05e99ccd48edd776f9a6682f4cec6a476fabae85f22f6df0bfd0709827143d8a1f03066c85e1467a20bf8beb7c2ff42de60d6b0bb5823ac199609cb0be58381cd0de08fb0fc382ee41c161f0306898238c13255e6f8fe4837d42de60a7504dc90b9cd0de0ccb0f4d8366c14b6098733b383194f6ce091b04e587b6c161a08b5065a832a41c161ee9068982092d0df0df5050d82b6c1c0e52e705fc501be1bea0a55042a85b7c2fbe4daf0bd387d1c144e16a731d7833443ea2454b1a6682f22c75f0c710f98832c4e80234cd0be4536becb5e0cd11a6699022cb5f08290f79821a4196208491a6682f24924a42250b5387a9c134e1f47066385b1cb7ca16e706cb8249c12fa0c71068587d443da628c1048483052f95f45bd274a9b55464420a27049387d1c2d8e17a704d38d334e65d48af841487bccae5e0869040483344136a3db10726826f4e6a9572f8f79832c410920cf5068c8393412fa5254b997c30041bea702525aa82f242f9216df0bef87e54b25e0b1f1733894847561592f8f7c9a33ad25f091d2d898d33471e27d0b288d504be1bea0a850fd29833c163e5fcf052a85b7cb45e6f4f04bf568be8b7a0ad1274a8c884163a0a2707138249c1a4e601d0fa38331c2d8e09c7050b82a5c3e6e0a77058b8365c134e095712c89873ce0495fcfa52782874123a601d04bf8d8348b7a0ad1274a8289c1c4e0927069387d1c198e16c704e38285c152e1f37053b82c5c1b2e09a704ab89644d19e61cf2ba785b7ac39f0c010bfe87bcc3d6a0e4d2789834e416720a41054182734a99e4e4f0404825943fca09c90f69835cc18e60a6106858352c2d4554cf8414821a4b2ce16f505f193c02d19f4b55381285f7ce91e16deb067d1e54ad7a5ae71b069bd3e123a5b131a669413aae9f08290f7c9093c2fbe4a4f050e82474c03a097f1b0682b44144e0e27069387d1c198e09c7050b82a5c14ee0b1704ab839944b224e4f0434833d410920e4d0bda997e29c9f1ef305da8393411ea0af506428342c17c626b0a527cd334d4f251b32d899413a849f0a153ac7838b4123a5b13107d98a2cb5ba7bb321c58d3341b3e0d7f06579413ef6d60c6905da8234418122e2d0be482cf42d4e1ea704d387bf43e8e0cc70b638f8342f4e0a17058b87adc124e0ce3396190a2aeb1f6c8f374782a1419fe097f06bf83874c5167bb33225832bceae61edd1f659edaadd1f1fc906fa8367c1afe43f7070e993ac1cea628b3dd98e3c4b9c60ca9065787b7418d25b6ab647c39b412fe748f858e833fc1bea430f31459695cdcee0d9f3f6b87d64166a77a739cb8fbd41cbe0c690f78965dcfbae0a2715e487d1c119624a1066587ae414360bf8a187db03c1ac26ded050d8386c12360ccb0b658272c16360987054d87b6cd41e0d9f06579a4942fc20c110ba382b1c3e8e16c7051382b9c1a2e0e17203e5a83e1bea16f30fac9de9cdc361f0504ba9b30c1c156c0f99108289c1c4e0927069387d1c198e16c704e385e9c2ece1ee7050b85c5c14ee1f7704b385b9c162e177704d38255c4b2251f704429b7dc1c9a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16df04849ddbba1430df5059a9a99dde020b754bc082b8dc3020e0704838341c199616cb04e58232c16360d9b054d8316c1236ff00e390c7ac5a6420e6d0fbf8343c19fe0d9f065798e2c1b3216b30f51904bba6431f7f7690838b41a1e0cff0657835fcc7160e1d0f51a5083da43df0106bf825fd848220fafa90c7be43e9ed5218b9f85acdca430df50fbf85dfc3ede090f05bf82cfc177e08656f0083294154afb40f890c5cfc1bba08ef4890c243c2f7e0d0f0ba7bb30302430df5044c8343419ee08af041782cbc155e0c2f70107d88611fe0b1f060087dfc2f7e1fe1050887d3c11de090f05bf85cfc1a1e0cff059f85dfc2e9e0d9f0fb7829042e8e0ac70fa385b1c144e086717f8b3085d9821edd2a52730861c3a091d1f7a835fc8a62097eca10c37d4195e097f06cf83754b1720a55042a85b7c2fbe0bd304849d2b43d325f6ed810c2c7c13aae2c0c810c2c24d7a9e02186fa82c641132090d05dfaff0610521ef3756087be57b82fec1051a824d4129e3cf106b585dac11d6ec4106658272c2f96099f0703823ec3f0e1fa517d8896a4d9de3af53789822fc3e7e0813052f82ac4c0b9bdc1841487bcc1c7a0d3d0b678f3c41ad6176b0475bb104199609cb0be582e7c1c0e08fb0fc387e945f6225a9367785e4cde260dff0f7f82d8c16be0b1d0568821b4a0e27d24ff60c5d3c79e20d6b0bb5bb104199609cb050d8381c11f62fb136778ebd42f264ee306b08343ca03e0caf0fee9b84bd583173f0bbf832bc2d660dd5067f87d3c1a1ee2c18fbfb7804163dc2c185db87edc3e8e16c70ba385e9c933decc18fa787dfc19fe177f72607d3062f920bc906009d8041051e4c1f7a082efc1bea46c77c60e0304163e8d01065783755e1821ea31a669c753e183677550608d334a93e75ef343968307f88228a92c39603061ac20b1f356ea3404699a5e12f7a0c7be56e8216b304ea82efdbc01b74186fa82294194a0aa5070682755e682fb4186cf8397c8f2a5cc32b5e9d87d62827d1f04147cd061ac22a7906cf8397c8e4a47952e6185d1c118e0ac70f638371c3e8e0cc70b638271c178e17e7068b8315c3f2e09770f4b85cdc4b222e67323e83994e77e72f90bef8222411ea6678d8a0c2a4c16fa097104388c3f42ea2171d14399707b7c83177b047d8332c13960c9b056d87c6c170e6a0edb20c368c5f62177b0fbd833ec15f60ccb0b658372c2f960c6b041d82eec13760bcb6c8087b343e3a2bc9218d98e7c3d91c241853db3104b625fc41f180a6c045f61dc41852698cf45fe1ec418bb591b8c71e1cc4198b08bec318832ff10b4c85e9c3f4e0c670fa38331c138e0a270f8b8245c14e208851258833e4d829c84185719cb14108a08d90728741061bea0bfd05868d74415b616db0f6d8276c17720ccb0b658272c1b96177b054d8246c160edb00cbc0c5bcc1c16098705c38332c13960a1b064d8381c11f670ef69c0b860317030e1305dc973bc1049d38186fa85bcc2fea0d7505ba8382cb722098706c382ee4199616cb050d822ac13360bf90ffc83a14a4368500d2c0c37d42de60b0d053a835d416ea0e0b0fe48af2414ca0ca935d287a2c46de491b046978606f6de0992d0c0c20043f920df50b79bea04161a0d7505ba832a41c161ef1045ebb4043ed2096b04a88372c15c208c13d2b7ea063f920df5754085bcb3503601715e47aa063e6a17350705832a414fa715ad940c37d41cea5a76c940c37d42de60b350fac8fc9c161a72c505c28382cf1f20c4b0b7e732063f920df5231d829d413720cb5045a9f5bcd0de0ca9066583224cecdd8818fe4837d42de60cb5045a8382c19520a7d2d6d742061bea0a7504dc82c349e2a31710f6d7fc061bea0b3530b377c061c3a091d057f7bc062ef608fb067d82bec199609cb06e585f2c14360c9b042d87c6c3f360bcb30b376c06e1de1f02cd80c5dec11f60afb06658272c2f960aab0bb582f2caf71e301b56e95c2c6d91c301a08a87c0b06030a1b068d8332c1b96096b7a807b40610021f693cbb87b231a036dc736857d4065792d90132cf87b232a03098d17f888a841689c5018f9c9b8530a030e1305dc85f1372031ecb2e5e764063ec23008cc80e040410d1e90185d287e941cbed10106cf7c4063f4a5ae6d880d22e42ff9d101bbd3979bb22031fc93c4f93af41951c1018f5a85b7b02031ef306859659c5cfdde01ad5f835855c01ee01aef787bcb5c03174f2cbf925fc143a0e1d048e835fc12fe2a79043282444ccbe1fe1050891c9496fa0ddd0ba38231c158e1ec70fa38331c2d8e09c7051385c9c1cce0ae70bf38315c11ae08370b5b82edc16ee1f170b6b836dc10ce0e1704bb87f5c5fe225910bfe82174113a67c725bf8367c110a77ff0bb9917fc1cbe3ef52dde892c42dea09250b928328c863d77ff8bfe87bcc15260bd30b698327413a60a9d068582a0c3fc616b90f89829b4140a17b1125882a8c12fa081ca2ffc37d42ee61fd3207f99bfc18d26eff0b6f9e5542fbe0c55302f5bbfe1bea0e550f789497c3d9166ff8bfe87bcc7c1a715b04e5830ec3d7617bb0f8e823742eba09890f4487b342fbe0cc30b9982a0c1a160ccd3df282af41b6a1fb50f8485e7281ff0df50f7982c2c196a0d0b0b9985f7c18aa0989053a85b24867a0b0ca5bfc20a43de60ad13e92914c4196208690b5e82ed415d20e4d315c85a7412961772acbfc37d411322a78a4bfd05fc1692327b1a668839a82ff0bfd065798a2c3d4646a50f6e82194ce860ac31bb983a0c2ffa0a11239285d1c118e0ac70f638371c3e8e0cc70b638271c178e0e67057385f9c1a2e0c5705db87e5c11ee086704bb87a5c2e6e2ff112c882a0cc77e73bf0bef92e7c11660bd30bb95cefe1bea0c553c9258efe1bea49bf072f82de4c8fa16df073283954e5f27925044485f7c11660d94a4dfc20a43de60b1335b1835fc16160d0b297b834cc1c9a177304fa85a74193a34bead5fc7ac4a57d6abf85b185b8c9b9a097ea95fc37d49cbe08992e6f87b7497be174f043298a2c3d46) (ReplayFast.packedGroup 6 0x9c705138399c15ce0d17042b8315c106e08b705db8219c1c2e09770feb87f74feba5e1312c8820a41bea174f68e8a3744161a0c754ee8b7b4418d20869065887dfc10ba089d71288367d27a20ba574808397c2fbed0a12b2e85b7b27a30e71072685a448f4e6979048485b7da14273a6cee8c37d42dd20d7512589781b1ba399d16f6885ba4e03aa5d13a009e9734ba30df50fbf85b7c166a0d9f0fd2901f333a3082906fa831a4116a086906cf832c524a1d1d1856d87b6c199609cb046585dec12362fb1572877b463f920ca92f92835ac2ed60ccb04e58286c3d9608fb572879b463ede0b3f236282c7dea420e7f7b4876b461bea0b190b8c87c6411321ff5050682dfc167e92d19a66823fc2d66ccd17a6887dfc191e0df7043292df45ccec750e668c243cbe4abb50fa68c20043f920bfd586887e6410b2098f0417832a41baa0d6b0665834ac14360c9b46a897c9417f1b0d18fe4832bc2e9e0bbf06ea832a59aa20d6b05b585dacbe4a0ccb0b658272c14360c9b0703822ac13361ecb047daa5438ea31f7f064798e2c19edbb518ba787f2419520d6b05b585dac199616cb04e5834ac14360c9b0703822ac13361ecb047d82efd8aa229a746a8b354619fee2c0c6a8c7dfc2fde45c504d7902941b5e08653db97154610020bfd4ca887e6410b20bf8cca8cef74195ea951d728a05448b7a322105138249c3e8e16c70bd38269de981815185fe87e94174a0d9f072fa2e05b601ae518fbf835842fc269250ffc820142e8e1eb95fc887d1c1cbe3ef5051382e94fa4a4a432dde85bd449618a518fe4832a43f7a0a893f2d649463f4a4530f128c20a43efe1fa50568914c480fa0cb14408821a3d8a31fc905fe85bcc8f8eb7910fba8212c2f7a09930b7e8238c12d278f90f8182e1410f208d922286a1463f920df50654abe442d920c6b04b58332c1b960d1b6dc8832d59081bf91840082ff41b720bb961806be46c22e1fc8e7c8c286c199608cb41806de4617fa16f351c887ee4c0be1f0304f985d8c2e267ebcedc8ca724b3cd9b9185fe85bcd4722605f04dc87ee413e617130f818310c1325a3918400837d4b4ae6ded050d8386c12360d1b066585b2c13960dcb046582c6c14b60987054d87b6c12d66a0f2d3baca0419120b0d0464827c416ca0d810bdc82c53a3230df5045283294154a16a5047787d3c1a1ef621574882754163dae91867f85efdaa420b1efb48c5efc2e7e0d0f067f85dfc2d66e2c0e348c37d43df216a55ff087b742e7e9121050e83874123a0d1d06bf825fc1a1e0cff0bbf8243c2e9e17bf0b59830041bea1f7f0bee8d3341aaab6415c808272c2e56176b0b7587c6c2d361edb063d825ec1a0e0b875e8883234131a084d17f8916f42f4e1fa706338299c3e8e0cc704e382f1c144e0d1705bb87c5c122e0d77758882a1415a20a71055887cc47dea95010520a86041a7216def588c7dfc1b3e0885768885b7df2c20bd31f7a8397c2e4a081306499aafc1325bd11e1088367d9a22ed11e85087c152501cd11860085ff43efe16df7cb082f4c7dea0e5f05d29786c8b7a4e9561608289c1c4e1f47066385e9c2ece0a170b8b82a5c136e0a770fe38365c110a259136d3a98442ee60ca30541833358a020a41067c82acc3dea4656d308c3004105217fd0fbf8348c1506174305a19b85414820cf9053082594fc2a08150674836d53201c2118fbf82a143f4a0ad1788098074144e0e2706939afbc3e8e0cc704e385d2c142e0a770fbb8259c162e0957780885b7c3d6a0e4d2a67a20462d7a6f9cf808c7dfc1acaa18121278397c2fbe1ef5064985ccc8ae5bfe1848785efc2e9e0df5655082d241aaa0d0f067f85dfc2e7e16b3789087ac4143a0e1d048e835fc12fed4e106cf82b443f4a4e957a70837d42ffa1f7f351da4b842dbec6e10526832341332169917f89f39c2f4e1fa704338319c14ce1f47066385b1c138e0bc7051382ddc114e1f97047b85a5c122e0d770538bb8041cca0ab10f988fbd4190a9501127e85d6415060d2305118388cf1ce0b4b0bef836f5a1020ddd0b9a96b6b8dc317fd0fbf8c884849e0a2735f785f7c3e8ed6610b9982bd413a65901134b64b863de61f7f05e987ad5af42322106939e174d7de09c707398252c12ae0e4cfa70c7dfc3d466a3aea70c20a41bea1f7f0542aad843d462fb10bd187a4c2ef608fb067d82bec199609cb06e585f2c18d6085b056d87c1c108e176b05c387e6c1796281733e39a8ec86b638d72aad82234174a50db072f82edd4b021f47059a85e9ccc368d610b6f6ad8610521f7f56d085b7c17a6d7a15ab09a8ecc38e70c7140b8e35ca1b6088d05db87d1c2f4e661b46b0c21a42d7a425cdab0ff1842fbed661191082e941cbe0ddd7cb0c7f241beab90104e585dac2d361edb068382e1c148ed8816820835d416ea97810654822f415c61e8b3f5eb8604d4be177b066c8332c3e0e08d2eb30c5ff43de60a930fbf8289c1c4e09273c2e87d1c198e16c70711832cc2e660dd7053b830dc196e0e63044e8342c157a433afe30c3004105217fd054987dfc142acc811f7a8397c174a45bd2f0d8289c1c4e09273c2e87d1c198e16c7071185e9c2ece0a17054b829dc3f8e0d97061b832dc1cc6088504b285d0c16867e15370aa40841b6a0a411250821a56f430a61408075e862ffa0a930fbf82934131a2ff16e2085e9c10ce0a670fa385b1c178e0997045b82edc16ee169706bb87dcc1c460e630ba18250cfc2a4dcd0b99825935b430df50fbf83594166ad0a129b39a99c7dea0e5f063a82e94d476f1a1462085f7c1bba5a574880a6a04a50df1a18bfe87bcc15261f7f2f0d9093c144e0e27049385f7c3e8e0cc70b638bc04142e171705ab829dc19ae0cb7056687d44110ab1010b928398c19260943068582af4d161caa18b9f85dfc3d62c721054287dfc1a1e0cff0657836642d66aca106bf838756942549ed650c7dfc1cdad4a13497ad2863d466ab8ea50c25fcf4be1f7f38ea87a8cf95e088d0f4682e941cbe406f748085f7da142)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3cf0e6f8c243d8be20a1d070e82474167e097f4968835fb8be30b3f5fe0617c616fe1f6f50f882efc121e0b3f63489a4942e9eb6f1070e824741afe82f104bf687c6121e0b3f05df85d3d8d2269255b78828741c3a091d06bfa08c412fdb6f18fbfbe304f7661edd0f518a05b8de346c5729082c7bf5e30df50716b03c42f2a090d05bf82cfc177e090f047f87dbc1bea16b34178835559aa182f1e6a8837d410aa0a550fbfb1a44195e0d99349285d1c118e0ac70fa38331c2d8e0e67062b82edc3ece086704bb85f7c2dbe0cff12c8922bc3d1a1fdd05e982424c05a1f72e078f6b442d669231413882934191a098d0bc6821345fe217a70fd38219c18ce0a670fa38331c2d8e09c705e38345c176e0b770f8b82cdc122e0d77048785ff43de61f7f05bf832bc11fe0b3f0fb785d3c177e0cff5810b1a443df20d610fd8b89c522e2d1710b6fa8e442fbe8971068585b4c15e61f733df28388c150589718fbf85cccb52a4a86e8b8c2f4daf4191718f6eae4041396176b0f8d85a6c19b61edb063d825ec180e0d0705c387f241bea16f30fbfbac45dc028a5123e38362c18520e0b67c882ad4100a1ff9058685d6537221f750562a5403c4e31ea33c7287b74818d8271847f82dfc195e090f059f87dbc2e9e1fc906fabc484177e0cff581087be537621ed5056a9f5dc2dbe17df0bd18bec42ef61f7b047d833ec15f6be41066585b2c13960dcb0be5834ac18d60ceb050d8216c15b61f07072d85dac3f360bcb15e49799419521ef1200a85cd4d74a591538e666ec78d220d6165989784c1bba1fc95c808272c2e56176b0b7587c6c2d36175b0f6d831ec12f60b874058832a418d2c5b10fd282e941b3e0e5f7688be5838b630c010414837d43efe8cb106cfbb444116a16df7cb082c3417a60e5f1f7a87c1418eaaab12dde8289c1a4e70c73c2eb59843e8e09c7073985e9c2ece1ee7050b85c5c14ee09570726821a4110a0db53473ade8480adaab18400830042de6169106e082114170a51cd05718236412420e0b06c08312c119616fd0665831acd7498cb1860082a1415a284b12298be8c4174217c128e6612c63de61f7f05138349cd7de1f4704e38242c2e9617a7053b87ddcb2ce09577808b04041c9980b18fe485ba41852af910b64831ac12d60ccb06e58232c2ef60d1b1ab587fe42eb2bf91072f87c14174aa85106cf82b459a62cc20e598c7b74818eb90104e585cac2ed616eb0f8d85a6c19b61edb063d825ec180e0d0705c3ba4c39a631f7f05138389c1a4e65ed158887d1c198e09c704a28285c14ee0b1704ab937bbd2631fc90fbfa29448f8e0c290634b3e44100a1ff90bac87ae5372217df55188367c3f4a0ad17d188289c1a4e6bef0fa38271c2e961733057a8255cd97a0e4cfd18c7dfce3aecc213973a86058201aa3186fabb444116af961058687c15d8a1923185a4836641baa08ff4118c243c16fee6d10f7c87dbc167e0bbf0fbfb1a441ac20c110bf09a4942e8e0ac70f6387d1c2d8e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd0f0bdf823fd5fe2a7f17ff8828741c3a091d068e87d3c2efe097f7d78835fbffe381210fb782dfc167ef12106576bfc616921f4f0b598375419fe1eb106cc85dfd8fe1a7f1c3f8837d38fe3fbf1637861fc61a1ad190fdf8c37d43df216a542f885c643e321ff5050682434be4a0bbf040082ff416fecdf10fcc821642dee098f04b782fe4e792) (ReplayFast.packedGroup 0 0x5cfc11de))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124)) (b36 : f 36 = false) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [72, 84, 87, 97, 106, 113, 128, 145, 193, 200, 213, 249] := by
    by_contra hno
    have : (pos 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 72 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h72, h84, h87, h97, h106, h113, h128, h145, h193, h200, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R2.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b36 b42 b43 b48 b53 b56 b64 b72 b96 b100 b106 b124


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L2Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed34Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 56 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 56) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 56)) (b56 : f 56 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [112] := by
    by_contra hno
    have : (pos 56).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 112).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek

end Packed34Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L3Proof : Packed34Bank.R0.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L3Data.link m sz extraU0 extraU1)
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b56


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main (Packed34Bank.R2.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof) Packed34Bank.L3Proof)
