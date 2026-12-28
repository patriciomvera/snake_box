import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(11,true,true),(59,false,true),(59,true,false),(7,true,true),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,true,false),(59,false,true),(59,true,false),(7,true,true),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 4496351235) (leaf 2348900355))) (.fork (leaf 4496384003) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 92918464454791))) (.fork (leaf 92919001325703) (.fork (leaf 110512261111943) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 92919001325701) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 118482109704489460334379140)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 81000834017453136196747268))) (.fork (leaf 95118293082253) (.fork (leaf 112710479093893) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 120295719821861886777966726)))))) (.fork (.fork (.fork (.fork (leaf 120295719893919480815894662) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469))) (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 117108257235077) (leaf 122108149311589196837830788))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327047) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))))) (.fork (.fork (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 31337759301653))) (.fork (leaf 31337759301641) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 3959660571) (.fork (leaf 3959676955) (leaf 1812094987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579283))) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899))))) (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))))) (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910161) (leaf 123708011454623))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 125736550106432867944038544)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 125905424130181) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952419553314)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 57727112241161))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)) (.fork (leaf 95119232770189) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904807) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 33538661834773))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 1499191))) (.fork (leaf 34638307680295) (.fork (leaf 65425170161715) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907571875973) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56630687948871)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 57729259970569)) (.fork (leaf 57730333810761) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614601) (leaf 114912455598217)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 59928551710733) (.fork (leaf 59929625468997) (leaf 59928551661581))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306155323589) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))) (.fork (leaf 62127843385361) (.fork (leaf 123709085556937) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 140244250453817950360633488)) (.fork (leaf 140244250521373594172883088) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 64327135158341))) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 134705007206611) (.fork (leaf 134705007206597) (leaf 134705007206549))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 1761367) (.fork (leaf 65427317907539) (leaf 65426781003847))) (.fork (leaf 47834326425623) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804653068499) (.fork (leaf 135804653068487) (leaf 135804653068439))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241))) (.fork (leaf 48933972287513) (.fork (leaf 136904298930391) (leaf 136903762043081))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525))) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701)))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 123710025212065))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890896033) (leaf 123709622460577)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 134706081079523) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 56631493189671) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 1925227) (.fork (leaf 61030211084387) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281)))))) (.fork (.fork (.fork (.fork (leaf 62129856946257) (leaf 70926084202601)) (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69826975162455) (leaf 69826975031351))) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 151729562420147570182111414) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699))) (.fork (leaf 16846315739) (.fork (leaf 16846250203) (leaf 16846250171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))))) (.fork (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4260103) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))))) (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4342047)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4358447) (leaf 4210995))) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4211007) (leaf 4260159))) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4342095) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4260201))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4489617))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4489633) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))))) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4489663))) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4555201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4424157) (leaf 4489693)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4489727))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))))) (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 117659287601196) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 14698512460)))) (.fork (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 123159664394326))))) (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))))) (.fork (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 112)))) (.fork (.fork (leaf 97) (.fork (leaf 738238467) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348965891) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 9060786307) (.fork (leaf 10939949187) (leaf 13087563907))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 81922811273347)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 117273036364967636236304517))) (.fork (leaf 40134925950983) (.fork (leaf 40134925950981) (leaf 40134926016521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 96217938911367) (leaf 120295719893927177397289094))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 85222151577731) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 118209782161559) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 1946378259))) (.fork (leaf 2080595987) (.fork (leaf 14698373275) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 106113677910169)) (.fork (leaf 106113677893785) (.fork (leaf 1351717) (leaf 55528894275589)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 135802505322647))) (.fork (leaf 135801968320663) (.fork (leaf 106115288719513) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184537) (.fork (leaf 17248559295) (leaf 17248559293))) (.fork (leaf 117111478853765) (.fork (leaf 118210990497927) (leaf 40136939708425)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 130306960662733) (leaf 61028197523471))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 121510330671253) (leaf 134704470204565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 135804116066455)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 103972048137830297584074776) (leaf 123709622493337)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 15772442787) (leaf 16309313699))) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 1892455) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 108203214782563847118569510) (leaf 135805324288227)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 69826975162423) (leaf 113039213253971786519461942))) (.fork (leaf 8389615731) (.fork (leaf 16846315755) (leaf 16846315707)))))) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 140204578824383)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4325661)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4276533))) (.fork (leaf 4358453) (.fork (leaf 4358455) (leaf 4243787))))) (.fork (.fork (.fork (leaf 4309325) (.fork (leaf 4309327) (leaf 4342101))) (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4276569)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4211047) (leaf 4325757))) (.fork (leaf 4325759) (.fork (leaf 4440453) (leaf 4424081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4473237)) (.fork (leaf 4456857) (.fork (leaf 4473253) (leaf 4473255)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424125) (leaf 4489661))) (.fork (leaf 4555197) (.fork (leaf 4456895) (leaf 4522431))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4522433)) (.fork (leaf 4440541) (.fork (leaf 4538845) (leaf 4522463)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4407783) (leaf 4424189))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10200743955)))))) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 12215148598) (.fork (leaf 14698250284) (leaf 1925307))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU0⟩⟩⟩, ⟨⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x29c1c9d064e812702274013b0f8e078e81c743638163b80c7074741a3a051c091d8047078741c3a061c1a1de0a1c021d0e0e830701076081c001d0ff683fb01fb70df605f680fb43bd81bdb02f60cf6827b403d83ddbe0eec06ed0d7682bb00bb61cec0ced0276823b003b70fb607b681db436d816db01b60eb6835b40ad812dbc02d83cda0e6d03360d36c14d804da1c6d06360236e086c006d0fd683eb01eb61bac0bad01d6876b036b7e05ac19ad04d6806b07ab60eac06ad0d5682ab00ab70e560656812b41158015b0f96079681cb43658165bc06583a5a0d2d02960496c02583c5a0e2d03160d16e0a2c022d0e16830b010b6082c002d0fe683f301f37c3798179a03cd0ee606e6c0b98339a09cd00e60f66e0ecc06cd0d6682b300b361ccc0ccd026682330033787d303d340e9a1b4c0b4d80d3075341a9a054c094dc02983c9a0e4d03260d26c1498049a1c4d06260226fe084c004d0fc683e301e361b8c0b8d01c687630363702c604c6806343d181d1b03460d4682a340518391bc1918091a088d00460f86c1e180e1a1b0d05860186e1d0c0d0d02868243004361e0c0e0d0306868302837c0418381a0c0d02060406c00183fea0ff503fa0dfae0bf403f50efa837d017d619f409f500fa87bd03bd781bd06bd415ea02f41cf5833d013d411ea00f41f75c1ee80eea1b7505ba01bac3ae81aea057504ba00bafc3ce81cea06750d3a053ac04e838ea0c75023a043ae00741fb507da81ed06ed60bb403b50eda836d016d7866d026d4036a1eb40eb581ad06ad4156a02b41cb5c1968096a08b5005a0f9ac1e680e6a1b35059a019af874d034d40a6a09340135878d038d40c6a1a340a35c0468386a0c35021a041ac00683faa0fd503ea0deaf05ea01ea877541ba80bab0cea04ea807543da81dab81b506b5415aa02d41cd583350135411aa00d41f55fe0f5407550daa82d500d561d540d5502aa8255005570f2a072a8195434a814ab012a0e2a8315408a810abc00a83f2a0f9503ca0dcac1728072a1d9506ca02cae099401950f4a83a501a561a940a95014a872503257c0928112a00950f8a078ac0e28362a0b15018a0e8ae0d140515048a8045078560e1406150d0a828500857870503054082a0814001587f903f940fca1be40be5c07c83bca0de502f20cf2c13c803ca1ee507720372fc35c815ca02e50e720672c09c811ca00e50fb207b2e07641b6505b280d9075960d64056504b280590799783990199434ca0a64026587190319408ca08640065c3f481f4a07a50dd205d2c07483b4a0da502d20cd2f8269006943d4a0ea406a586a902a94054a1ca40ca5c0948114a00a50f920792c0e48364a0b2501920e92f069202928249402483c4b07120312868941448044b870903094084a0824002587f103f140f8a1bc40bc5fc07883b8a0dc502e20ce2c1388038a1ec507620362e1ac40ac5016287310331604c408c5006287d103d1781d106d14168a03441d45835101514128a01441e45c1c880c8a1a4505220122c3888188a044504220022f87e103e140f0a1b840b8580e1076141b0a05840985c03083d0a0e8503420d42c1508050a1c8506420242f0442004287c141e080e0b0d82058280c143a081a0b814102414020a1e040e05818106814140a02041c05f830101014100a00041ff983fe01fe437f20bf803f9c3bf01bf205f90cfc04fcc03f03df20ef9037c0d7cf057c017c873e419f009f3047c007c87de41ef00ef386de02de406f21d780d79815e025e402f21e780e79f033c0d3c829e404f038f3063c023c821e400f03f7383ee01ee437720bb803b9876e036e40b7219b809b9e01b81eb9075c81ae06ae60ab802b90e5c832e012e7045c005c87ce41e700e730d9c059c80ce43a701a73fe05380939009c878e038e40c730d1c051c808e438701873810e020e400721fd80fd981f606f6417b203d81dd9e0dd805d90cec8276007661ed80ed9036c86b602b67016c0e6c8336409b011b3006c0fac83d640eb036b3e0b5803590eac835601566095801590f2c8396019670d2c052c8096438b018b3022c042c801643f301f33c0f3037320b9901cc0eccc1b300b32199904cc00cce1e980e99034c86a602a6602981c99064c812602267e00981f19078c81c606c660b1803190e8c834601467048c008c878641c300c330d0c050c8086438301833c0830103200190ff407f4c0fd037d20be901f40ef4e0de805e90cf4827a007a61ee80ee9037486ba02ba7c05d039d20ce902740474c01d03ed20f6903b40db4e0b6803690eb4835a015a6096801690f34839a019a7869a029a404d21c680c69811a021a400d21fa80fa9c0f5037520ba901d40ed4c1b500b5219a904d400d4fe1ea80ea9035486aa02aa602a81ca90654812a022a700540f9483ca40e50365305940194874a41a500a53c125002521e2907140314c3450145202290e140614e04280829001487f203f2607c81bc905e480f207727c1b900b9219c904e400e4c3d901d9206c90d640564e02c81cc9066481320232600c81f4907a481d206d2782d200d243a920d4805498252005243c920e480649c3490149202490e240624c0890109200490fc407c4fc0f1037120b8901c40ec4c1b100b12098900c40f44e0e8806890d4482a200a261c880c89024482220022787c203c240e121b080b0980c2074241a1205080909c02103c120e0903040d04c141004121c0906040204f8202000243fe20ff007f186fc02fc407e21df00df1c0be033e209f100f80f78c1de00de21af105780178f0e780678813c411e001e30fb807b881dc436e016e380dc075c41ae205700971805c079c41ce206701a71fe0a7002710e38831c011c6087000710fd883ec01ec70dd805d880ec43b601b6302d80cd8826c403603d63c1d600d621ab105580158c3960196204b104580058e1f300f31039886cc02cc603301d310698814c024c7c02603c620e3103180d18c146004621c3106180218e083000310fe883f401f461bd00bd101e887740374781740674413a201d01ed183b401b4435a20ad002d1c39a019a204d104680068c3ea01ea207510da805a8fc06a03aa20d5102a804a8c02a03ca20e5103280d28e0a5002510e28831401146085000510fc883e401e4786e402e4407221d900d9181640264403221e900e91c0d2035220a9101480e48c19200922089100480f88f83c401c4436220b1003118744034440a2209100111c3c201c2206110d080508c042038220c1102080408f00080ff083f840fc037c305f001f0877841bc00bc386780278403c21ee00ee181b806b8415c202e01ce1fc19c009c208e100700fb0c1ec00ec21b6105b001b0e1d600d6102b08258005861e600e61033086980298780980718418c204600861801807e841f4207a01ba1c174007421da106d002d0c3340134201a10f500750f81a806a84154202a01ca1832801284114200a01f21c1e400e421b2105900190c3a401a42052104900090f0f100710818843440144301100e108308408401043800807f041f8207c01bc182f000f043b820dc005c1f86700270403821ec00ec181b006b04158202c01cc1c1980098208c100600fa0c1e800e821b4105a001a0f0ea006a081504128002830f2007208190434801483809007104188204400841801007e041f0207801b81f05c001c0876041b000b0304c000c087a041d000d0386a002a0405021c800c8181200220401021f000f01e07001b01058080c0074060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f03049e4bb2610021f5d0bff85fa43fd2170f059185d4414f20dd11264cf624145538c98b2883122519316890b8d8226c15360df304058782c13160c4b0b058312479a228d106b8834224a9317ff059187aba529317ff044587a2c1be61e0b06ad8296c6e113a4986008237418320a19061c4f12656123dd10f354d12616a20dd09224c5c6c11360a9b06f98202c3c16088b06258582c73413b89868e8b622571317f90fb24ce262ff2162e91c4c98c43f153d8986f98222a5b131f9d06ae4d6262ffe0ca3069485e443c993189843d82e1c188a0a45054987fc24d130a83049e4ea261b061f5906c987b9c2fb617bb04c38ec2249130b5106244e2265162160c9444c2e342ffd308986f985fcc1ab61f9b1b84cac242cc52709851d8305a76131ff104a24ac262eca17930bff85dcc47412d09854e826a26a13163506b88e42612ea25510f844c4261aea255104444f8262ee20db113304d82612b20d789304c24d411013a09851d82b1a54130d9d04194c8263f260b9306c9822cc68130a730419490261a3a08329c04c7fec1a7128098b4485d9416d2096906244bfc62fb609869bf8c20043eba1793051585c6c127a3da105a1880c42cf125f18fae85e4c2ffe1e4304a187e8a7de30b190fec4bbc6131a0b9e9b78c5874139126f18bff8dc442cc52af1869c8994410860bbc9e78c5d7461c208329a78c2e0c177924f185ae8e3c6173a09c89478c7884110130f1862482e9414293f718bc982ccc2d99377184c58e3424ee317930bff8e9c44ae2166318c0828cc716239b092b8c5a2410b60a5b04058782c17161e8b044482f2417a13a718b448a1c46302179b052d837cc3c161f8b0f458cc8250e316890bb285e4c73620df30fc58356c18921f5305d2893043c66168b050a8282c10d539b18bc985ffc1116179b126082f442cc60a3317704eac610022f6104404cac617b60c3b0bed828ec3d4e0c1717a04e2c67ba21f529458c2f4415d617f306454fcc62ffe0b230ba882e341ba20a8d1998caa04111523319b288296a7a6317ff06ba89c442cc525318bc985ffc1a463da11c7087d4a7c630a2b0b8d8f6842cf1263186f985e6a74630df30fc58f34264633cd10444488c6100208c10ba08222469220bd09c18c35041b2128319fe88262a60630df304c5480c612420c789fe8c37cc2f960b389be8c7ee42fb127d186f9827ca77a33cd10f844af4611520a1499e8c22043ce20c489ee8c37cc1ab52dd18440835c44ba30ab106244e7463ea61e0b046d4c7462fe60b5a90e8c7c2411121eb10624879c475a30db104404ab462ffe0b2306c68298a79a316890bb2835a43cd20c489c68c7ac4111128d184008258411c208809fa8c348c3ea52f518400831841ac208809da8c5d942ffe1769042682b843e120d7512a8c5e2c14160b6a94a8c9a4410b531518bb2827e42ffd3e51852d837446ca31e0b0f454994611ba0d390501830e264a308010ff98272c78c208809a28c5fb410512451942885ffa70a31eb106244a146109a0ae11d48892441ae92f91842689e426f23171b049e49e46464232a11cd08ce4611161e8b06f98782c2e360d5b052d8d98253230df30b8d4c6462eca176905708ea446d233491044449a4610160b8a9d48c5d942ffe17690570821341ba12c9186e88d24671220b8a9248c35ac7123080b05454a2461be60aaa9848c5fcc103520918fe187aca7e230a3b05bd827226e2309751388c216c10160d6a9588c24f43d8616629188c202c10b53d1184fa834325a231e890fb287e4c16f60a4706d38305c502209c905ae831a42f3a0d950b59820ca44232c1106ca4f046145622609608c25941065341184b9820ca48230a3b06d34e0462f3a08329408c369c182e22010bae4ff8614760c0697f0c20042d1217650440831241a42096906e84f7862eca1ea50fa2836124bc316e106f08590253c308010b448784412221ed09770c5a242f261f5306ad8236c1be61e0b06cd8592c1b8624e184c88312271c3089b040585d6a61c31fe70bed87a9a7ec31f1904824bd863eba17930bff827cc4ac232a099b0c7d742f2617ff0fc588c844ac30df30f218250c72013161846e82df411fa0b929730c5e9418f1366198c08d1824cc30801160085a2254c308010b308ca0244c30b390b3c4f1861b3217d89630c20ec134d34618fae85e4c7f4209431ed08d6043ea53fa18bb287d742f2617ff04318298c3c8623a18fb987d4a7b431f5d0bc985ffc12862c209cd0c20042d1217651390822043ca2166106e88930416d20c489950c5d943eba17930bff827cc3fe6160b06f98202c3c16179b0bad82a6c744127218b4485d8461823321926083122464317650fae85e4c2ffe1f8b06258592c1be6080b0f0585e6c113608db1d10cc6043ea61f731ac08298c58431e23049e4d0862d121fff052f831225043175106e84c0864e820a389010c7a243eca08e90574827224f83097b05bd85f6c14761ee7043389d04172535c18b44831242eca1f5d0bc985ffc3cbe0a53049e8788c10c60a63060a82f443d220dc29660c5a24588217929260c5d9412d20d5106e84c3062eca0b690b4882f425e83220105ae4dd063fc60bbc93a0c23743f060d8305de4cd06100216890bb287d742f2617ff1a20822043ca2166106e8825a416d20c150b318298c2c861e23049e8b10616a60c489a20c20042d1217650fae85ffc3c220911041b878dc13a2093d060a8788c14c523818b4485e4c3f121f529ac0c5d942ffe1f730b618598a630317650bff85dcc1a460a629b40c5ffc1646175105464aa061be616ea9940c5d84110122818bed825ea7903093d1640c220469030a9b0f058582a71030b83049c4a206182e220104dd82dec1b4e0a31061887a2416ba175d0434878a413912d018b75837cc19d525018bed82f6a7203179b04314a4062eca0d2505a2828527c0317650bff85be410f126018bb285e942ffe0d230f3c488063eca34010fc94b006500208809a00c33cc2de608329c00c5a2450031ff304058312c1891) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38158fae835d474520974900ac24f414461f5297f2c81e417a137e58b4485c2c1116098b0f3582f4411120d7505e487fd41b2139e585458c30253cb085b1db24c79614b2178490f2c7d742ffe0d5b0bad837cc1016179b044d8ac4245cb1e89046e85ffc1946179d0434893143e722b449072c7de416f21ea104684dd96127a0a2305314ed9614c62b658fae85e4c2ffe092310024b59611ba1f930fb18238c132529659f328313a62cb20650fa9485964e820d389f32c58d46cc92e6584e287d926ccb17650bff8355448ca0a750fb9835ac462228649a32c28ec1bcd24658b1a8fe944b0928658bff8961440cb09c30b314fe9678920a7497d2c30ec180e27a5849c834e41ab2378499d2c5e543f2a0a749ed2c5a2479a208890f8487ac418920d7117e2835fc3cfe2b089b52c202c105526a58fb287e4c18ca1f13106248a961be6080b0b8d8216c494b1663053187b0c68f130a58fb885e12414b0b050fa087c625e4b0d711ba24dc963ee20b089392c2754183a090c9592c7a9c2eb933258fb2832946d893d2586f98356c6a4b09230fa9494961bda17329c92c5d942f2617ff05158356c3ea60d230bd2859e2744b16890bb28f344142a1ea505d283014189216b105824a09615320bbc9812c5a242f261fc506024bf162d1217650b948af42778b08010b44878c412620b089ee2c272c3fb12dc585ae85d74173a21989ce2c20042d121e310698824127d8b081d04e64bb165ea21f089b62c34743d6526c58b4487e2c15562a79062448b16188e25011662c9784180134c5851d8fd12498b1f650fc98291c182e20c59a22836527e8b168705c38f5126e8b0925062449d1610660d6506ca4ad163ef20d790f0187c8a7a8b0a0505224b51610d60a149aa2c5e4c14560d5b16424a5161ab626310531485161be617f30bd582eac10ca0a149d22c37cc11160dd09922c2374180e086715784b1162fe60d8a9a22c229410652445860082f843dc216409822c9ba43ec920458bcd8598a7f0b0c1712048a0426f0b0c990b2049e1612520d949dc2c7a243eca1f9304948329454120d5c9ac2c7ec42c8125858bc985ffc2c6a0a750f35835ac1be6080b06ad8216c3ea60923053148a162fe60caa9e42c37cc11552c858fa98d2162eca17ff06918b982510b17650bc985ffc142a3cf9063c4dc1610660a1d06ae4ec161ad60d749582c20042f36085b052d837cc10161e0b04f987e2c1ad61e8b12fc4f8161ab6175b06f98202c3cd61ff31efc4c81612420dd09102c5e6c10b60df30405827cc1ad63df89402c588c2ffd30058f8c82212400b1f531ac08d1e25ff30d8d0bff4dfe62e360a9b06f98782c3cd6160b1efcca98473512df984ac82de26bf30b5905de497e611022a611404825d41a420dd09f7cc237411ea0c030b7a49be619fa08229d7cc85a43ec92af997c885ffa65f3083b040348be6100a09849e7cc348c164a1f529a7cc200414c20b6104404a3e61002168904f987e2c5ef338c904404dde63eba17ff170c87f6452920a630bec825f43ffa093c92bcc231c158e16c70bed828ec3c7617a70ff38369c17ce3c98953cc5d9412e209a50f424f1e62d061e74963cc213419bd34798b11824f248f3087d0b994e1e63eba2d3905fe8c4e240f308010b448c3041792088105b8824225773175b15844cee6109e0c431adc4f6e61a760a6713a04d6e6180208dd060c82864109e1e390fb68bae63ff60c0705038eae62fb60a3b0f1d87f9c1b4e281105f38f16249731f5d0bff87ef461730b230631482e63f7a0c629f9cc7d7417fa0a589b9cc222c2d160df305058356c10d62b09050a4b4e610020881052c8e4e617e617f305654c4e610021f5d0bff8220413e60bf30ff9837cc2fe6080b0bcd82b2c2eb60a59158487ff414c5303986e48272240731f5d0bff827cc3fe6160b06f98202c3c161ecb0bcd85d6c15361fd91584824f412fa166290ecc20042e360a9b06f98782c1116160b05e887a4411013cd984f987fcc2c160df304058782c2f36175b054d8ac24562137598fae85ffc1116294906f987b0c6f213d59844087f6416820bd092acc237412762c59069d85e0c13060a6705de4d9661be61f8b06244e9663eba179306b185d8c13093c59990482d7258b30bdb061d8cac42fb60a3b0f738305c6412281097ccc20042eca0b7104b8822044cc209f306b488a625b3309f30ff9837cc1016098b06258ef42433309c906ce890225d331ecb0bec4da661be617aa934cc582c11013a99904c820025533171b1d0c88a661be637709e4cc23743eda175d05ae8c824513309830bc182ef2413309f31bf8822025e331f8b0625837cc10161ecb0ff988c662fb208010fae82e6478c2093d1f788220262331f090444835c47c112e198fae85ffc110626889d0cc5a242e36089b06f98202c13160c4b1f744906610021f5d0bff879843ec208811d588582c11060a830f0582a6c127923e994688d20453912de98fae85e4c2ffe1e4304a18318a63d30db1046a8c4227dd30c491e68835c43e1126e98bfc8343a75d308010b4485d943eba17950fca831541aae1e77064f8337c13be17690570859d43cd60d6b06f98202c3f160c1b0545831241ba20d7114b4c5aa41159316985fc85eba42d317f90f174f9a6166a08809734c5fcc109536698b4487e2c18360c490f9485aa419593c6984c58b1a6532229c89a34c254411012469840087ffc3d22174106a0820742f992fa99cd487e7a6f5308370f6b8a78411160a8b06f98202c2e360d6b14e48f7227353080106ba825d47b9208d5059a8b2026d5308010bb285da47e520df30445879ac75220bd106ba825d41a42174105a8899827e5316890fae85ffc13e61f8b0b8d8356c18922b09191482a2c3d16294904058782c1ad60a5b06ba825d414c63a298f3e85ff412793229840085a2475220bd10b2887ca41102174106a0835d44aa20d0897e4c5ffc66c22f61043188cc4734133c993c888f26489229c89ee4c7d741aea09750faa834d4127929c98fae85ffc1906) (ReplayFast.packedGroup 6 0xda506c248cf618ca0c449e9ec7a243f260b7b06d38305c1392240906ae484f62fb61ee69f1ec5d946b020d250fcd88a14547b1f5d1fee82412447b1e8905788fc4472a9343d8bb285ffc13f237dc941ec332c15560a590f424ff761afa0b0497eec9b74506937dd8fb282b643de626dd0bb28b7743fca283496eec5d94506a0de515848356c1be60db70fa5822ac6dbb1f191ce249b762ffe28891aae8f57456ba17770626823dc3d8616630fcd85fcc10360ad519ae4bd766cba1f649baec5ffc164617510f3c4ad7615c2329c99aec373413c60db69eaecb2742ec92d5d86fa879326abb219d132e828ec180e086706f387d945d1a365d8bfc82ada4cbb17ff05bd8369c182e281105ae827b4463a08f70f6182b543d9a1feb18448206a5f3b0c01046e830ec180e0ac7043382ef47df20b83057a832d4160616410be0878e2433b0c0104308ca742eee17e104f0895642c81329d8bb28d274513a2c9d8ff289472693b1765068485f942e11289d8bff8262c1716178b06f98202c1416171b042d82dac6e19231d8f448f7b43f252d1d865a859026a3b2ced05c9494762eca0c1515848356c60623bc49f0ec7a24118e0ac70bed828ec12f60da714088f07616ba091d1c784d07610ce0de717764e076177a281d8f4487e4c2f4e08670bed828ec3d4e0b7b060b8a04416ba3ded848e87874702209c892f6c7d743f3216d9049e8278c11093eed9c688c4625ddb08dd16768a2d417260af50b7a8240c15fa0bbc9676ca26411b934ed8400879843ec208809476c200415362a990f05879843ec2269893b6c23743f260c930f8988db6177a0be304194b5b615de1e1f12b6c2ec46e49396d8bb285da45d89316d8600823743eb217591b36cb3d41779266d8b318298c13863a0c9936cf6b41b29226d91728357278db1fef1636ce1b41001346d8610828842f09386d90528341250db08dd06038219c648a3c2d14124deb6100236351a7c85e647ab133ad851a82ab2475b09c30b994f6b6476a1f9296d6c799445ca0d9506ae8ead43f2531ad9ca682ef2435b0c01124687ae413820c509356c3744442a09d09556c356c1be6088b04e84f2b654c234489656c7a243eca1f9304948329468120d5c9056c7d74419a36351a7c821643fb20d19049e4ccb641ca0c009196c2bf43efa0b929696c5f6c5649352d8bc985ffc3ea6253114a24c4b6501209d09096c7f9c6e6a17db04f8831ec19113a2d8bff8328c10a20b910f264f0b616b238809616c20043eba17930bff87e5410aa0c9f061f824fc6a4a1f0c93e6c5e9c10ce0a670bed828ec1a760c7b05bd824ec68e939cd92668a334619a3ccd157c8e3325d9b0ac104858342c1be617f30fc58322c5a993ccd853687b5a599b1f5d1e6c85ffa499b0a6d06bf4e33614da086e9466c29b43f3d30cd8536879fa419b08011a7c8220412321fd893a6c2f6c127617db069d87fec3dce344c96a6ca02417a1354d844982ad410d9394d8600858ec140e1641046c824e25c9b0a3b1b26c301c10ce3f8c9d26c3654549b0c47052385f6c147617a710264d13614ce2e8c9226c5b2c3d5631e49426c5e4c5f1a17fe9026c301c7f1b0de717464be363fe629151d8a49e361b260be70f1d8281c1271238d93c8829ba7b1b0c7b0b3d879ec2fb61e3b069d85e9c140e17e71746c23744e82325506c9824e41a060bbc9146c2f8c2f060b929646c5f0c3d65348d845a821b2491b08dd0fc985ffc19460db90b5c82acc4df1370d92ca8598a4e1b1e89046e85ffc19460d1d0f14894344df216b89286c7a243eca1f93068e878a410660db904b2822e24c1b0bd50b204e8362f262c150bff4c836108634f09106c7e4c1b4e0c171c0883572481b17ff065182aec3e0e1f8706b38234416ca1f230bbc4efd63d121f6505238369c1b2a0c6906ae4d7d63eca1f9305238305c4e8931f58bb287e943d3a0872977ac7b8c4a4936f58bf685cca4deb0b9d0fd687f341ab932f58f7987d9245eb1f9304698ee2259eb16990b204d3d63f260b7b05238305c10661e890fb282bc42cca09c905148365256eb0c010f448368419e209c90b14828a45cea0a3b06038219c7ceb2741049c4b9d63eca1f9305238369c182e0d951a088357278eb17db0bd389d0268eb0a891dda8322270eb0d8306c94a1d611ba0bdb049d85f6c1a761ee7053388752776b0c010f44827c4426923b584b987e727b6b1e890fb287e4c15120c89043887ec4139217a90fd4836541aba3ab58b5987c72556b08dd05ed824ec2fb60d3b0f738299c51320d92945ac379c73aa098306c94fcd62eca1ea50f3c4dcd618021e890ff38305c2c2e17db051d834ec18f60c3b0fbd82a24191221358b2085bc43f6209c89b1acd3e42fb126358b4485d941a4a29010f7185a14134a0b050bd883122706b095106464a0d6100216890f1882cc42ffe26d505318216c10160b8b16ea48f5674aa17649eeacee141b292dd58bb285da440aa3bc49ceac237410ce0de710eac2ef41b26177d04c94db562fb617a6936ac5ffc4eaa16631c6a87d742ffe34790bc98e4542ffd38d58fae8a014127a171b06f987fac7aa937558bb4827424eab1f5d0bff85e6c1be6171b1a3c4f5562f2609330519827324aab09231bca4e55611ba0c0704338379c64aa274105de8324c1b253a558fc28339417093255846e885944e8216fd05c94d1562eca0ae10bb48342250ab17650fa287a1240ab0cc506db4fe563ffe3ec497cac26743e19379584e187d4a4f2b175b0fa94ee5610022809158285d0417a13d958bc9828cc126617cc92cace05414c539958bff827cc3fe60df3040585e6c57721662934ac5d6c15362b64954ac79ac1ad6211506f98202c2e360d5b042d8ad92512b280905e88bc5448d20d90978ac5a242f920bc90be64ec562ffe09f31e8a87fca462b0cd513044f4561be6080b0bcd85d6c64293915844d8a4561016175b1a92484562ffe1e6b06b5837cc10160d5b042d8c85656120a62910ac250411013c158491821ca582b16230491887943ea5))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x334b85ed830ec127617db051d834ec3dce0c1705338892a429708010fae82f446f5a20ad1d5e82d0419ba08989125cb3b4556a0b931d918c28c7e65384b8b478327c75e5304b840085d943eba17ff134585e543f2a0c9f06ba879ac1be60d5b1584827e42f2617ff100589bc2431717650ba2823143cb237f29345cebcc2e6e168f0bb285ffc13f22b0b1b054d22e198a088e9245c7d9412b20c6506ca8311c148e17db051d85e9c180e30209585c5a242eca0c1515848b42e1ab608db06f98782c1116164b1085c2f441ba2099112444d82e1aaa3c0a9305c2a3c3ee21f0911ea8882e5122098a9e05c5e4c2ffe0d751e98879ac422a09c31e924802e4aaa21149ff9c319449892ff393e885e6a6fe7089905ec49fce3cd6096b06b5837cc2fe6080b04f987e2c2e360b9b05458216c6b8233409f79c5b346122096a9b79c37b42dc617329d79c5d942ffe2273043b827e451e52cf38bfc820ba69e70bd106e887a4468d128f38bb282b842ed237730ff28b9ca6ee708011549879ac1ad60b6b06f98202c141609f3054585e2c75220bd10f8487a4451e12e738fae85ffc55261e6b1152835aa64e727091100489ce1002168911e9878c4126238738bb285ffc13f22b5c9039c37cc3ed53fb384828a8f43e3137b3860089ff411b93bb386ac85902576717ff0651835e43ef20b590f914d6ce3d121f650fc983094144a0d9490d9c7c24716608889759c7d742f2617ff04f187b8c127a1f530b1183274142608729259c2564467938b3840085a242d6209b119e84fcce3d121f6505bd8241c190e0a47045385a9c1b4e17671b198c4cc139229338f3288b9262671e890fb2829243e4a326c9b19c7d943f2634fd06ae8234c12ca2ec30f8e4b0ce2e260d9d05d6490ce187627091f294a0ce100216890bb88b7427fa725d104404bf4e3e1208010b44822243d6231e919e848f4e100217650bff827e449262a611d6988c4c64a60d7504ba85d541a4208809d69c5d94182a2b0906ad8236c1be61e0b0445879ac2c960bd104ba826443d222fe09ba9c7d942f261f930bff82b0c13861f5304d98931469fa08330b0a821742fc61eb29f29c2f6c127617db069d87b9c14ce2b129929c5ffc6f2628090fc58312c1be6080b0f3585e6c1136370c9fc9c7b9c14ce22e29bc9c818c1ba127938f4487e4c183a352299c9c212c189123938400835d412ea174113044964e632617fe9cc9c5ffc7d263193942685b0c73293e939468820041aea231504ba4ea4e11da3d8c9549c20043eba0d7504ba82d542eaa2a129249c5ffc732a09c30bc985ffc3fe62ccd1d8a8202c144627949589c5db44e8238a29189c7d742f2617ff0f35835ac422a0df3040585c6c1ab6085b0b3187b0c138620149509c24d47825321385468884e3d3a1f529e09c78d479012c138bc985ffc2dd60d5b0fa987a7412460a8c9ff1c2fb418192fe3846e825ec16f617db051d87fec10ce274110b2824e4153235f89cf1c8834139129e3840085a242eca17ff058085c043c2209110424827e471c522e393a08d28a79c71f6506ce825942e260d729c71c5d945ac60c1515568ac227ec717f90f4b4bd8e2ffe0aab0b55837cc2fe6179b0f8d82d6c76c92d6397318d58e6eaa176492b1c202c10b635a294b1c23745f3a08430f7e85bd25cc732630bff4d98e14762d1105248af0c73f93263844587a2c1be61e0b0b8d8356c14b63b649431c270c537a1f529031c5ffc11160a8b0f458a5241be6080b0f0585c6c1ad60a5b12ca4d68e4cda17fe92d1c37cc1ab62b0894d1c222c15161e8b06f98202c3c16171b04e58296c6ef132a3918e82d72454709cb1f788c942594739fd04e44d28e1b2624a3985182e4a71470d931d9182e4a614708dd0fc985c4c1126236c9b91c30ec488a364c9d91c23743f261fe30bf182ef4162608329a91c3574173a0d9d04e4820cc770a3e238bf1882425c4708dd04338379c1b260b9304498dd02444717711d684f08e176208049611cb164598a3bc29211c5a242eca171b044d837cc101617ab06258f34461e13bc397268a20257871e890fb2895e4683a0a3b052385a9c1b4e281105ae824a41b3a326c9761c7c941b2936c39bca8318a4d871ee705f385f6c3c7617a71ec14f30e3eba17ff042d8276c18c631f50f61857f412793f438bed87fec3c8e08c7069c833d419320c3491a1c5fcc17e53d438b4487e2c1a960c4904b8826a252871f650fc98a9341b2a0ca5041987f9c6cfa0c169521c7d9440862c4306ca4f10e2ce2349c9621c7a243eca1f930652824a479e13043987085d7240871f9306238591c2fb60d3b0ff382e9c10660d1d0bae4f60e140e27411881885947307316d049c4a60e15363a190f058fa0e2c1628d09741c2b8c111e0bb10b824ea0e10e62283181885b6a450708010b44821cc3db609db06ed85fcc10161e0b05f98212c16561eab0ba58312412e209a90bc282424567a09210402826c4110131038f738f1d45c053e0385d8837325c070c010fb2823743f261ee705f385f6c3c761f870bd387f9c140e0833049c834e4194a0d9505b289ff61ab20b591b364aff61762096d11fec373411122c45040d4d7f612e21f0892fecb1e42ffd39fd9fc287e4a53fb160504024c7f63d121f650bff8328c16f60c870bb3827243e461e6505bc4f3f62fc60a1d05164d3f64efa1f64927ec7b9c2fce17db069d82f6c12f61e7b1a3a4ddf616e20a5893becf4f43cca24c495bec2374177a274105ac89e325afb1e3b05034d5f63f521f9c92bec5ffc3f1638bd06f987b0c40893e7d84bd82dec6cfb17db051d8d6f274fb08010b4487d742ffe1f95042a879dc12460a630bcd837cc3f1616eb062487a743e1927bd840085a2411e21f29135648ef63eca092f06fc87eba6b7b1ffb0f738219c5d1929bd8bff87a2c6eb21e0b05118296c14c526bd85fc87d92757b08011b1a8d3e4640a1e589e5ec5a741aa209a89a5ecf634447a0c889c5ec7d742ffe1f8b0625837cc1016179b044d8dd92767b176904844acf62eca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6504ca83254762e1e5c9acbc7d94632e0c951a0b88082632f1f65046e8e05c6a2e0a9505c18210c70392a978fc58312c2c960df304058782c2f36089b046d8ed92612f171b06ad8ad927e2f0b410490822026e2f0a3b168b49c5e189a2b169d8bcf56c1b4d2b1799038b45c14760ac711b34b45e182e2c169a8bcfd1c640e22010ff38305c2fb60a3b04638219c5bf52617847a8231c158e17db051d87f9c582f2201105d4d05e12f623c705bd4e05e640e31e6940bc5e84127130178f4487e4c15da16ed06a7823fc15fe0bbf06ae831343d4e0da70bed828ec17b617a71b734c79e4dce20bb140e828ec6dcf0ac715fd49b9e4f8e1f649d73c7d942ef20915067c48b9e16a2095113304b39e2ea23f3106e887bd440e6088a9873c237464121ee70bed82d1c2f4e1eb505de837543ee9236784338afea7acf0c430fba4b59e10021f5d0bff8da9c754e0bd106e88ce9c16a209511f938b86460ce162315b2824f44072085b04408202c13963ef09833c20042ffe0a631d8a8216c1102080b05a08f712674f0d5b05ad85d6c1be617f3040587d2c3d960acb0ff98226c5c322b4a9b53c222c4b4629a29d53c37442d1224c10f288fc9c5c322f191d588c304189128a78fb28304417f23a4c9f93c20042d12089b054d8202c3c160c4b0b058f49e18922d279860822026a4f092f11de8cd2a724f171b044d82a6c1be6080b0f058262c1896160b10d94a89e3eca1fff1113c5fe4165d3c278fb285fe4125d342784008ce1c3eb938278f4487e4c11a61e1d1abe835725f8f17f905874df1e152a27c78f4a888043fce0c1711e3c5f6c147608c71aad4d71e2f420cf492e3c339c1bce2f0694e3c7a2416f60da71e0e85d725d8f0ac71a0e4db1e5c460a3b060b8245c408e2b5a9163c7a244af2341d051d82dec1b4e0b5d06ce82e7459453f4786268d51a5e8f1f650fff87a3c169e08cf0f678313c189a1ef31aa3ca07441763207051d82b1c5bf52147846e87e4c144e0b270bd387f9c169a0bbd185187eb417c62a089a23c2ec4121124478fc982e4c1b2617e31a044811e3d121f9306ce82e74106609c90bf18cc92670f17950fca8215418aa17dd177d4961e17b60c3b049d8a1d42fb60a3b069d87b9c182e0a6712514aa1e10663707114682ef2790f0c1d18218ac4a690f1f6504e28d3ec17b617db0fb387b9c5e0f081305c94dc1e3eca1f930579823cc106533079a328364a460f096d0b36822fa5a0f30a30ff38285c2fb61e3b05e38371c7a213e0785d8822242e0a260791428362a740f28f104844a81e69f63207861d8cac414760b7b060b88c74502138078bc985ffc3ea60d5b06f98222c2f360bd117708598a57f708dd1a7d8c8345bf53dfb8f7187d4a5bf70c01046e85bd415ea0dd505ea887ee5a3a0bbc9f7dc8bd413912efb987d893ec5012084b0bf987bac3eca0bf91a6d4b3ee49b616de9a7dcaaac180124fb8fb28cb6c17f20dae987dc5d942ed2327b103d83134503a20bb051d8b3b46975237b8b4485f2417921ecc9abdc5a242eca1793156882d4441b60c490592828cc1792218b1e3d85f6264f7255b0b6f489ee17920bcc9e3dc28543fb21e59054282c141131287b8f4482dec73c5207b866f8feee2d1217650bb4825b42cea1e6b06b582dac1be6080b050587e2c1516178b05e88374416a20c4905e48ccac11113abb9595825b46577167505b58282c2f1630ea9a5dc9cec565632db06d78e3ac6a7520bb85bd8369c182e32a3140849cee1bce28b505c98ef6c58761fe7048e8b4b26a7716890fc585bac67b60c4906e48b44414760de7145a823bc172616b1057188ff458771e891ded87f9c2c2e17db069d87a9c3ef60b5d04e482e7457b53bdb98518af6e2cda09de99edc7e4c16a2232b0446832341866089d054e8308c16ba09df0f5385f6c3fce0d171e71820ca65b73ccb0ba88e9142dd52cdb8bb48936a69b73ccb06d74936e4ab61f650bfc828ba61b709ed06ae4836e2f2617ff0b418d8ac3cd63d25108a4ad6e3f260da7060b8dc127ab70a3b16adc2b1c6ab7296319224956e49d608611e758b3ac136a0a2f1f8d8d16c56120b5b046d85fcc3c161eeb0b258b06a68b717ff18cd836bc2ea20b231e6585bac3dd609eb06f985fcc3c16169b0bcd87f2c12560a63059c829e413b21e8298cdcaa6c16b608db0bf98782c3dd6164b120d4aa6e613616eb06f98222c2d36179b067087a0c6236312a984dcb9347ed5209b858982ef27e3717930bff833ac15d60df30bf98356c3d361f9b1584833843d060a6312aa8598a6237099104e885d441b5e286d051d82dec120e0c8706d385d9c7dd52c1b9e65836bc483716890f4487d9450da0a3b05bd8241c190e0a4706d385d9c7dd60c49059482d441392088d0f92822741b2a09651a7e4fbae3d121f6506e48264413920c0d0f32827b444d93ceb8fb68b3ae15c20cde9a75c26447fc524eb856c8c9aa71d70df304c58c3ae11120bb104774fdae3d121f650bc987e4c2ffe0b7b05238305c5cd61f5306198270c1066080d04b2827b44a560d949735c5e4c136608531a7e8a9ae113a2c2c9935c5ffc6a562b0910d58eeac15161e8b1e558202c3c16092304cd8296c3d060a629dd5c5a241ba20bd105a88264418921f8b06f985a6c2f361e831895486ae56563a2b0fc5837cc3cd6096d0b3a4aaae13c217e10b2048aae1be6169a9e55c5e4c2ffe088b054587a2c1be6080b0f058356c13360a5b0fa987a0c40c92b2b8bb28ccae198a08ee9195c2d441ba23d8916094d4ae5a1616889295c88343e4a09c89495c5c4c1065312b8bc985ffc2cc63a7d1bca4d8ae78f217fe9315ce7f45a213a2b8b448842c2d1217650bc98222c1916168b06f985fcc141616eb06ad82bac10d62b0914e58312413220c0d0fe487fb4142a1f530fd98b0b2539716890bb285e4c2ffe0b5116098223413861ea9040682ccc14293ccb8bff85d4416460c8c9265c20042d120dd105e887a4413222f7897a5c2fb41051374b8b448930449c20bd095a5c852c3fb1) (ReplayFast.packedGroup 6 0xadf15978f59a5bff0bef1b7f8d8bc15de34fb13778bb1c1476352f17974dbfe2ffe084d10318daa461822576917fc21843c122f5106b08318415c209f305f9837cc2fe6179b050d897c472fe3d7f056f8acbc495d3d7f85778bb1c4ab20a3b1b2f4e5fe3eba179306b182d8c167e09bf0621895e4458e0af519d6835fa44ff17650fae85e4c2ffe3a3f06b182d8c167e09f90bb48eafc10c22f51057082fcc137e17f3050d8bb1c188625791163828ec15ea0d7f06d3828d43e5a26bf844e82d72757f28891977837cc13e61f8b060d8d8bc7a7e09bf1a7d8310c4af23197057a88b1c18fe0a3506bf8ddbc631e0aac9e9fc20044a7e380e9a9fc86cc3fdd253f8b44888c448a23b5106ba87ca41ad60c4904058e792747f17650fae85e4c2ffe28df0f218250c2c7e09f90bb48bb7c5fbe2ddf0b5f4bf7e2ffe084d04318216c560a080b11188ec127bbf34fb16ad4b77e3eca362f1377895e469f60bf91a0e8cabc2cdd2edf8bff821845ea20ae104f985afc1be631970bcd87efc3f1a08629c6fca024499528df8bb285ffc5f3e086104fc82b845ea20d6106308a57c495e0ac7051d8b45c511224930f6f4a57e6c5e365f051d8bb1c75f2364c9b2fcb45c51123ab1124988ef44dde1f3e9e2fc300418760c0705638219c52c616411ca7892dc3c712f9f98a88ce7a6f3f16890bff83124171a30c099cfc5d942ed22d9e9ecfc34cc14292d9f8600823742ffe3c6f184f829542caa0b8d1977837cc13e61f8b06ad8ac2443de1edf168b828ec158e3d6718f782b7a613f17ff1b1789bbc171a2bee9b8fc2ec4443e08010fae85e4c2ffe1fa31f0f8a4042f0a1f530ffe829642f66326e9f0fc5a242eca17930472826941b4a226f06244887e100217650fae85e4c2ffe16a314b7823941b4a08850fa9825f47b2a0cc10f8c4afbe65de0df304f987e2c2e360d5b15848c7bc7ade0aee98f7ca2745fa521ef8bc985ffc4996286314a449bbe3d1234fb1b318b56a65df08010b448222c13160bd106e8822243e120bc906a0878843e5226609bb7c262c17163b6f86f98202c3f160a8b12654f5be2ffe0bb1044482e2c101629e494b7c5a242eca1793050a8a404124a1f53062485a747505326f8b9085ab244df36f50fa94f1be6b5e246f17974d1be7e5e1f649237c7d9455f2338915d78c81c775d3faf8bff82e342ea2339106e84eebe69f63af895d7c7d942ff2362f1a7d8dd5c625d35af8fb285ffc5e5e2af9115785fe4625e1f8d1bab87b7c4af2341d1957c28ec6a5d22af968b828ec158e2d2f1257c300411ba0a550b2a823d415bd3f2f85fc82eba5e5f1f651b97c5fe417f20bce9d97ccb5c1ab52b2f86218231c158e3ab90b634b4be683a3af89a97cb45c3eca17f914448c4be5ec2336119c88932c125d362f849d8f6e458b13a2f860085d943eca08dd0bff8306414321f3704c78333c139e168105c0827e4539e23cf19dc82fe455f21f0e91e7cb73c15c233b896e7ce92467720c071b8b899da539f086117678310c659e2ace9767c213c142226771b8b85cea559f2eb9051c4cb3e5f8e1f649167c2fe44bed3ccf8bb285ffc13860d25177a4e33e2dea0af517a785f043dfa21fa97a7c3004569e16390bd085902569f08dd1ca785bd415ea16390bea8953e16060bbc9ca7cc83411b9294f8bcd8216c1be6080b0b8d8272c4631264f84498961a749f08010410858842d19224f86f98202c13e6171b04e58d3b44631284f84ce85a32609f0cc505774813e11ca09849fc7c5d945f1f0cc50ff74de3e17b60c3b049d85f6c14760d3b0f738305c14ce27411cc7c2e4c4eda0d9298c7ca0cc1111218f8f848882c1b092e8f8bc5822226d1f0d6d1347cb1dc1afd3a8f9d2c8361416420a589147c331417dd3c8f8bd587eac1be6080b04f987e2c171621b29047c30ec7e1f0c0704338d03a6e1f08dd0fc98364c17260cb313b6820cc4136350f846e834f42dfa0cd9051c4c43e2ffe0d8d154a8803a5c1f17650fff8983e198a0dee9d07c20e419720d789907c7a243eca0ce90fb482722681f09391bd9834e2701f088117e989544486d200f840087d7412ea0d7512bb878d41182353699fbc30ec180e08671f3a8c5b442c925f78fb2831946c1129f7925987d9263ef0cc505db487de198a17ee9f7bc200418022cf70b2087f042eb208810f22836c478852cf7840087904476e08810bb88d27261ef0bc31992483de114216409fbbc78743f860b0c9bbbc7d943ff209c506ca88b14516d23778600823743d82232d041a495de10021f5d0bff83634552a3eb71cc98f04c12e92677864b898dc149d2a778b158c7445611227797f98218a78ef0df31f184b1de100230371bdb822042ee20b3505568306c4d6e0a1a9bdbc36c411aa0dcd11fe8e8c43fd523b785d88207a7b6f1f650632829126b6f1f6504e28f9d2736f080905344a6de3c0e1f07106b486de3f861f389f5bc5ffc1b1a2a95121b49ade1be617f304c58212c66ad22b7985b85ffa796f1f650621827141b2524b78bd082bd2716f17a705de4a2de466e1f64985bc26346b4520b78bcd8216c1be6080b0fc582e2c66ad2b3796768b7ea666f3d37139248cde138a3a4c9e9bc5f1c58c2175c9a9bc24f44a6f171b044d837cc1016098b06258c8c25c6f281d13a08b08a4c6f17ff0bc68c12a546f0c3b06038219c42ca27411bd9824e2486f17ff06c6824d412e9303784f987fcc1be6080b04c58312c66ad3bd7840085a242eca0c1515848356c2eb608db06f98202c3c16098b0ff98592c43a136d78f4487e4c1ada2dc4956bc7d64114532d78bad8236c1be6080b0f058262c3fe6164b10d94c35e10220d9e906bc7ce41af13f5794fe836125eaf098d056b4dd5e2ffe084d0fc687cfa56af08bf19abcf3447dd923578f4487e4c16f60da7101082bb42dda1e5c98abc31945bf12157851d8310c18020c3b060382b1c12720af50b7a85e844c192c5797a88374268af0df304f98bd4270af1e890fb287e4c6b2e0aed0b768ce5c602e095d054a8ec5a672f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55d0ae18c5d44dca16c319a7c8e37a986317ff05918fcd2a8633b3d0bb2590c669f2280936605e0c613e6160b06f98782c2f360a9b3670580c615560d5b159e88e02bfa31f650f7999f429fa32ef10bff5df4619320a9918d659f4615a20c092dc85ef46de422a60ade8c31344c2d6bd1aee8837cc1116179b06e89b38412a221d8aee8c27cc2e366cc111989b382aba317ff32688b98cbe4259d1840087d742ffe0dd104a882d447e4e4ad106f985e6c14c62b650b118236c127a1e0b12c99ab462c966750a568c200413e61f8b33a858b461002168905e88c30416820c4904428f2143f1564d1840085d942ffe1f73060a8ac24509a0d5b046d837cc3c16088b0b2593d461ba2095105a899d466f3e0880a3a8c5d9449266d51060a8ac241ab608db06f98782c1116164b12655b5462f2617ff31508a0243f16164b12be837cc3c16179b046d8c592a2a31f4b04558c01282a308cb06558c012bca331690fb25b9462ffe0b23053c5d9463eca56518bfc85cbacca31f5d0bc985ffc3c8609430bfb8218c2f36085b052d8ac141be6080b0f0585d843f160d6b0f458ee541ae958518bb282c9468a148518bb287e942d3a09a8b028c5d6c101622a2bfc8c5d942ffe0b2305d2859e2ef23080105e88fc5c1ba147918f658edbc13955b91973299642d7231793131a90e42e723179314808a5bc872316130fa95f6462f5634572f205b6467e8e0c4d140e8b3b2ab230c4d18cb59646100216893c2087a349ac208613348878c412620b310fc487cdc12ee17f7050785804687966918b4485d943eca17930bff9d384b2220bc50be287f14104a098f054f82d7c13f22f510570827cc17e6160b04cf837cc2fe61e0b0626822ac2f36162b0b5582a6c173e6ce10ff28310caa220bf913a692504f2223cb705c98307c18260ae306c282824160a176eaa88c7abc4a9245118ba8859e2f22357e10fb2564462eca17ff04fc85d943eca1f5d0bc99c38412c60d630bb18273c167e0bdd06708bd4415c20c6104f982fcc3fe609bf06f985fcc10160c4d0445822ac2f360acb0b1585aac18960c7f3af085b943fca0c4329f087c7c2cb2378f1bae825bcafc30bf91b268a93492820a3b1e5b8241c182e4b60a9f0ce9641b0a0a5904b885d44598209911ab15d7862eca1f650bff8298c1646096f052c822bc18860bf914368cd2c549a0a3b24a08241c182e3cb725b087c7c3e8a3a5911ea85a9411ca0a090fb889314160a17130f775b3863eba24a50bff5d3862eca1f5d0bc985ffc3c86094304fc889dc5ea170e18bb285ffc13f25b60a070c5a242eca17930bff82854134a0da5062487d4c3fda23acadb0dbc845ea16b619a368200296c31f6504ac831944d4a1f13064987ce4528631fca6b0cc544100216892730878c412621f890bfb8283c7aba329d0bbb8d274189a0b8b12b1823da9cc317650bc9941849b420b530bb485d94c4c209f306f98be3c65dd62618bb296184137e0c4d063f8ddbcd982088b06f987e2c5f1e353eac30c5d945f1e7120a430cab442ea23e50a830c5d943eba17930bff8790c12861753043185da42f360a5b06f98782c13e61f8b0f4597d0449961fe506629ca84772a3d30a6d0c5d9483420a9f0bb4926843fca2b091ee88cbba934362a10f6f831346dfe0adea0d0c5d94e14217e50ff285d94198a176f3d5059a864d860a931e5b5ea866dfe62a139505aa86109e0c4d05275ca8615de0c4d0b7758a862f2617ff12499a2841be6088b0bcd8932c2cc6164b12be8270c73a168a18fc58356c43dd70a18bb29ac84131e176923a05fc864c9e2ab4af90caa5c50116f2184f987fcc2c163b1506f98202c3c16179b134a5ac86100216890bb285da4a4420df5062691d041b12099f3890827cc1be6170b04458262c17a2383104445c4861002762105458202c1ad60d75121b888c411017621840082f441ba2239304a882dac11020a0b06a08ba3aa4434221392098902844316890bc991d042f8a1fc5041282e2412a60b9f301087abc4a92175106e8893242cf160218fb285ee4d58209f305f9837cc2fe6088b04c585e6c159616ab0f7582c6c17a20dd10f8482544105e0df919a587d742ffe1fff056c8310cc88234fb24a0828ec549a3cb7060b8304c4d4a0c1f0fb882614133a0a59040187ff43e1a0bf504315ab063eca6cc105458202c17160bf904178cd2c99816cc19a7982002998308010f8482224188634fb322092504549a0a3b1e5b8305c4d4a0c1f05b88eb42be83085b052d8202c3c160b8b0f459a9028e8316891977837cc3f160d5b15849350414b625710f05831243d163448a6a0c5ffc612e0a62aaa0c5a2410b62571040583124171635fca4a0c7b9c17ce17db0f1d85e9c140e340eaf20c5eac3f56086b06f98202c141609f305c585a2cd4831f0925c082222e483099f1c2582e7ac48332ef06f9827cc3f160d5b1584887bc63de1f3eb220cd3ec50d94441949987d92f0833a2f282096402d0830a3b2420c219c1bce351ca820c5a242eca17930bff85f143f8a0877054f8797c16be0d8905c4827e42ed24380a5c0c200417a20dd106a08a3c2870317ff21808267c109a0ae1131b82e7c503a2d17051d8351c1bce176513a08f21c17260d93060993a04dd030cc50bb753a063eca08dd18f49fc043d5e0bf9151b88ddcb9020c1f064982564177a16fd156757206100208dd10c782dc43ee208810fcf827cc11260df305de8222c62c20bd105488b41afe0308012d808307c431e0b710440827cc1be67b0184458a082b60308dd05498324c5f520bbd0bde89fca86031f65167998802ba030c01046e8324c15260bbd057e87dd415421eb4ac80c20042d1217650bff968043c6209310598825dc2fee0a0f1eae827e451122fdca300c5ffc109a3872ad00c5d9444fe0be50bf287f9490016201ae009080614760c3b1eef57006148e0da7140882d74a8031e890fb287e4c4c562d1104b989e1290031765066288bfc3fde3ffea000c5fe4115d3fff8600823745bfe0a550b2a858fc6dfe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16890bb287d742ffe0923063185e6c18b60a5b06f98282c3c1609f30fc5859ac2dd616db043587a2c49960873050a8e93c2bfa09250f9a8312416a2168cba0cc7bcc1ab954198b4487a243eca7fe904e88294416a21f790624879946071401997d283002ffd316890fb282a4413220db90624858541652332cbdf4c2f6c127617db069d87fec14ce69e8b1f4d97a42ffd43e9937398802fbd36de90b44577a616ca2942b6f4c7e2c2f960a2b246483122cbd3175105918e49413860c62b4f4c2374785a2825069c547a63eba0a7d043e82212fdd337390bb257ba6100224c106e88d0843ca22d26b374d5744de4234f8bd74c5d94124a30c1180252ba63eca0bf9151b54ba6ec925788b174c7ffc2dfe09ff06fb8cf2414dd4ce9840087d742f2659a90b8194aa4ad5254c92854949a43c86094306a182d0c619a166f06aa9c5a454c24d6906f987e2ca2920c8b054585fcc10160aeb06b5828342cea1e911f34535a611161e6b0675893042cea0a0d1a7582cd43d222660b8b4c5a242eca09f305f987fcc1be617f30405833ac2f36162b06258d3ac5bd20c490b72835442cf152698b4487d742f266b4904b18358c16c6096f126683554d75209f305f987fcc1be617f304058222c3fd60a1b062585b3450120bed1ba58b3042f6a0aad065487cb2d7531f653ed48e6843f160df30ff59d6a2fb531f65064585fcc103675a986e6832c4115e0a890bfc8f632b3531fff30d497aa42dfe09ff11c6586a63efe0cff13c8831babd535fd11ce693aa6a99227cd13a055aa63ffe1703295495324f95216ff04ff88f2414dd52a98fbf833fc47920c6ebe54d42a4b15278a90b058782c153629c9067f9fca2f1532a613454562a63efe7f28b454dfca4b8520cff14e4542a610de0d7f0f3f88f22fe531f5d0bc9858d488522a612e1494ca41a86166f1e658cb6c3dd62e69140454ca63eca1f5d0bc985ffc53920d6305b1831fc12de24cd059185d44a25209150bfc91f24b79151298bb28dc8c75260a3b064482a242d4e0da70b388e09c155a34f5050d8586c3e3e17f3040587a943f961e2b1130570a62e36089b06f98202c11160c4b2b24510a617e61ff30b0585fcc10161e0b0f75823ac153677c91e65859bc12de29c8bbe4c7d742f260d430f7a51f2614362343216456f2618021e89046e87e4c155a1f2d0b388227419120c7b053d859ec3cf617db051d878ec1a760abb04bd82bec2f4e1fe706d38281c2fce0d5d05c98364c123a1e1d04e4820cc14d20b13066882ef43d4216fd0f1c50b2618360a1b06f985fcc1116084b3c6455326425a27cd127e8d28af19339a105e7563262ffe0ca316ae5232616727f90b864c37cc1016085b26a0503262e36089b30a482a6ade931e8905bd8369cb71157498fb28287410ba35f50b0a829a2d6937e8914e485c6c11360a9b06f98202c3c16088b06258582ca29155498b728ac2416b61f5b2ca4c5fcc1416162b061588982a2932a611c6f585261be6080b0f058222c1896160b2b245d926f89229c8ab24ca024909166498ffd8301c140e17db051d878ec3fce0da705f38911c1ab97c498b8d8226c15360df304058782c11160c4b0b058a02454c2484986e89c126795a09511f935812611ba1f930ba18230c3d7e0c4d199b5de2610c23426abc4def44aba16789841b878dc53c57b8984cf95742b71336f106ae5ae262dea0af5049c834e42f4217c10b205f62611ba0bdb049d8aad42fb60d3b04638299c59da16f5057a8375412060bbca8c4c7c8c11f161898fb282fe418dd7e89a3a88924c54c16e898ff98bd429d137c890fae5da263d120b7b04838321c148e08a706d385d9ca0e209c8a944c2d743c3a2a08a144c2dc495a17c8984f98ec5440720df30ffe8ba62a9131f5d0f658272c1be6080b0b8d8216c4be2093ca844c5e6416e223d4a044c7d943eba17930bff975c412c60d6305b185d8c16a60a0f0b6e82f743de66d91063f8263462a24ff10b4485d942ffe7009053182c8c2ed20ce12f04827cc3fe60df304058222c1896210aaf04c2004d982376f23c88222c191636350fec837cc2fe61f8b06658232c1036780904408796419821f41048482f3412e20bed16605e02610020a0105908d11c113170098bcd8296c1be61e0b04f987e2c3d166430a7f8c7d94138a0c43200094fc28fe3179b052d837cc3c161f8b0f458c4b2a7e308010bb285ffc6c9a274d051d85da4162e6cf104f982fcc3fe60df30bf98202c11161f4b045585e6c159616ab06258298c18460b230457825bcf2221f1f29b8835fc79c624c50b528e9641b0a0b2129f05b3c6100217ff17a89b304115e088b064587a2c1be617f30f058332c155608cb06558296c14c60c230591825bcf2221f1f29b8835fc79c624c50b528ea3aa6e317650fb88361411ca3c6caeb8c5d943eca1f5d0bc985ffcd4e21e4304a185d4c2fee1ef336c887efc131a17a30bcd8296c1be61e0b04f987e2c3d1609f914049d384d9816a718fb2981c410ee1ef336c882e7c9fa2315127185b1c6100216890f46957443c620931047b8242452a222b6a438c924c69f24750a838cb6b43ec960718bff82b6465ea55913bd895ec29f6317ff3bd8c7e34a76157b18bb287d942ffe09c51e139880413f21e8d3b1854ec63eca68b105fc85d942ffe09f912498bd8c456e179b0fcd837cc2fe60adb2b18820042d1217650fb287e4c2ffe09310698827141886364d13a692504f2220a3b05c98f2dc2f6e0da7060b82b8c1826603106c2830cc138608e5041985ccc14e630dab458c20042d1217650bff994c43c620d310b0087adc2df20b23115b85e6c3f360df30bf985f2c145608cb065585d942ea20b390b3c8e4941b6e08e51f1e8db72ca6317650bff827e4bc615931854a888044e12286cb898cb98cde422f512ce8504c680021f64bf18cb3cc3ec95e31bc188bd448ea14e31bc18958c2ec631fbf3118558c62eca176917a89af42f4633983069c568c6180e086719228e53c73055231849282852c46308f705cf9f0c6b6c2) (ReplayFast.packedGroup 6 0x9bf0b5f8267cb6c142a58faf9ac92f94b5f25053b835dc101e1e0f0fbb85d9411ba274106c98224c1526096d05de87edc2f7a1f45188757c96864a67253d9287d7cae4b6b2504df59c961abe4725b59285afaf64b7b893b129ac9612da5fd0a592c91149d5173258fb28b3143ff22e8ca192c20043eba17950fca8327c2d3e0c3f049f87b7419be1e750f35835ac1be6080b06ad8216c56122ad13bc492ba41b5d762586e287d7caba166258bff8328c3c9a09f51d16824742e1972258bbb9ee22a44b1e890ff38585c2fb60d3b0f5387dec49e17425842695e22a84b1f6505fc825644bee1f07044385f6c10761ffb0fd38e53c12717fc58bb2827cc428a0bf2a7e2c78941b2977c59d04991e2af8b08010bb285da472da222304445af162eca17ff04fc85da4d48163c59763828ec46ad7dc5aae288082bb8b0c433f908d3ea9b8b0c01045085fc2ab8b097b05bd87dec2fb60a3b069d87b9c10ce16171a51587161be6080b04f982a2cd9816ec58f4487d943f260c4304e28bf8cf7d24941143688084796e0a3b3b4485c4c182e0a491e9e820cc694609ad11468fd0c2f4d78c5860087d942f4e1fa7043385f6c10760a3b046387a9c3dce16fb0ba38305c796e0b9312239bd2456b60d5d06b282c4c105a0cf50f5a82e8413420a68a6a2c5bac3dd60df30bf98222c17e66cc0aca2c2f6c127617db069d8fe4aa28b093504a88ea446662088caf22c7d742f264f79041e8290c12860d4306678357c2c7e1f7f056e8377418a61e530fdf82b642eca1f650f798b99412da66510b8194e142cde678516f485b943fca32ef06f9827cc3f163a991cd0836c46d2167858bcd8296c1be61e0b04f987e2c3d1639a0a9c2c5d943eca17b905fc96c14190a0c6504ac99c143cfe228f3cc2c20042eca32ef3ec8882dc606e0df316f487e2c1a5616eb0f2d8356c1bca3da518128344c1b160b8b0bf98202c3e1608cb06558206c1236165b05458374417a25f05204294214512a223106da8e0d41101508586f182b3412094085840082d043e315f05963b8d9a41bc61eb118608fd82ce0b0d6d05498d314c8f15b058bb282c7c3e8a32ef06f9827cc3f160ccb069582aac3cb65f4116f485b941bca7ef9040282ec44366319106c582e2c2f160a510bf98202c14160a8b05b585cbca40a4a050bc2825c485114a058400824847e7152058489824b4e80a0b2d0b3a8233444624150ba02c7a243eca1f93317c9bde43dce09e706f382f9c15c617db041d828ec3c760bdb0bdd825ec15f61e070f8385e9c1ace1fe70f0b8291c140e49b91010997e43cca096504e4820cc3f863324b2fcc30043d121f6506ca87c94741e09c9051c88b94194239b6bf7cc200495f2091319ab87dc417162855141e8202c12420a8b1d4852be6431e098505b88fce2c5f3080105d8886cc63220d8b05c585fcc10160a8b37bc82b8c17261e9306b68304c3cfe366918528c30412422d38b7bccdedc82a14f798fae85e4cbcf2096305b185d8c12da1fef25bcc5d94198a0bb119778dedc1112319106f98362c51f217f30492832ac160979798bb287dec1a761617185189db41afe1f1f0fa28b1dabcf371b9158485d6c1016089b14e4957428cf30801393c85a22b4f30a391ff088d5a94f322810ffd5c9e618920d910f9483504a8617c798f4487e4c46ae79b92e005d1e6135e0c6f323cc8d5c5a2d4479a3dc9c4c42e060d930f7382f9c2fb61e3b05ed85e9c140e69b90fb299ee4af7317f9255c59ee69d7251b8a3dcdc5642e060d930f738279c17ce17db041d878ec17b60abb04bd87c1c2f4e0b07050397ce28b7369b9255c5e6e615da175cacdcd2e642ec969b985709c6e29373274124a05c6e69d327130a8dcdc4c42e065ab924a087ebc189a17aea75cccf24e2621703069c92ae4ac725ab98f5f8313410fd4ab984979cae6189a1e2ea95cc7d942d2a0b5d044e85fe417f20bcf1d7c82bd4146a44b98bff85d441646168d0b7587bac1be617f3044582fcc58ad5f39a51c90ce49e731f650bfc82fe4179e4639044587a2c1be61e0b0be58296c167263e8a19cc30042eca0939069c82664c2721f2f064c85904f332175906ac85c7c3cde1ea51bae584e62eca7a3131ec958e43f9e1ea53ccc8dd72ac7377d1046e598e6113a3d42a31cc2f441ba209910f4888b9a94732f5104f982fcc3fe60df30bf98202c1116179b0b158312c1056175b059c9776490716839a2ec85a22907317930bff824e41a7209993bec8d2143ea609c3185c5df6611ba1f9331ec85d0c3e860cc30be987f4c3cde54190f9758f6611ba49413be882f3abbb316890fb282ce42ff20bf905e7917662ea27f9112708d58ad3b31f65046e87e4c3ec608e3067190b6483320a7f262c97d643de62d650f7382f9c2fb61e3b05ed8281cff3217f9065750b66195e08010bb28ae24feb216e506f287f9456127ee90bad8236c10161e0b0ff98592c5ea24f50bfacd2564beb30c6d0fb287bcc3eda0d6d06df82dfc15c236ff35acc5d942e0629c90f4985c6c15362a990f73837cc3c161f450bed8262c2c16089f05ed8261c7ded4959a32c9fa62e2b3249317a898a82c2b3171b044d82a6c1be6080b0f058222c1896160b202c5196618021f650f798264c18861ee705f385f6c3c760bdb050385b1cd7114c598bb285b941bca1fe515849fba42eb608db04058782c3fe6164b202ccbd4449957f99a0cc829fc195e79992dcc8ac242eb6352b3dccc202cdd115b99a71885c0ca7314b99867082b145acd53998600824e41a720999064c859042eb20d59044f835bc2ea24c30bcccc28ac2c560df30bf98222c17e62f51366050666189a7e9986df95e2415c24e99a0648a722ed330c01046e829542caa17df0f1f87b7cb7a20adeb94cc5a242eca1f650fae85e4c2ffe0d951246836e42d4a2e7506ae82b0c1866089d1ed687e5c125a79190fa98356c16b6175b046d8d4ac1be617f304058782c111617ab0bcd85aac12b61ff30b258285418c6092504fe8244c18926b6113de89132f233))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8706d38eb9c16ba1e6f044e912e2ff1b0c1d302457e363eca095d04ca87972ef1b1ea72bc6c5f6c17b634faa3c6d8e34eb1a3196adc6d66342ec96b8d85ed85e9c57f5738d84c59c3241715638d8fb28a81c132a5d8d91ab9b63614760c3b1a7d5d6362d2a3596aac6c7e4c1b4e0c1729448a042b31b176934c6ca224e261498d869290382e31b59310fb2546363eca17f90b5b50636182e0a3b274657a362ffe0b8d33c453a36187634fb2d1855a36100233a50fae51a362ffe1751059191fc418c54a8d840085a24be1a1f010b18878c412621789063b85fdc141e17772246c25b4bfa23c691a2a5a2363d4e0da73846c5f6c147617a70ff39fc361bce22e2af86dc45414760b7b067d8211c148e09c70fe38309c1b4e0c17048b82c5ca26a1ee705f385f6c3c760bdb0bdd82d1c144e0b270bd38281c856a1703270685c5c14ee0d7704078783c912a1f76a706c2b648c1a0dc50b2b9b2d28c1b16890fb285e4c964a7df50be28209414ae0c9f0f2f82d7c133e29c90b8d87c6c15360df30bf98782c11161e6b0b158582c51a22cf30bb285ffc13f2176906e89afd4aa2249b92b7a89e4c105d6bf5840082e7c43b2096d06aa834842ce97df58bb285ffceb6a47b526ba8337c2d7e09f90bb285ffc19460ad10bb4907d43c9961f58559886b283eb0df53fba85ebc937256f513c9878baadeb0c010f4487d943f260b4d2bda820cc3c3a0d5d05ce82724770a0d95063293714b1ea0b591aa6828e42d821640ac7ac2374177a2147187b5c3d63eba093d0f4188aac2e357f758ba89ddd410c2713510b25ddd62d121f930fff8b39c1ba2089d0445835741be67de90f0e8346c1312083304d9826729aeb17650fae85e4c2ffe0c830f819c5d42c7a096322ca5c5d62eca1f5d0bc985ffc19460ad104fc901d4187a0d4305a18794c15c217690f2685d94c8ea166f33c28cb6c2ea22de905da85b943fca3c771977591d62f7258750b975e1d6b26a5b04ac3ac7d944f260b4d2c9a95ed47fe65b04a03ac20043eba0ae1274c85e543f2a3fbaabdadc1542e463ce2a3dac20042d1217010488820dc3c6e08d731daca7242e360df304459b6d62eca7d550bff5d6d6100216890fb282be417f217f91d7c93ad42e020911041b878dc752229c914c88222a9d6b4131040085d943eba52b50fca821541b5e4ab5857085da465b552b58b9788f24179d42b5b3c4952d41b8a6cb58b4f87d7c932a0d9eaa5ac5d942ffe5f3504fc99cd2b16b16890bcd8216c1be6080b0fc582e2c926a0c48af9ac29dc1aee080f0f0796c543eed67358fae9acd42c7a5724ad9ad58e4115d6b35840087d74da6a17950fca8327c19be0ae11fdd5b4d6bfa279353a70914d412da65d4a29ac2b84133d7935b49a964d612da16beb49ac25b4f71149358b5882422e26b56390f17544d63f264f1534ea8367c11ae0cdf04df85afc133e5945117185e9c3f4e0c670bed820ec3c761ffb0f238789c2e8e17270b1399954169a45d5041982b443d1217650fb287e4c2ffe09f932ea85c0c1b260b930549822cc3e660cb306ae82e7413923af906ca82d94fbaa23773312878bafbab0c01049c834e41ab2164106e08d622cbab5b613912517562e260d9306c19c152d3ab08010fae87e4c9eaa17950fca8215418aa0d57064f85a7c187e093f0f6e85f7412da54d5041985c4c1b3a0d9304c9835742e060ae304f68fbcc14e954d5861985d942ffe09f9057085da42cea2cfb0f35878741be60d5d0b758356c54d54f55840085a242eca17ff2eaa82444106e1e3733c48a7242e360df304459f55613f23a90aeaac5d94f0aa0dc50f2f82d7c12da5fd10b818a7241b26171b054d82a4c1be61e0b060f8222c1316160b0fa28a344d7896655860087e4cc8aa083315ad85f8c143a244710238264c3f061ead0516878b43c1a0bc10fea591562e2638753bca5e156a72a1703215292654d6497055860085c4c1b3a0bad0fd682e842d696f958f44977a4139177958b898367413260d5d37a487f344dea0bad05f885ad2a72b17650fae85e4c2ffe0d9305c985c4c15260ae334ca9165616c6176304fc9df92d32b4e9524cac5d943eca17ff06af8d6cc13f20bf919e4826ba9d2b16890f4485d943f2617ff0419822cc1aba0b9d04e483724d64a4895058f82fbc12da0bb10fa2827e415c2176918c88cbbc16a23658a44ac5d942ffe29c9054d8782c2c1628d104fc970a29e2b1717053b835dc101e1e0f258a87ddab62b1765348a85ffa962b17650bff825b4fa2a1703348a5f4562eca17ff06c982a4c3f6e1f4505db82ec4922a29c9348ac27e4af114915ba7282a6ae22b17650bff830ec180e086706f3827e4100217650fae82374f54a170306c982e4c11260a93057182ef42f7a16fd240a85e5418aa0cdf050f823bc168a0ae10bb48aff2d02b0bb111fe520562eca1f5d0bc99ef9416c6176305a9878dc137e77e58ff782b842ed2096d25bc5ef962d1217650bc99eb942ea60837062985afc163e0bef05a282b842ed2096d05d88222465de0d8b05c5837cc2fe6080b04f9837ac1036091b05458ddbc1a9a09cd05e885f247f297ae58bb2993942e2e0a770fbb87edc176e29c905a282a6c12da0bb13a72c782c7d062536b272c5a242eca17933ab28a7242e360c9b054d837cc14161e0b0445822ac3fd617eb0b0583534c6ca0bc50fe28307c2ede0b4505d882c12c6cb4d65063a87ed451a23e030bcb5359653c25c28bab2c5d942ffe0ca306cf8235c133e1e1f05778d28c168a1fe70bed8209cfd4a0ad9399282ec4bd4a176916ae85a24a8ca09f30ff9837cc1016088b0fa5822ac18960dd105a89eba4189154658400830048f4a0df304458262c1ba20bd1103c824242ea20b510f10979444cc20a390f2099e9619421640a3d2c20042d1217650fae85ffc3ffe1f8b0fb585bac1a36171b3be4824f42c461dfd064687c34706a0b5104ce822041892379f06d282494fdd17ea5843097a963eca17ff06518ba34e64a17f9395c87932f54b67893e5282b8419be) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7b0fbd85f6c10760a3b069d87b9c1b0e1687043392ba42c2e096d3e3e82a3c3e8a5edd30bec35b42c9e1f710f848262c1b160b8b06f985fcc10161f8b05558356c19561fab11ea8ac24d722088ebe3ec300412b20a050622822846311547d8bdc82b845d91447d8f448b9d46bea09c9048e89c32e0fb1e890fc98234c16ca0a491dfa87874c3e94fbd86008d2f43de23584b3dec25b4c87947bd8bb28c544c37a16e506f287f94182a2b093f748356c11b60df30f058262c2c962ff90570837442d12096d0f84822243e523850b0dec7d94bfba09c517fc9bcf418da0d6d0b2785d9452ca0df5057085da42d1217930bff858d412ea26f10f35825ac1ad6211506f985fcc1016092306ad87c2c19560a8b0fa982f441a66503cbf9ec7d14151d5f3d85268b8dade7b17650bb482b84608a096d1a4585d943eca17930bff921842e1e763d054783194bc7a164f1a84858d412ea26f10f35835ac422a0df304058248c1b561fab1c03821947b3d5e3d8fb29e0f49f8a643cbb1ec5d942f2617ff241e990f411ca4c3d06f987e2c15561e5b2aa08261414c60db30489530f62ffe179b1bf28598ac87b683d0447510f610ce7f0cbc1ec311ce11a0a46b41ec2ec4e5b9483d8b1a87dc47211503d85198364417921f05044757f763eca17ff0b34834543e2a0c950b4a8808412f60d7b05bd85dec109a0ae10bed820ec14761e3b0ffd8341c110e0c3b0433825b44c6e0c4f0bb289d04691646dd0687958e442c95edd86c982e4c45c60c1313b68982c2c9d46dda56e85c3c4ee23e07044752b76c5ba0d0eb96ec22244c0e0904b16ec223c1762088918c882e2c14a2080b042d9d1b2c9bb08890f84836c45f3158dd840085a243c6209312300543765ea20d610630827cc4cc20df306a885c2c11160d911ab151d763eca1f930fff955743de60af3047982fdc2e9e165f0bbf8347c157e418d0419555763ffe0def05db8323c13de1f6f05b782bbc3eda615d9bc78d3ea82bb1fff06f79d97415dd6e5da5e6821fa9cbb3cbd06245d976176e17ef06778323c3eca6b9d0f7987db47cfa1e890fc98d934549a0a3b1ad985a9c1b4e0c173e3c911e490ba0aed0b768357290bb17cf0fb297e742c2a24c50f8982dbabf3b1e890fb287e4c516e1673041982dbc15260a651f7d5ae763eca09950fb68f9f43ede09ef10105f6762cee0d8f0f4f85e7c189a1f6d3696596763eba17ff06918980418c60bfd38cec7ef41279519d97f887feac33b17ff05c691a72fd3b17ab0fd5837cc101609f305c599a765ea257c4a34edd8742d1217650fff9bc741be61f4b045585eacf6022f5106b087fcc1816080b05058312c2eb61f2b158482854174a1ea506248c0941bde16b11fd95bc762d1217650bc985ffc3ffe09f30fc5834ac2e360d5b3f368ac241916168b0f459fba42fe60a0b0f0582e943d4a17a50655821ac14b60c49181287d4c1bde3a250b588a8f414663da106315d8763d1217650fb287ffc14de4ae9051d82dec3df60c87059787c94498a7be904e4837bc13664941059495fb42dca2b093f748356c2eb60df304058262c3fe62f5135e2987b418da7910abf6c7d742f2617ff2eb6832148dda0df30445822ac2f3661ed17a88358418c21ff313308202c2d62175b28f487d4ce1ea515104fe828cc18c561ed8fc98cbbc1ba20c6d05288f2dc2e260c730539979b28ddb16890fae85e4c2ffe09f30fc587dac2dd6171b06ad8bd4418921f530b589ddb481da0c6304fe824f4a3d20cab0bf98322c1b162fe4a076c296cb16a1e0b05b887a2c95a1776d8fae85ffc15461fbd04e19c3d48f4a1ef50efe87dc4706a09091a4892b42badb17650fff8347cff8a791117a8831b465de3c8f06f9828541b560864a8b6c5eac68ae3c8ea0b6cda6414297e6d97a897ba2bcdb1f79047c829a419720d59069c820243ff617db0bdd5a9b6e84a17fea536c7a245fc64ae904e4828ec10a2170705dc5b1b61b86167d12345d1b62ffe0a6306118300490da08f90fc88eeca90db0c010bff8598c14c60ac3061182ee411f216c133d25deb666c23cd10bb285e4c2ffe294f2d668598c14c631810f119d6b46b020d332a448df44142975ad8bc987d4cc0a2352ca2d6c7a243eca1f9306ca8799412ca09c9041982c747c457ead8fff90ab42f7d6eada35685ffa9d5b17650bff87e342ed27158a356c7e3490e17aad846e8e53c2dea0af5049c837544a9d62ad84918c7d2855b1f653c568dc1c138a7d890fb287ffc1886222736165e2b63fce0c170bed828ec118e0c3b04338acda815b08010b44826c42d620881062485e6454f21e0506ec5ecb63d120da90ff85acb6ba5a532d38165ccb6192a63c4a996c595c18ee169f18a89b4b2ba5b1e8f38165b4b63eca702d06af87bcc2eca1f65062182714fb122ec7051d8369cd85a169505fc82d74e8f2089d0bb49f0b45ea20bf30ff985fcc10161eeb047587bd4c45b17ff05c68da02f85b17ff05c68b39ad85b4fcd046385b1c3d8e17db0f1d834ec2f4e0be70b038ba32e05b402d0fb285a5470ad402dafe68c05c632d5fcd8fb287a5470ad4fcd86009ae342dea0af50bed82f543ff628170b2052f363eca08dd0fc987ffc14861f43066185f4c3fa60c370ffb8233c12be0a3f05ff82cf4117a0cd30f6987bfc62a256cd04ca832542d2a215711ab55b365cca6ccd3e669fe34a5995acd8bd58893c3f554acd8bff82e34cdd152cd8bb28310c2ed258ccbe66c5d9416e6598cb666c5c0ce9994ccd8b368a3b2e99b17650bb487d942e9a1ef32c66d4334e19968cd8bff82e34b37170cdbea698d32a19b0c010bff82f6c3fb60c3b0bed820ec147608c70ba38a71c171a0af5051a87ad4134217a1342658d361802794d0b205f53617aa16f536a6c331c2d8e083b0f1d8239c17ce2f06bca6c7a242ffe5c4d046382b1c2d8e17db051d878ec16760ca705738369c538e0be705ae8364c3f3a0b8d0b49821a43f5217590fd0828d4d0995c4d860085ffc15ea0a3504d085e84171a684d051d8971ad09b) (ReplayFast.packedGroup 6 0x2a433969c5a9481c552d391838ad5ac5a775831b6b50b4e9d1277acbe69c219c1bce34a311835334ea4620c48ba69c5d943fca3bd6b269c7a243eca768924a0829241b262cad21b183652c1a708010b44826d45ff273532ba98244494455753840085a24e48652e8bda9dd60c152633072e0052d4e2f725262b9a9c7d742f261e4304a18350c106e17f7056e8377415c25a532392964d42e0679930bb299e1480462de92f6187f94606e57c5197782e2c1be6080b0fc582a2c73415a538fb28dc8cf326593531c9828ec2f725fd10ff0891143dc20cbb05bd8241c2e0e084705238259c182e08b90b8182f6c3fb6093b1bc7891242fb6083b069d87fec3dce17fb05338dc3c1b2a5583383e911f2c72779930bdc9120c99d15d939a428db0adb271ffb050385f6c3c7617a705f38ac4af3274fe30b375664e3cda1e7f057b9998ae32716890bc985f143f8a0825052b821dc131e0a9f0f2f9624c133e17ff0426914d4e5254a93a54687e7ae52717650bb4825b4bfa229c90b8d82a6c1be61e0b04458262c2c166e8135205624efc266d9127e89024c173d5093b4899bb147e6540938f4485d943eca1f930bb49e664aa220c4325748a9344e9a49411e5b828ec172616a706d38305cd226768905248b2b41b2a1673041988bd4dd8a082eb489c7e4c562617e314959e312c2271ecb30e28272afc2708612709977143f3d4e138bb28d3ec6f1e2ab5060f8304c2ed21f710fa2859b4431d52138fb282a4c18ca28b5051d8291c1b4e0c171eea9da22c82708dd1a518224c3fce0bbd0bed82bf43d4e1f7504d682d72ffc71e8905248c4ccde914fe3856c9c98aefc70c4d310055f8e3eba1edd1a1351f8e2d1217930bff970c4164617510515858ac12560df30bf98782c1116179b042582d6c13d6356306318264417ea09c306248884cc45941e38561836e2fdc717930bff85f2c3f96082b0615837cc2fe6080b050585e6c2c56089b0fad8318ccb3a3794be71c212cb2920a4ab671d18e4d07274e397a882ce46d4a1ff2a271c37d4d65978e38fc58312c1be6080b044587fcc5ea24638a071c5a243f1624891ea15bd8e109a6662a7b1dbab45c32171b044d82a6c1be6080b0f058222c1896160b361858d8ef3061f8ea1b1c25947b5a3d3caeb1c262c4b46738ca6b1c789c124e0d270bed820ec14761fe704f38911c56b571638b898b0cc1b26213d05935f98e10021689248a87c2412e20b711fe95998e2eca17ff04fc94ba2b4c717650bff827e4d691726397329498e2eca1f650bff87ffcfc46166904ca83454e74616ff04ff85f5c1bee09f904269ad243ffe0ae139c1831b43cda167f25d191e8c1a3e544321c151e8e12b20a932bc485c0c9c854ba3b1c185d92e7471f650b748808411d2097b06bd82dec2fb6083b051d87b9c1b0e1687043392ba44e8208613e3e9da8cfd4541a386b695712fd4717650bff827e4109a6aa2bb51c20042d121e31049885fdc141e6242b551d7c8c18da0d6d0b2e85d94c2465e452c519ad24163e1e7f0fb887d143e122d991bb75628e2eca1f5d0bc98258c1ac60b630f8f87d146d1d5f2393e0957141b260ae30609825b492461f5d0bc99848cca46083d056e837743ca61e7f33289e1d4606e57c51bb787efaca471f5d0bc99248cfb060b633cbc5248e2eca1f45066282dbac2471e371e668dea2fc4708010b4487d942ffe6f830f799c88c122208370f1b9a88e109a4a23b1da99e22e44717650fae85e4c2ffe54c3041e8790c12860d430bfb82b741bba0c530f29827e4109a5935332885c0c9f8540238bb2830545012238916f453f0e2eca0c09057085da4ab8632ef06f9827cc9b860d6d0f3f95f146ede1fbf3cc283214f0e94dc3af61824b4cb8555c3914785d92cb8732ef06f9827cce38657c51bb79e612e3870c850fb88e5b46ede5b050fdf57b0e3cfe688d2ae297c3416ba175d1b6b97914113a09ed2912935143e1a0a8d28a2837241b6a0b51133087a44711154c38bb287d742f2617ff2d218258c1ac60b630bb18283c17ba09f90426825b42eca0ae10bb48fe3c6d1e32ef2fe8837cc2e061f8b066582aac18367e430f8f92be4134a2cc106e49c50c1afe688d2ae297c34a44a36d6b8a1c7dc4155a23d5059a82962fc870959272182a4c4d1d4e4386c987b9c2fb60a8704c3828147b6d5a43840085a24b88672438f18824c4c487096d2121cd15478d258dcae21c5d94b70617fea621d24543d622982aa21c5c6c11360a9b06f98202c3c16170b04458262c1896160b36da92e0c17a16f838bb285ffc3ffe16ff04ff85f5c1bee5b8384fc82134a5d14b83903c919e2e70717653ec198e0e3fca71b8a1c1ca724af117d8399778b1a4d4d96d838bb28331443657583849692a32ab071f5d0b97822bc12797983840085d943eca1f5d0bff87ffc1bd20be90bf482064112e0a970b9b822dc3d1e0b8f04a782d3c3e9e08cf0b6787b3c3c0209dd0fee87bcc8f7a170304e2827e4608a5302a241c23b4be7a0c010fc98dc8c3fc20a3b1d498f9f4549a274d04238229c1b4e0a8906448f6d49f7a164115ba833c411a66f94a981c5d942ffe0ad1042685da4a8fa170f3bbe9140c15c27902a281cd22c2ec979038fb29eff418ca5ffd2101831b4fc061e25321e5f80e18021f6506ca8922c188e0a470bed828ec17b60a8704c392ba4140a16c1107b8a7da84070c010fb28de3cfbfa0d95145b8922c188e0a470b6085f6c1476164105438261cf8fa0df13ffec281453ed5ffd847696ff46f1e0d93122287c4c528634bcbdfed4ff4151d5bfd8f7385f6c17b6244524a054ff61a1e4f7d2efe9f7f63c4a67bcaefec7a243eca1f930bff8328cd5fa0a3b05bd8291c184e0c17048b970041b2a09650f32820cc13920d1d06e489b141be608ab1741882443c996afd8b4487a243eca086706f38364c1826096d2f6e87f9c2c2e17db069d8311c3ef60d950b5287994431e098504e4825c42d560dc90bf98ce4a9efb0c6d30be5ddf62eca1f65068a85ba4404208e90570825ec1af6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc19050c858643c320c970f9b8333c2d020b810f9e82af4aed61e8d21f58793cc8367c310b81828e43ff6080706038281ccc9217db041d828ec3c760c1d050e858742f76097b057d8261c3fce08bb058385e1c3cce167b05f3820cc1392082305c994dac6bea0c2d0552826e418a208310be882a2410125748b20ddf0c42eca1703051c87fec100e16070bed820ec1a760b4704a387b1c15a2666304279aa84189a0c350f5a833d410c21769262c9c8aca7e543eb8ba6937ac2e265f6b3e18537aef8621e890fb287e4c2ffe0ca30b81828e43ff6080706038281c2fb6083b051d878ec12f61f070fc38359c3fce0bbb047d8291c1b4e167b05f3820cc1b260b93065982a4c11660d951dfa8357413920b6506d687c8c481a3ae70be887f441a520c89053857dae2e060d9305f38b5f41471576badb58213c559e1703359256dae18862aceb5b5c7e349ec54b6b8fb2831946311536b8fb287c4c2cca0a44beb5c26b4186a1f74b6b5d834c5112456abab5c31f43da9556ba6668b862cad726910f84515ae100216890568946cc84d61e11048883444106e67890b818d58c11161e8b06f98782c1ab60a5b158498804189a0ad7379598fa41b2d426b840085a242eca17ff2315878c4126217f70bb4904acc4020c430626823dcde561eb70ba882c8caa921765055b881543d1217650fb285ffc19467f2b20559fb8c10c2274d1f3e8a9346c9a0a3b065d8241c2e0e0847045385a9c1b4e09670bb38305c162e08b93e55878942c2a1f250452922ac498a09c9143d87a942f3a1f1d0bdb9b64c3e260939156b835caf9571f6506ca87a243eca1f93223e8234ce0fa0a6504e499a8445e948ab8bb2828542f560df31e08502ae59225430bf95d3ec410c26c70b795c30043d121f932a4589d346c9a4941051d8f2dc17260c1734899d5cced1230a30b89829242f4e08331e9e85f6c451a09ad0ffd8791c118e0cf5069c85f041869412b8bb282b1419c2543104c5837cc2e362e192eb1518ae2eca522b0bf287f94ab86722bb95985d92a45717652b2591d2ce99673cb0bb49f0c43eba17ff23198bd4413e60bf30ff98582c1be617f304058782c164617510bcd87bac11d6175b054d87bd456120c8d0631877f4e33973cb8bb287d742f2617ff0bb493164c2b24ead2b65978cc5ea209f305f987fcc1be617f3040585e6c2c56082b0bad892e416723da120999c3d2ad971f5d0bff8222c3d160df30f0585f2c14b60b39125c8f684e1ea0c6305fe8270c6a8974cb8b4485d943eba17930f218250c168640233100831343f7e17513c719e6642cf27f910b72831241322468ca3a5c5d943eba179334a58250c1686402306709012c3f7e5e33044587a2c1be61e0b05158296c5bd216e522885a52e483236a71d5385d94182a09e506b490b4c48462e18a725c2c8c2ea27ce2ab25dca2c2cde6201062183134a916364d13a6828ec92820c171e5b82e4cd2267573376285cbaa89746393c719844c11160a8b06f98202c13e60aab05c598a2a8097176536c883134503a428b2e00895e459da1e7f051d87d1c908228b505718304cba020b1f0fb8859b4416e2de90b72837942cda32ef181b87c24431e0df306c582e2c2f161f8b069582aac2fe6080b050582014614a0cab05458372c815a779104425ca2e2eca1769358558a2e815a0908a145c3134503a3e1d2e008b3b4147653b2aa45c7a243eca1f931a7d9771417b61fdb061d890cc556a17db041d828eced120c470f5382a9c182e0a49165688bd444216b0bbdf9821845ea26d9104f982fcc3fe60df30bf98202c1116098b0bcd858ac3db60c4b041585d6c2e722b09204485c0cdc16717311635b82ec402274d1b268f9f488f20a3b0f5d85c1c190e0c1731059e314d6e5620bbab987ebc10de166d05e79802c2fb617a7240582e4c17ce1e3b0503920e29017276d0b57895b4155d600b860087fec3c8e08c7069c824e419320a990b20830d46b8d7bf3be1885c0cc0e60df5262c98fcaa7e7166d32e958fce8c7278e31a958222c15161e8b06f98202c3c1609f30b6d82e2c14b65f72a4f9c291c114e0da71b199da24113a0d9d06e49cb4c498976f38f4487d943eba17930bff82dec120e0c87052385a9c1b4e1767060b8245cb8027fe31ba98272418c644410f32827f412460d5d06ca9c3d43ea609ed0f12891e2bee7620138b990dcc486634fb1b269e31414760c1735b9db64c5626216505f3878ecc7b14373a4b99d5cc69f6334b3ed9834baeae7364d152689d34147616a706d38305cc9a54973bed9821bae2e716890fb285e4c3f2617ff2ee2957146c9a4479051d8304c15261713065d8241c2e0e084704b38305c10660c330fa98248c18c631f50561831246d8e0dc93b4482f3c117224c504529c1f2c0e708010bb2976cc2dca0de515849fba42eb608db06e88202c3c160b5104a887fccd5a153b386f392104c82628b4bed9c59b4af895db3b1008313495721faf1a938d3ecc88251b9223c828ec17260c172849546ce2eca08d70bbb85afc2ed25ab305629dace19c256b39b538ea9c674e2b092cdc56ace2eca42b30ff29cace3e8a0cc53159d1d7482b942b38fae85ffcfc66364d1f3e8a9344e9a0a3b04838309c1b4e0c172e0098b4ccbaa08bf0b8196324aa664633059185d445ea209f305f987fcc1be617f3040585e6c3dd608eb0bad87bd456120c8d063185cd4d06555338bd7925041b264b6111839ef4c5ea209f306f98262c5ad9413385fe9764afc6708612419578ce17a20dd1126087a4413221e511330518ce3eba17ff1fd782c8c2ea20dd1044587a2c1be61e0b0be5828ac1ab60a5b059c9b94456120bfd06319a0ce3f7a70f4a419c7a249ba647d33ac19a234503a175d05ae89d04123a0b9d2ae2827228fa708bf3de9c8c1c65de303706f999a74a7a70b8b040582a2c1ba20b5104a892b429ba71f3f23a885c0cf3a565d3981b8ddbccd3979d3a31c9e38c11160a8b06f98202c171652d33ac19ed4cab8a688d05ae8787c6dae089d06ce948941b92) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d67916787d929acf348d10a35d59e11ba30a3044987f9c177a17db05f182bf411fa08c705e387c9c3d4e1f750686826b43e3a1e5cab33c7e4c11661f3305865e99e90820b93051d87b9c190e17670bed85eec144e0b2705a69019ce8cf09d70b368c0dc2eca17692c33d419cfb6568678f529ce4452023f50a833c5ffc171a7846a033c5d943eca17ff056c85da4171a5da70b6b918ccab1a0b97068a85a54576625f70b89836749b8a1facaed3c5a242eca1f650bc98d4ac8c7278e3262c9cf2c1916168b05cb9e11c2fe60a0b05fc82b6c10d625f7062b87e5c799e0bb10fa9824241b4a097126695ca9e3eca1f930fff9929c3de60af304798597c10666d8d060b5929e3d1217650fc99e51cfe8e66c70612828942c4a169f0ba485b4c1ba655270f46831342c9a179f30239cf2c2ed209af206394c9e69f609e10fed820ec2d76088705b39d49e11a22bb2aa93c5d943eca08dd0bff8328c15b230d706218d3ec13c20bdb0fed824ec556a17690bed820ec1a761ffb06838231c3d4e1ee70b5d85fec110e0b67053382e4cab8e602705498224c177a0afd1eb3826b43e460b5d0b4a8ccb46a1d60278fb28217c2cda3037334e8262c1be61f6b26e39df24c78e169505fc82d74135e089d1f9858f1e11ba348718b085bf43d720c2ea6e3c5ffc3f1a53f2aae3c7d9411ba17ff0ff182ef42c060d0304818f59c13aa082d0bcf85d743f1a169539e582de4135d66c7856c9331a8d8f202111ab87dec14760d3b04338a2d49082161705718ef6cd02a08eea663c5d942ed244c73263d76348a8d44c78f4683134aa8e40472bf19031c8c6626bd0fd75031e98b24f38bfa3c20042eca1f5d0bf4820643d1e176906218d3ecbb8a0bdb061d824ec2c9e17db051d834ec2cda1ee7060b8299cbdb9554790109b63416f5454792ac8d3eaf28f1fff05a78597c3fbe17650fff977142cfe17690b36837bc176276478bff82e34b08d66478bb285da4d1997a47861d89c24edf56a479b6a87b9a948f1f7b1f3e834ec2c2e3706a123c23743f2617a70ff38aa1a988f1fff0b3585bac1a361f3517ca5e11e908e098aac23ccbbc1112484786f994f4ae08f1f65064a9f712c08f6b6b0bff5011e2eca1f5d0bc985ffcf1f6163d0f1e8258c1ac60b630bb18354c3c6e0a0f0b6e82f742ca66cfb04df85da4171a7987063f83134640e26eebcc3c5ffc1bea428706219bcacf1c6799904b785d4416466ce30bb285ffc11160a8b0f45837cc10161e0b0be58266c14b61e83377d50a1e2eca0ac5067097fec12de78e326a2918e411160c8b054585a2c1be617f304058282c13e60aab0b358346c1296081b05c5821acbc1208010b449341cdc0e095105a88220418920ab10b6a82fb417994d07840085a242eca08e50ba69f6cc1afe52130f8f94224134a0881062487a441b622f4ab703d481c2e9a1fff3ed9835fca4261f1f06c29422412e21f3514275481e100216890bb285ffc15461ea3050a85d34fb660d7f290987c7c1b0a508904b88220418921e910b6a87f2471115ffbaf198222c19161e8b06f985fcc3c1609f30be5828ac12960a5b0bff85d44164608010bb285ffcfbd20b3904c8859e4b86208e50b728366414c60c63044087b6415622ecd0bfa820a2ddf70a630b7288982edf708dd0fc982f6c12762ab50bed834ec19261f130f738299c177a228d0419573ee9c9617feb67dc5ffc109a17650bb4993ee15c24f78a27dc7dc4431d78fb840085d943eba17ff26bd9deec172a17950fca821541aae1e770bc78327c187e1edd0bee827e486f677e3066f897f415c2207aa1bdc5d942ffe16df0fc68b36a9af708010bb287d742ffe0de90bf487fa4112e17370b4782e3c3e9e636304fc9a1eabcf716890bc985ffc2ea20b232e18828ac2c56092b06f985fcc3c16088b0bcd8212c16b609eb14048ac2413a20c6304c88270c17ea321306245a1ee188662010f4683134189e6f2b0b8785d44dca22a7723f15deee2eca17ff04fc9eeea8f770ccf3cc95eeee180208dd0bff9c64c89360a550b2a879541b7a0b5704bb858fc3d0217810b9e832f483761e8d2e00828ec158e0d8d1eb382b7a83777c310b8199aecb8020a3b056387dd4c6b566bb8bb282b44a6b61edf2d3193d8c15be0c090bb493164f1c661592dad8377cac76733b2d9d8218419ea08c7056385b1c3d8e17db051d878ec1a760ae705f38581c1b2609390b1785a4c108a24c4ad9dc5d94a7e60cc506775ccee2eca1f5d0bc987e4c2ffe09b304699d8ec10c246391a9594fcc19161e8b0fa987b942fe61e0b04e182b6c14b60c631b79827f47955763bb6a6833d2ac7766db04d99bf6c10c22f51067a827cc3fe608c7056385b1c3d8e0df3040585f6c14761e3b069d85e6c19b6175b05fd82f9c2c0e0d93049c858bc3e2676f3066c5bf6e2eca1f5d0bc985ffc8c72352b04458322c2d161e8b0fa9858bc1be617f305058782c138617cb056d821ac14b60c63059c98fa413fa0baf387a9dbcc10fa0a3b06f38364c3e26161f24919263419dd66db8f4487d943f2617ff06519358c79fa08330ff38205c182e17db041d828ec118e1ee704438361c16ce16e70b43833d41b261f23043085a4c8c720a052b6582ebc12b20c6514fb92dac175208f8adaddc58c2e9a17650bb490d6aa6b70c4d31add998c15bd435b8fb2837d4b4c64c59056f9e38c9f360861231c8d4ac11160c8b0b4587a2c2c5e0df30bf98282c3c1617cb0b6d82b6c10d60a5b059c98fa4175e7c5b0b0f82a4c18ca3cb71a3289312f8b716890bb285e4c2ffe1f4524f9828ec1bce0d9305c98304c15c60cef20708f33c124a1f53315683122df3709711ba253e6e2d121e890fb287e4c2ffe0ca3067a8231c198e0ac70b6387b1c2fb6083b051d878ec1a760abb04bd82fec3e0e0d670ff3837ec160e0a4705f38581c3e46083306c982e4c1a7209390459832cc15261f330f4c8efd41b2a161f066c927cc139209793ff4837cc1b92088b062482d446ac5449b860087a2411ba1f930bff8328cdad6) (ReplayFast.packedGroup 6 0x202111ab87dec14760d3b04338379c2c2e53cea5e7c5ffc109a64faa9e7c20042ffe27c1252389d04887a0ae304309931c1b260c1313b69073cc6c67acf0b808235c109a6122a0e7c5a242f2617c50fe28267c3f3e0c1f04b69248c89f57acfb1b185d942f2617ff24919053c19be7cd30f0f82bbc117e17770b5f9fa743ee239271d9782ec4e9a63037105b8b5b413160d8b05c5837cc2fe6080b0fc58332c15560c1b0465832ac10360adb05459d53cfa9e68671b8f5f53e2ffe09a306d18f87c52dd754f8b4485d948156450f1eb792814614a08e50554947a4c5a24150a0a7c20043eba17ff04b6821348c9e17950fca8caea8c9f76a32f22961dcb4c56a4f8bb287d943eba17ff3027834dc141e1e0f0b6e82f74137e607704fc85da4138a64c721f48e05c18fe504fb0ac9a55ac09f17650bff827e4bf1f0c010f44907dc2c6217310f98822c41192080f0540835243eee7d8f31c7c5d94158a4876bec7c7d94138a0c43242082e4c14761ee704f382f9c120e0c8704e387f1c2d4e0da70bb38305c2fb6083b0f1d8261c164e17a706fd8281c2d8e17650fb2823742ed2720f068a85a54176e0cc526879856498b24ead39e5826dc53ee1fb72f87821842dea0d3934f487bf43d315f0f8b4485d942f2678e3231c8d4acbbee74370b45837cc14167c3704358a404142a1f53049287a7418914d0f867b9eab410c20bb124875143e100216891260879447a4d490f8fc9918ccec8e09f504db859b42dee7a0f0f2e82c341b3a083310db8aecaf41f1f93062e8787452561facb907c5d943eca1f9305ae82274afee0cf72ac68f6b43f3a16f70539859b42c8a1fb70fa287dc4efee0861057a9eab4146a0bf9225c826daefef50670f8455fde2eca6159262c93ab4d3ee086105db83314e79609b714fb87edcbbef17653c71918e4e86e168b06f98282cf86e5a3720715a7de11ba16f5057a94634b6ee35b6a0fbc7d948dee1f170bbb981dc138a64c717ae90fa28def0c010f44919dc146e098105a490bdc19ad62f786dc8265a85ef1f6504e28310c90820b93051d87b9c17ce0c870b538369c182e17db0f1d85e9c140e16c70fb282374181243770b4a9cddc2dea0af5049c96dde1a720b030f7e82ef2e6ef176529bbdd45cc6ef0cc50fcb50dde50220b5d044e85d943eca1f930bb4999dc2dae558d0fce8f6b461ce0a731d448315c3e8a75173d5682bd417f20a35225c82e5accef0df5364b519de3eca68770b5f981dc804609c506219931c808e484112bc82bd417f20a3b051a859bc1b4e26bf225c561de9b8e1e7eb43bd41dce0ed4877a11b85d92e0ef7ab70fb2541debf6e60778fb283254d0822356afdbc5d942ed20ad93e1887d942e0609c524209011c4af20a3b06d390edc10c252b8a1dbd331ca5717db78fb282254192a7636a6dbc20043eba6363289b9dadc3f2a08550bab835dc19be1f6504e289f04bd2e0bf906d792ad42ec976b78fb292adc3eee0cd73d5bc27144f823af92f4b52ade100216893e5b82444106e4a22be5bc7d94d16e0c950b4a912dc2c621f172c5b512ded26e5f372c5bc9f04bd2d68b78fb29acdc138a4f37379b9a4dcdad65f3784079998ade6f49370fb253cde100216890b18878c412621f172d9bc5fdc89196b378fb290cdc2c621f1704e2974da866f4d3717329d4daba6f5fd13ac19664a9a6f080f2d8a5d4ded26e1f652fe89d60cdad60bf91ce65a4de146e6662a49bc2fe42ff252b4a89bc34dc3c1e1f6504e289f044042400120235d8de3eca1e57053b82d7c138a78faad1bc24945a896a37a6218a722946f1f6504da83134138a72d6a11bc5da4ed657c378bb282394134a0da523765d0de2d1217650bc98222c3c9617ab066d918e45ea21ff3040585d6cd7ae08e504d28369481c20c490fa9858cc132216b104145af5e2d1217650bc985ffc52020a150fa98249412463cc306245d75e3eba1793236b8250c1a8617f706ee8794c80460bef058f83384a896463904b882dc43ee2088b06f99311a8daf08010b449811c3c62093120955cb5e90820a3b05bd8321cd92e54d7053b82d7cfc625e96aa6bcc5443eca48d70b8b878dc7ec65e96a46bd035c2c620a0f17ae97a5a81af08010fb287d74c6ae17e90ff4822dc3e9e16cf0627880849af64b57af3d85c3c1bf20d0eb1abc5d943eba176938ab858f43c1e16dd05ee831fc4042615920239a55e3eca17f92ac15c55e10021f5d232b85e543f2a085506bb830fc3dba17dd10108b3ea8caf1f65252b8203caca25e96a52bd095c19ee5e972bdc87d9284af4c59302393ab42e060b930f7382f9c2fb61e3b04c382c9c2f4e0a07060087a242eca17930bff9cf2c5e5e5e970b9887cc4116216b704db8a7dcd3d20bb70fdb9248c10c20b75231c8d4ac11160c8b06f985fcc9b8e16db056d85bdc799e086d0bd687d4c1826089d06d28f052bd2f20213c7d5ba5e100217650fb287d742f2a1f95042a830fc3dba17dd126d82b9450125cfb06d7837e4145d6c97860087a242eca17ff0fc08584411221f17054b8795c2eae0a37069b85b5c13f26047062182e4c3dce0be70bed878ec2f4e0a07398b9cf2c172d73178bb287d9417f26d67062b87d14ea2e69e904cb5d45e10c20c010f4485d943eca1fff395385c443e220891064885b24152e17570feb832043c920b490f7999b9c3d1a0c4d0b6b91d44c08e17693c7193164e79640c71a95918e4172e784704458322c2d16099706f985fcc141609f3056d821acefce4841051d8321cbb4d77e7857196f9c147608673cf38a2d2b7cf1f650b838321c148e16a706d38259c4bee0c57207087894e53216b9068a820e41af179e7846e9f6cc13ae0a9318518224c18ae1fe705de903842fb616fd0f128341c2d7166e786048310c3f26174d3d339d19cc1ce17a7043385f6c14761e47046382f1c3d4e1ee7060b8364c2e260833045982f8cacce7d6b2fc65839e2eca17ff3ab38a2d41b260a3b0f738321c2fb617bb051382c9c169a0ad90bb482e349ace4dc536b3918cc172d))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd011b979eeeb9a031f650b4a8808416f66d8d1f3e65406180217650fb2823742ffec001052a859543caa1e9f0bef858fc167e1e810bc085cf4197a346f05d7b500410c2081104fc85da4f13ef60104e287d943de67bbafb00c7d94132a0d15064a823a44042097b06bd85f6c107608c70f7385aec110e0b670bff8328c18860b931e5b8f59c15c60c130f4683134aba21edf046898564f1c676bf0b0f825643e265188ea00c5d942ffec8011010825ec13f217db0463892bc19ea1e8d0b819f0c3900317650fb285ffced3209f90fc687bcc138a41bae000c5d943eca1f5d0bc9923fc12c60d630bb187d7c19fe16dd05ee825bc17f25dff22bf99bfc16e608153d6f577fe2eca1f650bff8218469f60c3b04fc85da414760b7b060b88084440227172023831fc2d8a1f8d0ff787c7cc5fe4638b37fc5d943eca17ff22bf902242e0609f904e2963fac5ff176504458322c1be617f3066582aac11960cab3f2f8239458d958ffa0238c9cc411d48ff8bb287d943eba17930bff9937cd27e4e7f0f218250c3efe166f05fc827e42ed2417f22bf956443f7e1f8d06319f5fe2f360a5b06f98782c13e61f8b0f45901628aff1f65064a8808416f60a3b061d8219c729e3f0ea0bfc7d9416e609c5373fcf9f4bd2d4e7f8f4487e4c867e0aed0b7687d2413a60c6f30c4931fc3eca1ef30621827141aba24111047531fe180217650fb2823742ffe0ca30b34826541a2a0c950f748ce5c3d1a0c4d04fc82efcc2b278e3262c9f0c42e06208f23dc89d3414760c1324a087aec190e176705c982b8ced7e091f04ac8324c12721f230ffd8581c11f217db069d823442f4e1ec704d082ef415fa0cf4bb5fc5a24d17e352b231c9e11c11160c8b0b45837cc2fe60a0b0665834ac15560adb043590384ccbe0b7104b88fce49cbe0c48b45fc5d945ea20d610630827cc17e61ff306058e1e41be617f304058282c2f560cdb3a1b85aac2eb61f2b207082014409d433f8fb28c544ca7e0995064a85a547cfa2020b29fc7d9465ea09c517979011ad27f08610408984fae27f25370f588e862c27f1f65331f82be43d2a089530c49331cac7f0bf90b37598fe13c234fb0bf082f6c3fb60c3b049d85f6c10760a3b069d87cec1b760d0706238789c3d4e16670fb387b9c2d76088705b382dec120e0c1705338e53cb5be0c4d0bba8c5443d121f650fc99fb7c132a0d150f8a8325415d208e910108297418a208d10f7682b4c13a60c6f15d987ce41726696f05dc82a6418e2162d04095fb7e3d121f650fc999b7c15da16ed3a0c59b7e3eca22013d6fc2714808d5adf8fb29d37cf9be32b1140888804138a5400be6fc7a243f260aed0b7697e32e9bf1f6504ca88d5ac9bf1e890fb287e4c184a0a250b12825242e920dd304d782fe49ebe30d7299353d7e2eca17ff38af827e4d6be179f06269b97ad6bf1f6506fa8310c3de609c513a68d93492820a3b05c9832ec2e0e096734b7830bc1b721eb9064c83142e2bf1f650f7487d943de63776bf2fc36146efa0984b72fdb4b42f3d4e5f8bb282394124a22f8b32fc5d9411ca3f572a185697e100216890bb285e4c17620b0904c58362c17160df30bf98202c3f160d4b066582aac2e360d5b04a5832ac14d6081b056d87eac5c326b913ecf823941b4a09a53b4f87d4c18923ccf0bf687b8cb0a217cd0ba087b52fb3f16890bb29ea7c2f254d9f863e821f4cd3a0c6105f98302c4cc217f3050585c941aa20b4b0f958fdc41352080506968f782ed3f0bb128f455a7e3eba0bfd0f0985e12f53f0a1514808c294124a1f532502921441891429f95849d34cf732175ab64fcf34451a217650fa29f98ac93f0c012d8f82372f13f17650b72837943fca0c1515849fba41ab6175b046d837cc10161e0b0b858262c3fe6164b298f56c7e180e0ac704338e33ae63f2e19256654c7e863e631f94449f0c2863f17ff05d19747e10021689262c8bd4417a20dd1233c82f2461823a06b48fc30043eca08dd0fff8306414321697065b8363c1a9e174f05678373c883e17032a0f87bcc138a7c1f1967828e494f25e96be0fc31b43eda0d6d04279a8dc3c9d541f8bb283314191d441fa80f87d943de609c525f787a34f861501f8bb285ffc18da67ef0fb68213c2ed20ae104269f60acfdf17650ff287db4109e0ae11b7f52fbe2eca17ff04fc85d943eca17ff056c94bbc109e0c433f778293c3f1a41ef0b4a82fe467721f0f043085da48c6541efad3c9eeeafddf17650fb285ffcc8f20a3b0603828e43c720bf9043087c3c2ed272ef85c6918caa5df1f650bff8213467921f0f05fc9eeec2cd24bceaa77c30043d121f652357858442e221f110448832443e2e0a970f2b85d5c146e09810f2482d24af5e1669068a87c542d2a288931b79998c19ad636f84da90bdce6ee2ec7051d85c1c190e1fc704b38305cfcde596fb17b9a5be11ba1f930bff8328c3e6608fd04115f9be2eca1f9330379599c796e0833060985c4c3e260c7304eb8315c3ef2166d0fa287dc4172e77f717a8827cc17e60c0b06f985fcc1416098b0b5587cac16123c231ef0581be3dce0be70bed878ec2f4e0a070b639eab2af5f17ff2e218335c4af20c4305c685d94bf1e176929bb823743f26341d0b7a82bd414760a3506438229c1b4e0c17140882d741166082d044e820cc3e3a1e7306ce8c39c89720b031d7382e5a8d5f402f3c7d92abcfc626f2ea557c20042d121f65058085c043c2209110588820dc6c5e0bf906cb97cbc11ae25791a7d8310c15ea2889051a8d58c66623ccaaf97da88c2ffd6f2fa2979dcba9e5f3c5914085dcbe100216890bb285ffc2ed2662f042682b84fa5e1f010f18824c4b66d7d2f8fb29594410021f5d25e785e543f2a3abaa297c20043eca1f5d0bf487fa42e6e1f4f31b18956469f60c4305fc8bd1c51125e7b0b87598be10021f5d2a1785e543f2a08550f3b830fc3dba17dd066f8956469f6381714448b3eaa85f3af912ac895e469f60c431a0e828ec51120da717ae94ae2805f1f650b3485a542dd2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4610b1883324116e0d770540836042c920d495cb0833dde9c20c95054a87854162a28b6fa70f938444020c17051db1383c9c3176518fbae38389c30c0705638219cf559b8e19763828ec3d76090706438271c3f8e0da70bb38305c15b21f650621981bc796e0b93057193cbc2cd20d150f749a6342ffe0b8d0bb28234413eaa36104db918cc5ea209f30ff98302c1be6080b050582edca1ba08ab0bd58312c3e5609251d1268d862f7285610fdba75842dee81c105db675862e26cd610f9c9d49b9ac31f930b898224c1066752721238fddc2fb60ab91c04615862ffe0ca379506e5863eca08dd0bff8328c1beaca610b34826541a2a1f15064a87ba49d5a1f8d3023985646c9a0a3b065d87aec2e0e0c8704b385d9c18a2aa615ac0826dc11a278e3352785adc15c6696f05dc85bf5d541aa6198fb85d9394c31f650f7987d94138a08dd1763895e414760da7060b8a04416ba0c43190482bd42dea2eb90f73824e41a7217db058187bf4716da461fc30b6e0388c30c3b5bd06118703021f64fc30c31dc3d1e169f52a0661863eca1fff0b8b8595c2fae81810fb28df1cf5be1f64f030cbd5c2ffda0618fb282be43d2a09150b8a822543eca0ad90bfc87a5c5eba0d0f4bd06de86158e086758a065e86145e16b743d0953bc544d87a18fff8255d7482165eedd0c30043d1217650bff87ffc3d1ad7210b1885cc43e6208c9066485c5c116e0a7706bb82fdc101e1e0f0540836042c920d490b268313419ee09f93023be684e79609b6fcd0c7d942f720bf90b5b85d943eca17ff06519c63545421669068a87c54192a286d051d98564f1c67c3159a0832ec3d760b7b0b838321c12ce176705db8314411a2465734b78331415c60bb9054cbaa8725420c133b5f87edde54309590f898324ca31192a19e5b9a91c56f9a2a18b4485d943eca1f930bb498564f1c67c3159a085c0c138a4a4715268d93484ae0bb7051d833141b4e0c17405085a9412ca0c655f60820cc3f6e092504599d0dc18920d5d06f982d44cc7180a18fb2836543c4abec17b9087edc12b20c4528ce824e3ee4374375b90c37ccf86dd721860087a242eca1f650bff87ffd1c4216110b8887c44112216c90f8b82a5c3cae17570feb828dc1a6e0b490f7983134946e16d704fc9811c138aa521629087c542d2a364d051d85c1c12ce596ed290d8ddc2ec9c5218bb285da4f86261593c71acd04e7960b9717978265ca84a2a4d1b268315c14761f970b8385a9c1b4e09673a1b9ca641be61e253e1bafb031c431e890bb287e4c2ffe1fff451083714184a0a250b2b831dc3d1e169f0b2f87d7c13f2ba40c510c7d9520421ef30626827143ecac821057c85a54fc6208010fb287d75c84217e90ff48225c2e6e1f4f0b6792d5c189de4218fb28fd8db0421e77049f9ba5c2dbdd821bb2887d9480022f5d52a07208662a2b02105af9b9fb60434047252388083204317650fb285ffc3ffe16ff04ff85f5c1bee0b4f052f87f7c5cca0ad104fcbdb042cd209950f8a85a55668266470bff87ffc1886274d1b26828ec120e1707060b8b83cf862d5c10bdc82c8c2ea24633045c8bd4413e60df305978222c2f3609d1063182a4483c5d5c1860087ffc14de494105c98364c1bded1c10bd385f6c3ff60d39049c835642c820c990597747063ffe276d1a518347c2cfe81c18fb8859b4b4bdbec18bb29fba4142a17ab06f9827cc3f164058fb60c5d943ffe0c090bb48a89d6682e2c106fa9811d15823707060b828ec546e73cb053762b062ffe0ca31b26828ec184e094cf160c7ffc2f7e7c31332385c0c948eacc11b839c8ad4981acc18fff8305c142e0a3b0f1d8219c648a56390597693062eca1f650fff8a9344e9a364d051d833ec2e0e0c17048bad5041b2a16a506f782cbdde820a6f23198bd44a1ba09f30492905b3de831e890fb287e4c928209650f32916b41726083304e485c743e6608512536836e41a520c9904bc829c4127232f905dd6cd062eca16e506f287f9456127ee906ad85d6c11b60df304058782c2e16098b0ff98592cba3db5418fb2878942c2a619d3e18695072c820cbf6720bf904f9be1ea706d385f6c14760bdb0bd382b1d62831f651ca79927c2dea08951e2f85f545f39fe418f4683134177e604706049cf2db601ce41c4c083134177e60470608aae032c831e890fc9b0904184a0a2506cfae90615b217650fb287bcc138af4410bf2bc6043eca09af512085ba5b601a2419453b6c03848317653c4fb6e043d1ad441662082b141812ab80e620c302415b2b440fa20c30256883e5814a80751063eca0ad96bc0a21043de617650fb282714ef765e510bfc85da56b0245b8c420c7d942cd20995064a85a5440420b7b0fbd9975414760d3b0b818585ce08e364d3e69822fc10c2b781981b9619baf0317650fb2835142fca0ad15dc085a54e565bb81997aa6e03b7030ad965c066e0675f24046f5c0c2b655703e5816d8072e065ccad580c5c0c300411ba1fff052a859543d3e17df041f82b7c18120ad96d80ad6043dbe0c4d0fb287bccef8a3d66dac0fca042ffdd5818fb287bcca9dde581e440b16034b03c1810fb2716062eca17ff0bb4bc6043efef28105df83134da5a8981bbc69f37be3031f655140a6a059d02fe810fdfb0606189a478cc0c0c32553d01fe818bff87e34fafe2de8cf40c7d942d2a42013a6f73a063eca1ef304e291abc3d1a0c4d39e587d94125e17f9231997a5c10c24a46cd40c7d941abe09c50bffaca05e5031f8d39e56ca062eca7d9d3a8b833143edda2818bb287d942ffe0b730b7287f9569020d5f04e29d45cfb3a1f8d262c6d2063eca1f5d0bc99e27c12860b4304e2953bc3d1a0c4d0fdf85d44f3321678e440c5d943eca1f5d0bff87d7c19fe16dd05ee8b9955e0217690b4a89c5c18fe1f8d28276bc063ecab701101087bcc808db70185bd85dec14761e3b061d8219c69f6394f2d9a8c913b60317650fb2a54041a8a0be50662833bdfa021f5f067f825bc17f21ef366809011bfa0309ef0fb787d943de6) (ReplayFast.packedGroup 6 0x17d70fef90a7d2b620d1f0fa2837bc3ffe0b6d5618859fdab63fdd140e0656c62eca17ff064293a3414760b7b04fd8305c122e320f78d88331513630b8d31597c6c618021e89046e87e4cb71a0b6d0621b2ac412b209390ffd85f6c2f760a8704c385e9c140a0a4529b5831141926276d04199ecb41b520bbd0b50827a4536e0c29164672ac63ffe0a6f0fffb0ac4172a1f5705bba30c4107dc2b18bb287d743ffea7310aff82fdc3fbe177f73988b995df220c6d05b6859fcaad67e9d47e8adcc41ac22f5104f982fcc2c160df30bf98782c131609ab0ff585aac1536af310f5287dc5fba20a152b4fa83449b3e093cd798e3cc5ac62cd30c798c7d7417fa9d30db98c7ffc66aeb3d106f779cc7d66217fed398c5ffd16620d770487b68c410c2ab317598c2e8d6681ab31b3239cbbc2ffd8b318fb2823743f2683310fb18238c17a60b37601860cc7ba620bd705efabf43ba63a6310fb2674c618c22f511c9c859639a6316890bb285e4c2ffe0c6117a8827cc17e61ff30b05837cc2fe6080b0f058792c19b60acb0b1585d6c153634850fa9bd8c411ca0ba5062487ac42fda58510b68829e43c460aa36f2885ccbec633e011442b9743ac6374e314188fbb3cc63169f4fc8698c6138ac63184da87db5df21fa318499889ec1891da31860087a243ffe0a41056482fdc3edae290d918c7d943d2a418d1b83788c6136a7982d118c7d9411ba1ef30fb6bb0c4137adfd116b27b0c7dfa29f90d618d7a3415b2f430c618c5cfddfa1f431840085a243eca1fff2dc6858c43c6209310f9b831dc12ee1ef706fb87fdc2c1e177704e287db54b02d581047b87a35c8a1c03184e287bcc3eda1e936fe8fda44af1a1ee6f7e8c7db51701afd18fffa7e442efd8fd18fc58312c1be6080b04c587fcccd39a7d19a7db6f442c760a050f1d87a1bb7a309e11a7d87f6c10761fbb06c39ecb41889b3d18bb2a8f4411ca17a55c6868f462d1217654ee882853fba317650fb887a958ea19dd19792b1d43dba329f704c38361c2fb6083b0f7387e9c102e398ef2e8c35456ea1a5d18b1bbd9438ba317650bffbc74415be1ebf065f8213c11ae09f950e8a5903e3a317650bff827e4109a67892bc468746100216890bb285ffc18da8cd1052b821dc3cbe0d8904cf827e4109a0d6d392087e7c1bea37f9110285da415c23dc90f35825ac1ad60b6b06f985fcc10160a0b04f98206c12360b9b054585e2cdb6a7db30ff28254411020db162a8633462eca17ff04fcaa5442eee16bf046b85d942ed2429f34c66e3462f26098b06c5837cc2fe61f8b06958356c19563dfb1d126434726a2c7510577683462eca17930f5882c941612098b06f9834ac15560d5b040290e447bc1b7518b448312470021f8b181899a738ea317650bc9833141762516d050a82c241a4a092504c5837cc1ab695510fa964d462d1217650bb8835c415de0cc528b682854124a0c49133087e2c1ac20df3181b8262cfb6595518b4487e2c1a964e5ce2a8c20043eba17ff0b3182f442e823d9536366a5462ffeb151041b82134cca1b151840085a2582a26cfb048897cbb82a308010b44878c412624242ef28c7d742f261659049e898042dc61f52fb28c30043d1217650bff87ffc10820c410b0885b243e2e1e570feb828dc1a6e0b376e28831b578a20d6d04fc8213413ae3e0505708ac246dfdbc518fb68335bb8a317650bff827e45112df910b6b9a4dc19ae0c4d31c7b2e03c8a317657b488218590a21fe5060a8ac241ab60df304c58242390a31f650f7985d943eca46d70bb4b2e04138a34fb1bc79b1c43e8a17b6efc8de27c9d599f918fb6a9503df2375177b486be46609e1764e7c8c7ffc3dfe15ff0bbfb8a44157d97918bb287d942ed24ead30ac85c0c3de61f2f0bfc85d943e5e17ef06629cf2c3cdedd915f4885c7c1b260b93060982b8d7b2378e33b5f776463eca401906328256414760c8705bc7d6462eca1f650bb49f0c4f1c661590b8187cbce7961ef304e291ee42ff21e6f060985fbc80320cc5051d8321d7d220b9305719dafdfd2331570b8f6fa4618021ee705f385f6c3c760bdb050389e93ed2317650bff87ffdc5221e63049b82cdc2c1e090f0f6785d7c1a7e1dff0aff827e42eca1f6504e285da4511269d8f148c7ffdb742e09106e28295c3cae0877053b85a3c193e0a5f0f2f82d7c62a2846165c085d943eca1ef33edb82b14458e1f9f0b3697f445c32171b054d837cc3c16098b0b0599a73c1231f5d0fffa3c442c7a1e3d0f1b834dc141e1e0f04ff8c54591018f118bb287d742f2617ff0fffac444187a0a3d0f218250c1a860837051b8203c1abe16ff227187efc13f21f650f79bf445982217650562af443fa23732d0fb26f4462ffe098d54888bb1c4af222c7051d879fc1b4e281105ae827b4113a166d2fe885c0c15ea16f5051a825551221a9118fb287b14ebad891184068b4043e19b1118bb287ffd73c20b730b72837943fca0815060a8ac24fdd20d5b05ad85d6c11b60df30bf98202c3c16170b04c587b2c115616ab0ff98226c2c96b2110b2b8255c2ceef8610b2f6c84610021f5d46f0a8f8517c29c1105f485fa558220ce106ec67047efc28c115608c7d95982309c52a776304720222e197808820042d121f652566878c412620d310f8b9011c3d8a17b706db824244bda1e84f808c5844cf1244e370306404610021f5d0bff85e543f2a085506ab85d5c3cee44e30b6f8263419c23a2afbf0c20043eca1f5d064ab5605b7c21795062a85d5c19c246c6edf0cbb1c147674df0b0887c5ce63d8be18bff858c42e2e08b706bb82e34ba3da3e18fb28225415b2cde14ef0822dca9dd9de1aa77858c42e2e531ee6f0c35dca9dd8de18fff85f5c3fae0df705fb82d3c3fbe7ead0bff87e34ba3db9e1d0308c54418021e890fb287ffd43c21f810b6487f5c138a0ad96ac0687863ffe98615570837dc17ee0b4f0b2f87f7c15b2c461051d8305c5cca37073f568310c4e9a2e0f0bb285ffc3f1a73cb0bb4b57049d59aae1860087a243eca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba294f14af8a5dc9216ff77c882afb7c530a3777c88335b3c5317650fa2bd8a5c6920a3763147d8a63ffe1fd70b2fb3e441a3e615d055f718a7c6920cd739bbbda4374530c010f4487ffc2e621f3104588232419920bf7040782a041a921f775738acd05ed2217030430aa985566256b304dbbb7455d921fb764e4b2f2588527847326e710a62d121f5d0b369e11def9209f30605837cc1416088b063587fac2fd60dd105e88353414a20b5105488de7c18927d8f0f5885f2415c6756b05e67df26100216890bb282edc1762090905b8825c411020c491860824941116b7213f7472f26100217930fff87e2c18960df304058222c13161feb0f0d87fcc17d60dd105e882944152220793ec782b8c12a20b51044085d041a8209090fb883534179a081d059998b44176dc9c9b0aca472413e60df30445918e32393376f3c71918e4176e16890bb282ec5ee42090937cd9fba35d9317650f468313419ee6159231c8222c3d1673cb06f98782c136e78470f2d8296ddba21fb70fa2a4b243ee2543105d882edb25931f5d0bff85bdc834646570571af6442bfa0913049e8248c4171ccc9e0648375c3dee094f05ef85f7c3efe0cff5738a9ec45392171b044d82a6c1be6080b0f058262c1896160b14688f34412da6d8304f7703262eca1f655da48225c2e6e1e8f05c787d3c2d9ee2310fc78b9943de61f6d6318bda443e8a34fb1bc782a3b76931f5d0bc9b8d242c7a0d530f1b8283c167e9349367d826fb26931f6d644078d26100216890fb2bb9242e0209110b2b82d5c106eae712f978235d22921ef30fb6bda4410c217650fb28271469f65dc51bc787b5c53c21769042b859b415161f450fb8995ab229317ff0f4682e8c3eca1ef30fb6ae7843eca09c532637b9263eba17935024830f43c8609430bfb8357c2c7e0add06eea192618129a490b5f87db5d7019a498fb2826d43de617650fb285ffc109a176905708b9953092244917e499e142e062de90ff29560c2ff2e44910109068cb3261e7f181baa123c89359353ddd8cbbc1ada0df30f3f827cd509198498fb2958fc8f75a8498bb299e145bd21fe5334ea3f44171638911cd0681262ffeef89063b85a7c3d3e6f6373188367bdf13870904daa722410021f650fae85ffdb3120b950bca87e5418aa0901068087b742fbab7710b8185a0c3de609c549c482b857b1193898636821d43cdacde104ef9c11ceb05bd898bb2897f42ed2167504b5835ac2fe6080b040d82a2c17a2237b1d74824b41ada70472f86b3783b313ae7114e485c6c11360a9b06f98202c3c16088b06258582c79a228d17e44606261b1a08010b44b1a24693af28906d887ac418b20881062482cd42cea1f2106668a5a38d1308010b0485dc4519208810b8c82354158216750b9688debe51308010b448d2741b621eb10440831243ea22d08fe44c5ffc109a704936da67226100216890fb285ffc3e021e31049882cc412eeae710b818a7242d061ef30b8d87c6c11360df30bf98202c138a098b0ff58286c2eb6df096ac087a3468aa5993382393cdbbe1317930636835b4693a0af70bda87ed43d9a0aad0456837341766163311c061c27c61209770bbb87d943de61f6d04e2bda4469f60c3b17ae828ec16f65e96f184e0c24172aefd1056f60c263ecac8f10b81b93c419be9641063683024138a17650fb282b6554121669068a85a54404208e906bd82dedce62083b051d8361c2d0e0d6d045fbd82419ca8fd13f4ea78243d4aaf311f76acf4415dd9e098bd78823cf8fa1e1f0fb8b1823ec13176543048787c3e8a1f714868b1826b4be0aeec304c5d9467ee7c7d057785ebc198af4f0d504c5d95e4120c1573987c8263eca1ef306b6822fd5f2284090f0f87dc42ecac40905728279479a21f8b0425837cc2fe608ab0b5595a7ce1ea769f057771027ab620aeec204c321579e2fdf173f882bbc1762d7f16804979451fa27e9d5798740271fa27e9d57988bd442f5e09f304ac837cc1272098b0ffd82c242fb6167105438261cfff9d7f1b89f8c0dddbe1e7f18bb282b9413ca3cd10fc58212c1896164b06f985fcc10161e0b045587b6c2e56089b046d8c09415de0bb146787f7c610c2713f181b82bbddbe308010b4485d943eba179305d8b5bc411ca0ae51f768ecbc13160d8b06f985fcc3f160d2b060d8252c1956302528f49a0f4160a70f50f71857f43bfa1f530fd287ecc189216ad0f9685dc43e9a088105a0820a3ade317656d788f23c75f20a150f129f80de9e217aeed78c5d9413ca3cd10fc58212c1896164b06f985fcc10161e0b045587b6c2e5608db66786f3c63eca16a5063285ebde9e20aeee678cc09519e32eb305827d3c62eca176947e89fa7547a1e4f1cfc8820043eca1f5d0bca87e5410aa0c550f6e85f757ee1c8f1840087d943ebaae710bca87e5410aa0c550f6e85f7419bebf718f7987db5ed220861144487d94138acd01177d6ddc619be17650fb285ffc3de6a3710636835b4109a1769057095a3475d2096b06b585fcc1016081b054588dec17a1a3718bff821342eca17ff0bb482b843cea1e6b04b5835ac2ed6211506f985fcc10161e0b0fc58332c1ab608cb06558206c15161fab042d82f2c56120dd105e88598c2d1217930bffbb9c49b6e0ae3049182d45f4623806f738cd5ed9701ae71e7d8b59c42c621717045babec3ace31fff41388225c2e6e1e8f05c78253c169e08cf0f67b88c43f1e1f6d7b4885d943eca1ef304e28d3ed8c627a473f9e609c7b8e20c370ffb98c7bb8e31fff663885f5c1bee631ee638e91c41bae1ef70bef82bfd8ba209b553d8691c61002168977d8878c412621789063b825dc2c1ed071063687db582a21776e838c5ffd3f6217777fd882e348256cb80ffd8c7a34189ae451047b67ec612da4600f7d8d7a355f63789f2dc673ec618021e890fc087b24152ea5d0cbd8c30dc3fee789ed3d8ebf44197dc7b18fffbda4418dacbb106e28595c18eee6310b2f72ec63ffeb3b10fb6837db67631fff71d887db414bde3b18bb287ffc3eda) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x165f0fef87d943ffe0ad9407482afc5cca22270bb287d942ffe1fff05b68310c19da167f0568827e42ed2ae717398b4ba4132a0d150f8ab1ec545d217650fff85ee5e5d20d1f0fa2acba3e5d3095953e86cba63ffe88e8e974ff3a410c22e0f5bc068ba795620cc50fa2a26c3f9d317650bffac3a569d217b96558833143e8a0b8d20ae6d3a62eca1fff05378a8dc14760a47130787d95d1d20d950f1298673d1d31f650fff8319511d30d1f40e0837bb61d3370759188305c147649232574b2ac301d31f6504da82715ded20af96bb47bda62eca17ff0fff92d4c14de16f96bb4fd1a55ce197698bb285ffd30d217650bffafea5b6d1bb6984da9c98bb6d317650bffb2da411bedfa8e5b4c7d951cd209b50f79835b42eca1f650fae85e4c2ffe0ad904e2b55a43c8609430eff82b741bba98490b7ca1923aad317650bffa45a552d2d98962e882be42df229c925a99310c10dda9698bb285ffc16fe4c4314e4827e55ce191698bb2823743f260be50bf2b33255ce21f6304718338c16fe23e935ac639a662a2ccc90fb6836fbacd31fff0521830dc147e0bff753487bfbf4d36c9f146883394198a8188f534d710c3eda1ebee534ec1a5a4d20a3f05ffb1ea3a4d317650bffa09a544d3178f04e7a6ea304d3dc6906bb8783d8f51dc698fffa11a413fe1fdf63d4731a62ecabba90bff7d1a63eca17ff04da82134479262e905fc9c98b08d317650bffbc1a5d0d29869869fb7ea3d0d3c8690f31b1ea390d317656fd485ffbe0d30d374fd46c1a62eca17ff0fff858442e2e0c970beb830dd7f5309376fd4c27e599919fa98bb285ffc3ffec7a90bab835dc2f1e0bdf0fef828fc1a7efba8e3d4cb995d75187a984fcb4ca3f75309f977246eea63df21683573866ea613f2a1a8f5d4cc5443eba17930fffa86a5fb52bda905218790c12860a370407a06a3fb5308ff69946f6a63ffeeda946d482fdbdb531fff5ad487bfd1b531f650f79b06a36b531f650fc985ffc3ffec1a90f7982bcc11e615ff0feb8597c107e0833060b828ec18766f630fffb3e4469f60abed0d4c333cd23dc1a99444abaa303530d5f0b1f877fc15ba0ddd432485bfb5d531765046e87e4c3ffe8b290b5e87af414861f43066185f4c3fa61637060782cf43dfe97b1573885c0c2ed292a9367d87afb2553176504da887dc3eca48770568ba2a4b57261595ac0879bc5e5ef5911a7d82f6c3fb617db041d87b9c110e0b9306c982b8c1826bd917f487a2a74e52cb2904308d3ec2fc20bdb061d85f6c14761e47046387a9c3dce175d05ae82e4c1b26d72904d68a71c3eea082d061a75ca612fe58670b368c0db4e530c010fb285a54e9be0a3b061d8301c158e34fb35c472ca72f226e5cc594f4ca42eca1769419474ca63ffe0bd704fb85dfc15feccc8c194c7ffd5a521f5705bb820fc2e7ee348d694c7ffd4a520b370487877fc2bfe66635118836fb4a53d1292e2187d742f261fff0f218250c146e080f06af82b741bba9a490b7f744a63ffe) (ReplayFast.packedGroup 3 0xba192fe8835b45f521e6b0bb4837cc13e66e8138906e86618da54ef0f3692a4bd43309b50fb287db43de609c53f09bda43a43317650bffb29a418dafc19064ba89a3f8330c010f4485d942ffe1fff73f487e042c221ec90bab87f5c146e1637069bbd9443eda0cd766348320c3e0629c90b8d87c6c11360a9b06b6837cc2fe6080b0f058275c1216098b0fa5879ac3fd60b0b05a582b2c14360c4b0b059310c79a2fa68f3f4c7ffd57d2171706bb82fdc101e1e0f0fb69710c3eedabe98bb285ffd67d208ff43d46cfa62eca17ff0fffbf7a4107e1e3f0b9fb7ea3fbd317650fae85ffc3ffed6695cf4858f43cc61f5f04ffb332415f216f90f7c825bd76d21f6d04df6e7a63ffe97690b7f857fc2fae))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb5f0bafba864133e1ef304fc85d943eca17ff428c85c0c2d0629c904e285c6c15360df30f058222c1316160b5a8c88084834628d10fcf9ba04fb65b5198bb285ffc109a2a615d0c9ba04d78985198fb285ffc15b209c50426914d42eca8e19101082dec1476086704b689d0483461f9f17d4879ac16d60df30505827cc2f166e81334e638662eca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17ff0fffb42642c621f890f8b87cdc1bee1ff70b07b7ea3a13316890bb287d942f2617ff0fffb48641b8a17c50fe28295c3cae0a7704c78327c153e0c5f052f8797c12be) (ReplayFast.packedGroup 0 0xbb285ffc3ffec49906f482a5c116e168f05a78233c3d9edfa8e24cc5a242eca))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b60 : f 60 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 44, 79, 85, 90, 120, 169, 180, 206, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 120 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 206 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h44, h79, h85, h90, h120, h169, h180, h206, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b39 b42 b45 b60 b84 b90 b103 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xa707274193a049c089d802707c741e3a071c1b1dc1638063a1d1d028e048ec02383c3a0e1c061de1a1c0a1d0e0e830701076081c001d0ff683fb01fb70df605f680fb43bd81bdb02f60cf6827b007b7c3dd81dda06ed0d760176c39d819da04ed04760076e1f6c0f6d03b687ff06db60b6c036d0eb606b6f02b600b6879b41cd80cdb0d360536809b071b706360236821b400d83f5b07d60dd682eb00eb7e1dac05ad0cd6826b006b60eac1aad055680ab032b70456005687cb41e580e5b0d96059680cb074b7834b014b4125a012c062d868b028b40458385b83ff030b4085a082c002d87f303f340f98079be1dcc0dcd02e686730273601cc1ecd076681b306b3705660166873341998099b0466006687d303d3781d306d34169a034c1d4d81ff035340a98129b8053079341c9a064c1bfd82ff00ff43bf81bfbf817f067f413fa01fc1efd83bf01bf435fa0afc02fdc39f819fa04fd047e0d26c1498049a1c4c0c4de044c084d002687e303e36078c1b8d01c60ec6e0d8c058d04c6806307a360e8c068d0d460546f80a307234091a008c0f0d81c306c34161a030c1d0dc1a1801fa1f7d02860486c02183c1a0e0c060de1a0c0a0d0106870303036040c000d0ffa07fae07f41bf505fa80fd077d60df405f50cfa04fafc03e83dea0ef5037a0d7ac15e805ea1cf5067a027ae08f400f50fba83df01df60f7407750dba05baf01ba0eba86df41ae812eb00ba0f3a839d019d70d3a053a809d438e818eb023a043a801d07ed7c1f680f6a1bb505da05bec3b680b6a19b504da00dae037c1eb5075a81ad075f61ab40ab5015a06bef0e5a02be832d40968116b0f9a039a86cd02cd7019a0f1a838d40c68346b051a011a870d030d7f810d020d4006a1fd4097d83f5005f40faa1e7c1bd5c1cf817aa067d0d3e01eac14f80baa01d41ed5e0ed406d50d6a82b500b56027c1cd5066a813502357006a0faa83d5438f80eab0daa063e82d507557c1aa80aaa095500aa0f2ac1ca80caa1a55052a012ae1c540c55023e8115001561f94087d07ca03caf003e0dca87ef41728072b0eca06ca81650265707de074a81a543528152b014a0e4a832501257e0894009503de83c501c561b141bbd058a80c507457068a028a8245402283c2b070a030a868502857808507054182a0814001587f903f9417780fcb82f900f943bca05e403bd8679027943b781b7be05bc01e50f7283b9066f606e41ae50672826f01397047200de803943ec81ecb0f5e03b280d9075978359015943cca06640a6583af0719418c808cb81af06af410ca00640fa582e900e943b481b4bf816906694134a01a406a586a902a94054a0ca404a5c1578057a1cbd07920392c3648164a03241d25e0d240e25031286890289602241c250612065ee04bc00250fe283f101f160bc403c50ee206e2f817106714138a01c41ec583b101b14358a0ac402c5c3988198a08bd02620462c01883e8a0f440745e1b4400bd05a280d1075160d44054504a200a2e1e440e4503228691009160444084500220fc2fc1f083e7a0785079e0dc2c07080b0a098500c20f42e0e8406850e4281cf01216088400850f820782f0382058280c143a081a0b02820482804106cf707020302868141678140b01020e02830101017c1008000a1ff907fc03fcc37f017f203f90efc06fce05f819f904fc807e07be60ef806f90d7c0e7cf0fbc07bc81de436f006f30ebc06bc815e025e700bc0f3c839e404f038f3063c023c821e001e7fc1f700f721bb905dc01dcc3b700b7219b904dc00dce1eb80eb9035c86ae02ae602b81cb9065c025cf045c005c80cf43e701e73039c0d9c80ce43a703a7b834f034e40a7a093c0539824e004e43c701c73e0638013d0d1c828e008e61c381e3d061c820e000e7071e0fec818f41fb00fb30dec05ec87760376781760676413b21a3c01d9828f07b641db00db386b602b6405b21cd80cd981360236401b03eb3f07ac03ac80d643ab01ab304ac00ac879641cb00cb386960296404b21c580c59811603e640f303733c173007321d9906cc0cccc133003321e981a99c153005321c99064c024cc113001321f180f19f038c0d8c80c643a301a33028c011e82464387802338386030f404321c18043d8306020640030107bc3fd01fd207e90df405f4c3bd01bd201e8003dc1dd00dd21fdd0d7407eec15d039d20ce804e9fc11d001d21f6901b403eec3ad012d201690f340734e06681a690534809a071a60c68046904340034f0fd407d481ea437b817bb02d40cd4826a006a7035401ee86aa40550395306540254822a002a7c0e5036520b2901940e94c02503bba06290d140114e1c280ddd0214820a000a61fc80fc903e40de4f05e401e4837240b900bbb0ce404e4807201b270d64056480b243990199302640fa483d201d27e1b480b4901a48752035260548094900a487920392703240cee86924149013bb0e24062482120012787e203e240f121b8803898762036240b101313806207a241d1206881a8982a200a2439101913e088800890f8483c201c261b080b09018487420342702840484804241c100c130d04050487020302781020202400121ff00ff1807701fc43db81dbb837c027c403e20ef01af182bc01b7435b839e3fc19e009e208f100780fb8c36e016e203710eb806b8e057009710738819c029c602701c7106380238f0438003887ec41f600f630dd805d880ec43b600b63866c026c403621eb006b186ac02ac405603963e0cb008b1005887cc03cc607301b31059880cc074c706980298804c43c6034630e180618810c020c7800c07f441fa207d01bd182f400f4415b805bb83740174433a209d001d187b403b440da035a3f05680e688737409a011a30068066e87d441ea00ea386d402d4406a21d500d518154005443ca01ca3c09b834a208dd0e280228c00a03f220f900791c37201722039106c802c8c3d200d220a900291f0e48064881244112001bb0f88078881c443eb8362382c400c441eba1d100d1181440244402201c23c0c201422021106080208c102000221fe0075dc0fc036ba0be101f00ef0c1bc016ba035c1d5dfc39c01aba1f6107b003b0c36c016c2055d04ae01b0e0e60015d033082980797602601c6103d001d0f072e0ed0836840b40334304d000d087a8019770750035086a84154005430e500650812802287c34b801421f21052e0390c3640164203210e900690e0520092107108097068860a2002210e100610f0410001087f041f80378305e001e083700670704e00e2e8070418b83d830760022e81b002177e1ac0005d0fce83e70130608c0079d03a086d000d0706a002a08250402803c8307200320869002907871001104108200401f8183e001e043700170386e700e043b020d800b9d816000e7403003b3be1e800e81034082a000a061c800d9d02ce83200120704400cce8020413383e030780038086c002c078340014040202019c1e0187a7038041d380c03868001a74353a02001c01830002a7410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1b1f9887fac1c360b2704d38c5c471212cc98f64826cc18660d729c64c23b4159a176d05b68c5c45e930d7d0fbe85e724e9308010fb6834644cc20a1d12d8826025a931f6d0bff821f455e139498fb68298c2ffe1efd04fe8290a5c9317150fea4d9261cf20d0e9324c39e41a5d3a4984aa8260254930c3304394c92615a209809124c20043ffe0a5106e087b041c5a0a0c9424c5e7c609308010fea85f546b12171504aa8d1027713095d071e828726713096705ab8f62659a22d899084886226b131f6d0fea85f54162a0e55050e486263eda17ff063e87ef414392689840087db42ffe0d6905b485c3c130609d10b9c824c45113280904054c22611a209889044c5ffc13060dae9784c5ffc1d6617b30fe982ccc1ad60c6b1c784f426180208ed0fb4823a42eb139099fb8880c43f1531098f68824c242130b2b0f95822ac3fa60e33059983acc18e60d331ed04f026115a3df09604c39e4125d34098fe983acc1a6138099b1887eca50131fd307594c02610520d5117784ffc611da0e6307518368c1826179d04d38386c2d8d3df18636835b25be30e630bf58286c3fd60e1b05d38269c75613ef18f7a831325de317ff0bc1820a416a216f49578c29f4143932f18f688262245e30d750bff4f3c63fa60c3306b585eac71e33f7104a14a3c61c3609a69878c7b34159a0df69fb8c349414c617ff066989e8276e31fd30f754adc61b320cb899b8c29541301237186a9831b27ae30e1b06834b5c62f5a0c129ab8c5ffc12ea08551d388390a62e30e6306318218c3e26367187298304a4ce31ec904c44e9c617561fd3052587d2c1a6a1fb49638c24246aa225809238c3004161217eb066d87d041aa2174897d8c22b4182537b18f7885d224f63363104a14eec61a120d2506d4826a413113db186ad87fac14f535b194e0838224b630de905ac4e6c6165a174894d8c5ffc4aa2094290d8c5b644da20cfd0bce4dac61a361f469358c5df42f393ab187498304a55630d090692835ac11d61fd305998362c1ce6098904e28219241630c1b0f8d4fcc62fd60a1b0ff58386c1a8e09a713604ccc640620ce29198c30cc12d53d318599831aa5a6317ff05ba8380c726317ff0fea8e54412852131840582cac77421f389b18c7f4c17552631840d8306c12b52a318fe9837cc3db122318fff87b2c1c563431871685fd248630e13048982fd250630ac5074c4c0c64fa2080a9018c7f4c1ad53fd1854185ffa5fa30ce30599823aa4fa31fd305d58af462ffe098304ba8390a7ba308ed0b6e827741d2525d18bac832e42fb20dd898e8c349410f217fe9f68c31ac12620b330bd949b4611da16d9055e85d6265a31f75166848b4616560a1c9e68c21542fa92cd193908da847b4238d1875985ecc3fa60b330595835ac18d63d6093a8c28743fa60b2a95a8c371419c533518fe98222a46a31f470bb64f5461c3616db0ba44d5461c36175a92a8c5f5472a31fab14a8c38cc18953151850e8380c12853e51962085d225ca30b0905928398c2db61efb0ba38269c7122174905b6832a410da09e505498304a40a31efb04f24fe46532209e497c8c2c241cc60b9b0fcd87fac1a360cdb055387d1c2e920c13043682db253230a2506094c64641220e1b1c484fa462ea60c129748c2c24164a0e630436832a4182609e5055387fac15f53491870d85d1a4923086d06094e2462e8e09a71e0085db2412308ed0b6387c9c2f3a27118fd1822f418c52b11870d87cea66230801068483494130209890bd0826a4126129118ff0824443e8121118400834241d2209910518498461a4a0a630bff8fd044f4209429e08c342414c60ce306b5823ac3fa60b3306d5839cc1a0637e18728826224fc32d6105924ef8618360e8695f0c30041a8e2b410ff58304416222a6092f0c7db414c617ff0be98ab846d413ee18fb68298c2ffe1fb313908ab863fa61efd04fe89c0279c308ed046e82b7418c524e186e282ce271c30d250bff8fd041c863861065282dac3ed60c3304998302c3fe63c409eb0cfd0464c12d6184f8838941551256184008d0041a1129618b7487f0262c308010570889027cc31735069a4b9863db23e009b30c7b643e712661848c8356274c31feb1530c5fac3e8132618fb68298c70c209fd1dd08e30419c53861869287db414c617ff06218390c3dfa27a185698338a77431f6d053185ffc13fa2a209ed0c20041a120d2510508260419a20ae1049888f041b5209889b50c34943eda0a630bff85f4c14660d330fe9838cc16660bab0bb5822ac7c4120a18684827846b8223c104c449c861a4a1f6d053185ffc3f660c73073987f4c1c660b3305d587cac11d63e219fa08338c15a638c107218a88619060a1c9910c34243ffe085f04c44b08613a209309a10c2c24164a17a9043485d2260430cdb0b6d87fac1c360b270b638ab0418c52bc186848f30414c523c18692826a42da209309ae0c34941b520c5106984a7061ab6175b0ff58386c154e17471360cf00416d93ac1861185e72558308ed047e82df42f393cc18fb18262259830d09053182a2419c538c1869285ffc15a60a0304a14fd061a4a17ff066983a0c1c853b4186b887d02568308ed06a385d1c3fd60e1b0bf58331c2eb61f3b0bce8242416fa2841056c4d9063faa0d31048a82542548309e10f8a87f52448309e104c04f1063db20b389620c7fac19b5344184c0822ac16660d329420c300411da0c59055e87d046f030d210b6c49e061792176c9dc0c5df415b12b818ff58386c2fd6175b16c0c7d0417e20e0892c0c269c78023c8094c0c30042eb61f3b1340824241a4217589340c30041436175b0fa0837c41c113c818bcd85b6c2e8e0ab1065882c2416da176d045485f242e9137018ff585faa4e030bab06214ec061a4a09450b828219246030b09059d822ec3fd60d1b066d87d6c2e921ef107044f8061a4a17ff0bdc834e24c030d2506e285ffc1d0608b89100c7e643e813c018592890041cc5340194008260248031ed306e98304a50030a330719831cc1311) (ReplayFast.packedGroup 6 0x301505ab4e05611760d1b04534c0561a4a3de505eb87b141a4627e585fc85c141bad2be58fff8f0e267cb0e550491826327bcb0a63062a8275463ca0b931f3082ed263cb1f3d04c683864196e0ba30bf8838241ab61feb063d829ec16f20d049a72c2c943eda0a63059e8248c2f260b39065b8275c2fe21fc507048d5446071236585318244c1c2617ff194c8390c7cca17aa98b2c7f4c175625c49f32c30cc3d961ff49b32c240c19c526658bb58338a74cb08011dd8881641b820d309e32c5ffc1ad6176b0fe9838cc3f160bab0f958fe967c4a0e4297d2c5ffc2fa60a331dd2c7f4c1c660bab14348250a7b4b176b04558b1126b4b1f8b06258bc943fa60e330595835ac3f562c449b52c3424159208c905064aa962ffe17d31a52828ca794b0c55050e4b2963e2a33709a52c7f4c1c660bab0bb58f492614b1f2b1052c38cc2ed620b89792c5ffc3f160c4b0fe9838cc1ad61fab1e92cfdc41c852d258660826026a4b0a83062949496790239259aa883822524b088305418c31419c53e258fb687f54771217d49312c20043faa342506e08d02416553c25850e87c0c19c53425840087db42ffe1fd50bea8a9041b820a1d0698838f42f663d3107214cf163fa60e330595835ac3f563c4492e2c220c1c8539c58fb68298c618a0ce305918f314143a172b061982bcc191622c5854c87fe2798b17ff0701824541286393104f088162618b1f6d0bff835ac2ed61fd3071982eac3e56315099a2c2c2411da17ff0bc1821b41152303906ec8af62628b1eb9055c8258417a12e45850e87c0c1c85264586008216c167637810bb8489167ee23c4587218b1163eda0a630bff82a0c79312845864282c92608b1719050e4811615b21fe917c2c2d843e813785858489a142e920cdb04ed87fac2e360d4706d385db416da3d7907314c61611da2c8507314fa1616120b2712428f9424d0b0c01050d85d6c1c1209090b788ed02590b0cc3056187e8a490b0b090f938329c1c36171b0ba38236c16da1f2907044ec1618022e51070d8296c2eb61f3b0b63824242ee20d211b024c4163f460863066e8288a5c0b387906714d816558216d89302c30041612089b042d8356c13760d470593838241212176d05b687ca44fd21749056d85b6c18360e1b06938fbe418720d210bb887d044d020d0d05f885e8c3f453ef98600828842ee2092d0ba84ebe660320e08957cc2c24164a0b45107c828e41b760c1b05ad82d1c61f327810484483e6161209c90be4824242eda34910bad4ade6150a0b2499bcce3846c6232e89ebcc34b41a1a0c13072987e8a72f30855123c4a5e6161209c9189c485e61a120a6304ea87e2c3fa61fb306e5835ac13120ce3067882c8c1b19247991dc8ed6270f3090304a14a1e616122c710704837245cb20e630fcd8be441a360a9311a848ee6721209d49edcc286c3e7635b9856c85b64173224d894dcc37642f7617c715ec4fae61836081a975cc288c3f4536b9870d87cec7a113ab985928398c3f8a0ea31bec4f2e612860e4307018e1a249730b250fa28e0e251731fd306b5882e615060ce29f9cc7f3416252f3986928298c2ffe080b06b58338c1d060dc50f9c4b4e61032179c9a9cc20041a1209b105d8823e262730bc9122c82ac27c730d09053185e141af126398f6c8f762747308010684826c4176217789e1cc38b43fe92c39873182a9c10ce36d89c1cc22b41d25283994888300260730b25073187bec134e37d9936c827924fb30c1307128279257b31eb9065c85af41b053dd985318202c1ad6225892eccd8c41c8539d9992c835aa53b31fd30759824c243b308ed0f9d85b1c436136d98fa98304a4db3174506094eb6618020b11060887d0245b3364905924f36617560942966cc269c69b32fb11c48493663fd21f409c6cc7f2413c928d9858482c941cc61fc90fa28dd665ae20d6c93acc39c43e813b59853185ffc10aa09d50fc58312c3fa60e3306b587eac62b30ce305418390a7cb30c3305854b96618020cb105588398414421f40992cc7f4c1a1522598671834942ffe0e831270491663f3636b10bb64a16618260d2d06b64816610020bab0fd5831ac3fa60e33059985f4c3f660c4b0bd98e4626b330d6b0bb587f4c1c661f8b05198ac627d330bab0fd587f4c1c6617d306258ac62653308830bff48a662fd216f89e4cc338c718238689a4cc27441c61249984ba85ffa713316f106e882aa261330a1d104cc2cac11561fd3059987e2c1a662b1998b08c122663317990bce48c6616121f71059487fe41c3209b89c8cc260462c23bb10bea85e8412612e198511882426c330b0905928b9441c36175b070487ca42e520b6d04f28e066118e171b06fd4c0662e5209e4900cc5dd42dbd3fe98476830d4197a093493f4c2c242fd60a1b0ff58386c1ab60d470b6d824244392176c94f4c7b74160531e984848d54471213ee9932482c925dd332d10bff4dba62ffe1f7519c44eba610020de11ce44cba61be6080b17304f3a610020ce10f708260249d30d5b0bad8236c3fd60e1b0b8d8331c154e174706538e32256d30801068485f4c3f662d699844826026ad30e07068382c1c3fd60e1b068d8331c154e174704538e32274d31f75066f4a9a63f660c730fe9838cc3de61f2b16a482d6270d30883050e4a1a62ed63f709834c293c15fa37a89fd4c5c6c3d8e2ac09bd4c300411da1f6904748293c19b20acd16d4c2cec3e7608bb0ff58386c1a360aa70ba38e244114e3ec89354c7db42ffe085d04c18290a45531f6d051e82a6259530eb305d987f4c12660d6b05c58fdc410c93f29849e8390a5e530d6f063c832ba4e531f490ba44eca63eda17ff0be9828cc1a661fd3071982ccc3de60bab0bb5822ac16b23f71050e898a61aba09429d14c5f4c14660d330fe9838cc16660bab0bb5822ac7ee231509814c7db42ffe0eb3178487f4c1c0622d09de4c23b416362ec90b8d87df41afa1ec70bce4972618660c8a9ce4c5b84130129c98be987f4c3e6521c985e485d227d93317105b64bb262fd6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b038f8983434195923038bff85e0c1d3617bb0bbd85f1c17a2092506c185ae27c070b0914018386c553a0bc905968242416b608db060d85c6c144e0ca7175c4a00e2eb60e270f938242466ba1fa29bfec398c5bfa3cbd133e87e8c3e2636b91d5e4b7f6164a0c6510ae82c241cc60b290f948ebf411260a93118a87e8a75fb17ff0bc18cdf41c360a5b0bad87c9c12121fa30bb8834341ada0d470ff585eec2f8e2c39065c82e0a66fb0e630bff85e0c10f6082704d38319c19720c1305c187d4a7cfb09891dd887b441c61267d858482c9450fa0e1b0bad838242e521f2904f28e0641ad9287d858482c943df6174704f2832a41ad927bd858482c945d223abd070d85d6c4d0a0e090b94827942df60dfb060d85c6c2f0e08c70656835b2757b0b25073187bec134e27d89e5ec2c24164a1f2706538386c2e361efb046d8ebe27e7b0b091b5a8e0741c36090905e48aa72667b0d2505e28c0f27a7b0b09059387c9c194e1feb070d85c6c2fd60cdb062385d1c11b60909070482f24447b3aed1ef84f0f62ffe0e4317928aa9440b2316117244c0f61b5a0c52901ec370c7e713fdd8600824241c123aed148e88f741cc216b891eec300416c2080896eec5ffc1c860c531db882eaa53bb0c2d05894c7763fd60c1b06a38291c7be136dd860082c2415f616fb0f7d87fac18360e1b0bf58336c144e175b0f93824241c121fa31c8e87d042de2174919aec25c41445235d848483824161235ed1340495761802360515608811262bb0bd30592485761c121f5b068d822ec7a11265d873182b8c78112a5d860c87d0264bb0e630b6d87bec134e3f9d06094917618020b090690839c47aa221d89fcec2c24164a1ef1041285d241b9209e499cece2745b3a3a1d07044b67618020b0905b085bc42e920bc906e48aa741c361f3b0b638ea7655820ad8954ec2c941cc61efb0ba38269c13ca3e9106b64e276180208ed15968218c3f460cdd05be8ab044fda0cc70fa087fac184e391c968ec242475da0e08928ec2df410c5391d86b88288a523b0c01058485d2410120e7104ad8fae43e813a1d86ad8236c3fd6171b06638329c683b2ac104314907662c226249c0ec23b41ab608db0ff585c6c198e0ca7155a49fb611da17eb058d87fac2e360b270f638aad26bdb1ef11d96497b63eda0a630bff8a6b42e460ce3050e8240c4f620b2a9d76c300416120bf11b9648bb618020b0905928398c4f5a08f51cb687d042de20bf10ba48ddb617920dc906b68279466db1753063648db611b62c6d0b8d835f4194e08629cb6c2c24164a0e630484838241ae20e710ba485ca43e5209e506b68f1b615260cac9636c23b41ab608db0ff585c6c198e0ca70bce87df410c537ad8568831d24f5b0b0912748e032575b08ed0bf582c6c3fd6171b059387b1c5e92086294d6c2c8c1a463a2c90d6c2bd44b013ead8f938dad41afa08629356c3494158a08b89556c300416120aa704d38369c3fd60e1b0b8d8356c143609db0484838246e5b1f4104f88ecb61ce217489596c3004164e08a7065387fac1a36171b0bf58331c117608db0fa08d8141a4209089316cf3a41ab13a2d8fb68298c2ffe0a1d1c1682cac1b2625d89216c2b443f69382d8fb6828743e4623310b954ff36479a0b0897e6c35c4132a1fe9048487c8441620b5a91e6c5fac14361feb070d8356c2db609090704825c413e217489766c20041a121fff04d8836c4176217b106448235c156e09b70bdb829dc2e120889109a82cdc159a2b79059282f4c3eda17ff1a5a8390c175617ab0fe9830cc1be6080b044587d2c1b960d2b0595832ac1cd60d6b0f7582bac143a17dd100682d5c3eda0a630fff8e234196e288d067182eb414263a8d05eb89a341c32173d044c831d413ae1f51057e8b1d456220ad89346c89541a493a8d873182e8c63ca36b50fca8386c58aa09a716b84e2361aaa098c9446c2c241a4a0b250fb6888343f2a173d1b068314c198a1ec505eb82e8c58aa36b50fd68386c2db61efb0ba38269c5769360d853182ab410a62c55040282f5a441b0d2518f282f5c3d8a27e49206c2fc43e81380d84848e24417922e509006c7db414c60e23069e82d5c5bea25b511da8338c14263e7496fac298c11ea1f371d7a8348c17260923063a8274413b23a550b6b4ebd616120b2505318398c2ffe0ce305098240c7cea1723074682f5c155a36b5070d87bec3f0e174704d3835b4182617cd041282794148a1fc905898dd5419593e758fff832dc175a0c750fa88274413ae2c75070d8dad258eb0b0905928398c2db6083b0f7d85d1c134e0c13051285eb44fc22bb584f28a3642e9123b5874682ab46d6a349105b6496d61cc609931b5a8386c134e389117d88b9426d6b08ed0b6387c9c556b179d195ac218c19ba1fa29e5ac5e74596b1feb06634d2d62ffe2d3504a189cd43eda17ff1c348298c614a17fe939ac7db465320a1d059587f4c2d962fd4969ac7db42ffe0bab0fe982cac70d131358bb087d02426b0b250fb685ffc17a629d5050e82cac3e561fd3071985b2c1756176b04a18390c14c63fd106718bf5614c60913070987fd277ab0a831b324af5611da1f3b0b6387c9c5e2a2ac10bce8368c10c529d5859282a142ffe2d1504a182eac2f561fab0fe9830cc1c66088b052587d2c1b960d2b0f65838ac14d60c4b04418ed526eab23550f6187e8a76ab0b570f668ac5440a92355858482c9c3e4e0ca70ff58386c2e360cdb0ba38236c1ada0e0905968dec274ab0bd704518264c69c92255840287c942ff12c5585d185fc448ab094d07048261c60ab1feb06ad481561a6a0c5506928298c3ffe0bb50fda827443ea209d71d4a82f5c4d2a0bad04b18348c10a62be505fc85c142f8526958b9182632752b0b250fe28366453020e1b0b5d821ec3df60cb904f283764168a230112e84bc5611da360515608377418c52b15862a8385413a923158f938f45669220d6c968ac298c2ffe2365194c8bc941c860bab0fe98222c14961f4b06e5832ac1ad60ce319f2832dc3e9a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8db0fa0827941c120b610bb08254c16a60b4d055f8a68c2f3a1f7d056c4f26e6fd60c010592823b41cc61fff1c0d824241c12097105a682afc5c361f7d04318318c12a60ea304ee8279451961efb0bb08386c1a0e0a34970dc2c9411da0e630bce8331c3fd60afb061382794144609530fd14e06e164a0e630bad8e0741c36095310284dfae3ffe0ca30431835f4169a0abe91f5c2c241792262296f5c23b41cc609530ba98e07410c60cbd04a64fbae6ed63b6b11b5893ac5dd2276a9575c7fe44b920b6a9175c23b41c123d4b1e5a8356a49d70b4d054b4e3ae3eda3a290bff4c3ae169a1eee9075c30043e822b2d16394ddae169a0d7e93b5c2d3414dd3b6b85a685e7a56d717eb18ee8206a46d70b4d073f4f5ae19be0b4d04ef4d5ae10023ce904c087ba416b1316b859b82d34196d3e6b9bd588dca5cd739f30651894724cd70e7104848236c2e360ca71a354f1ae4aba0e089635c346c5d15346b8738824241ab61f5b0ff58346c198e08bb14114deae18020b251a15836041ce2090906ad82d6c2eb608db0ff58306c1c36171b074d8311c198e0aa706ed85e9c2f361efb044385d1c194e09e513418a4ac61570b0905928398c15c639f3065182894553a236d0be487cb44a561fd10458494ae2ffe17830b7a4a4ae11da0e630609822b4105224711515888ac2f392a2b8fe18f3841d25222b932e8268c46da2ef09a15c398c54163fcb05718e7cc19463e029fe5cfc2c77963d4a9be5c3a2c16661fca9de5c8b2c115a23ca99e5c9c4411d923cb90e582fc457c20b7d1745835b41a36094706364872e18021f411765c5fac16361feb0b8d82cec164e30729165c398c6d460c1304b882a9c60aa09089465c30043e82263104044fd2e1b962f4b8fe985b2a6e970a6304ea885e43f162f250fc98ccc27a970c010731838241ab6175b046d87fac1c36171b0bf58321c130e0c47055385d1c194e1f410609822b41ada0c6d04d18be2c3f4608230f7a4be2e134608d5072649e2e164a0b7d17458346c3eb609fb0453824241c1209e50431831c4180a328b05474ba2e1802091b045d87d0418b20ad89945c3494114e086306318388c3d86088f134685c147416088a9f85c23b42f3a2723066382b1c2d8e1ec7045687fac18360e1b0b8d8356c1a8e0a470b6d82c6c1212223d07044982e66a20d0a9d05cc96419f12a0b84768387473e627230fe1822b450163d3d0fd14a02e6dc63ce107498b7c4174e17a70fd387fac18360e1b066d8249c16b6235d1f718242273e70b0905928398c15c63f3d04a98394c13ca1efb06fd8386c2e36175b04638242417920d6c9c79c2c24164a248304f289a0c12120bc91c488edce1c362b738f9d85b1c6a252373859287ffc15fe1eff06cb826dc119e085f0bef8c74478e6367384f2899ce15f61efb0ff58386c198e2d129e39c331440e52c738bf582c6c3fd6171b059d8c1ce3d8e28229039c300416120d250bff87ffc4c460c71073882f2412e209ef12698331c158e16c70f6387fac18360e1b0b8d8356c184e0b270fbd8349c2db60b1b070487d043ee23aed0450837c414fe0e1f0b82835d411da0e631499838746a660953195a4d4ce6d4617a30fe18c38a52670e6311198388c12a617a31b51824942fba0a13049c8da4a44670d090fb68298c1cc617ff0fff87e8c10c61ec3051182b8c14260925049c8396415fa0abf104c8f0f46b320ce3059187c0c3f2637131ce2828741c660b15063985dcc125609891dd8838b469260d289269c398c45e2226305718284c602617dd19298ab041802086305938229c194e1feb068d85c6c2fd60e5b066d822ec11b61f410704837c475da2a5391ee82b6264a70c01069287ffc1c460da304d18387c2e0a33930fa085fac10361feb060d8356c12b6298299c9c22845a260e1b047d824941272369314c9c382463271f5b046d8346c2e3624229b49c7dc414c617ff12898dc4c1c661fab0bb58c56269270a0d0b6587b2c3fa60c330be98ada4109631829b89c5bcc151622c49d89c34241b660c731f3e48c4e14c621130bff4b44e3e7635138f938a08a4a270a630bff8b84c79d2211385198829455492e13840083424765209810f7482d6454d209f304c48eec41c661ed106d9824c2602708ed0bce87f0c61c636e31e7083a4c5be20ba70bd387e9c3fd60c1b070d8336c124e0b5b13408fb8e1c123aed0bd14db8e18020b27065387fac2e3617eb04938236c3e820e0905f8837c42f4530e38600823b42ffe1fff1b5a8e0744fda1fa3070d838243e8208a70fd382fc42ec20d1b1ee883a4c14fe0b07060182374146a09431f4c82afa44c70c0104768398c3ffe36a305a98254c7e4638a3070482afc575a1f4105b085d845346179d0fbe8218c114e0d1b045d82b6253470d7d043182ef4164e1feb04e34da8e11da0e63060989c8c154e09a7070e87fac1c360c27170c4e28e164a1fff05128828e59a2096e9f91c236c478637238b8d8329a4e470c0107318304c154e0ea704d387fac18360e1b06ad8349c143626811b5a83824481a17a29311c242474470d5b0fad8236c3fd60d1b0b8d8331c484708bb06538a08e11da2ac1178a8218c15b209bd0bce49f0e124217949de1c7f0c3efa0c6299e1c7af4146923c387318254c68392dc384768398c2ffe1783051c87f64192629e89f61cfe9412852ec38584823b42ffe1783045685f24598629e90fec4b30e16120b250731822b42f920c13051c8289417b12f43861982baa6e870d09053185ffc50860e4305d587f4c3f660d6b0f7582624667a0ce298a1c2c9414c617ff0f7d85d1c553a09e506b68284c198a0aad14218390c5bba333105d54a10e14c629250bff4810e19fa26b09fc1c398c2e8e09a71248835b277070e6306ad82e1c1a8e0b270484835b456061fa29cc1c7c4c1959298384048382263073bb1120e4860e18020df105b085ae41249268387318356c2eb629c10ff58386c2ea60aa71a6c4920e16121efb06fd8386c2e36175b04638c3e26e070b0906e487f2463d1) (ReplayFast.packedGroup 6 0xa25040483984430623fb06c14df3e164a0e6306328a53c4a0e237106b64f73e1cc621cf13428f33c1c360a9306bd82312439f0b090ba48336c15b61feb060d839ec1a8e0a4712674f33e16121f291e8a89a12499f0e63046282b8c1a5a3df09067c398c1526294f04628211c2e360b7a95a7ccdb41cc5334f861c82312469f0c2519a282794529e0d6c92a7c9ef41a5a267c94a7cf1b41cc5314f84768387419ba0cd5051a4d93e14c617ff0671835ac62ca30c49127c30045b860839071085d42489f0b09069285ffc1b121f4915838334c15a60ca504d282e942f4a1fa511788e63c504d358f84988b4941c61398f9c138939c7c2e36971ebb8f23c651e348f052b8c6dc137d328f85b38c6dc189d3c8f870b8c6dc19bd348f858487db411da0a63147b85bbc1d3e0ce306b585dac3fa60e3306858242c3e562e0f0f618dedc12120e7106e48a82c178624f69707cab047dee2a0f06388fada541f0b090731823e42df20d790b7487be46c0a0b3b0b9d822ec3fd60c1b068d8336c1b761f5b0453824241c120c6306e482724523a2d9d0b89838e41a5d3ef785848dfec4c0e2157073882f241b92207b17358218c677622ca927bc5e742fba0a1c947bc20041a120a6318db83a4413220e8906718adde1ad61fd30759838c27aef0801064082a0418ee2cc106eb835ac2ed61fd307198342c3e560b090fb6823b4747235390f6185d74143a17dd0bce8dedc12120e7106e48a82a6f6f0d5b05ad85d6c11b61feb060d8386c2e360aa70bd385d1c194e2eb698dbcd55c696e3eb798c9824225d6f08ed07318cf2c3f46179d11d38f384703624b906094d2de1a120b090fb6823b414c60c71073882f241b922a0b0bce85f7479ae2e370bc28263c3e3e08ef0bcf8edac7c6e0bc3184c4f8de5dce08f8971bc298c1cc63cd70671835ac2ed61fd307198342c1466090b0f958af5c73ae1ec310488cf2c1c362a9d05718f4f257af1f6d0447833bc3dde30eb050e82c5472f139d7840087db42df208f904b48f8e43df22be7050e82fa4130208a110754f35e3eda0a630fff82d0c3e8608c30bf78ddac11f2170b0f85838cc1666092b04e587fd4101a0e1507164d55e161208ed1bfd8981c462e215785928398c12120d5b05ad85d6c11b61feb060d8386c2e3617eb074d8261c1bb617a70bcd8221c2e8e0ca7146c827946b2e08ad06098b7ac17e230aa9acbc30041cc60d6d154e85d4c54563ffb120688baa6d2f0d090fb68298c2ffe17ed0ff687bf413fa08e30bcb82edc2d7e0c4305d5831ac3fa60b330be987ecc2f66291704c448c5e1ce20dc91505881ec2f3a09a31a0e4a45e62c23108988bc26b410aa0bb49f0bc2c24164a0e63066382b1c6b761feb060d8356c15f60d4705238ddb412112817840087db41ad21769044782a3c13f2260b0bbc4af9e10021f6d05f285f943e3e3d6b04ef8dd2c103d29e785db8375c6a7239d916604bb9e1a160b0b0fe9830cc2fa60d6b04258fdc42f3e3b6b158c4939e11ea3167066382b1c2d8e1ec70ff58306c1c36171b06ad82bec170e0d47052385b6c1636090911768382262cf0b2515538356c16b6175b0fad8236c46da1feb060d8386c1a36171b062382a9c1bb617fb0f7d85d1c160e0ca711d382794630e0e7114d348e9e16120b25073187f243e8a367106b64a69e16120e6305e4837241ada2a9d07298ceec4cb92aa78584823b412120e09073882f2412e20dc9150585e741afa23270ff582fec1c0e0b270bca8cf0c10c5232786008398c2fd60cdb06238ebb43e820b610bb08a89c1ada0c6d06a98394c53452a2785a385d1c18360e1b0bfd8341c2f2a0a349c13cdc0c71e52827858482c943ffe0aff0f7f8365c136e08cf042f85f7c7ee20d6b05b585dac3fa60c33071987bcc15e60c8b051987cac13de26230738837244ce609e515c382afc588e29930fb88c21c18020e630fff883ac15fa08a105b082fc41be20ad9070f82cec11761feb068d85dec124e08a704318388c12a61ff9049285e8c127217dd054c4b11e18020cc70f6387fac2e360d5b059d82c6c1c121f4105b082bf415b12b878fff883ac5b0e35bb1cc34b61e53261fff05f88e61e14fe0b4d1acc4c61e18020b2504768398c18ca095306098ef0c2f3a33cb0f5e835f410461f13051a89f0c105130878fb68d5ac4c5a3ce90f8c82d6413d20a1c9583c2c246c0e0dc913114f41e2ffe082b19e2830aa4a0f314506004e41e620a08ec9483c297c41120daf074f827446ae13607957d8f9aa4c0f1efb1b7d8386c1ce2175b04844f01e3e0e08870ff58386c2fd60cdb0bad8801e75da09089ffdc9a0c115a30089bfdc2a9c555a1feb05f88cfee1ab60e0891fdc5e6477013dfb840087db414c617ff0bf287f943e3e083f049f882e4176936fb860082bec57021efa957dc3004164a08ed073187ffc6f560aff0f7f8365c136e08cf042f85f7c63a2266b11f589aec6b76207b143d82b8c154608630fd1833742f3a36dd065e827942ea6327b0fa082fc448a9327b840d8246c7f9a0c1b068d8361c150e3ef0943dc8b2c6776341c903dc3004164e0ca70ff585c6c2fd608db16c04ceee11da09a31b718a36c2f3935bb866385b1c3d8e1feb070d85c6c1ab616db058d8b4724d771fff053f8f16c45960a1311ed85f747e7608a7068d82d34157e0d7d17454fcee1a4a1fff04f782d34157e0d7d04318388c1b460e1f0b828a4ec58d61f5a949dc38243ee228cb045088bc410020b25072c8ba2c1a360cfb04fd82794198a0925049c8dc4c46260e3304c0836cc18e63b1319108eec41982310891edc300411da1fff106d8a36c2f3a0cc7056387b1c3fd60c1b0b8d8356c1a4e0b1b070487d041be217a305a68218c15fa0abe946dc7f0c50161fa2906dc300411da1fff059385c9c114e36e30ff58306c1a36381d13f68331c2f4e0b07070487d042f3a3dd10bb087f0c1d260b4d046e828d4157d3c5b860082c9411da0e630fff82b8c79360b270f938229c194e1feb070d8346c2e3617eb066387bec1176)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78a105e982a1412ce17e13b20822cc112e0e330fd59c482e54308ed1d9f833f417ba0934be50da2842ffd5ca1870d8b9441b1247c12560552862ffe08e1319096282f14317ff2c50c8444d1430eb30bd987f4c16660b2b06b5831ac78895f2184819090419c54f218bff83acc1b6617b3178487f4c1c660b3305958312c18d63fa4b190cfdc41ad61fd3075988442da4317ff0754838c41d6617b30fe982ccc16560d6b063588912e24339ef0bff5448682420b24b090dc9041211412187428f97afc431fd306b58fdc2dc43209f1ab48fe7c790156218bb69988657be0b6ca310c218cf443722106315688610c66c2106315288612e22f5eb910c23b41cc60aa304d18e87af8430a1b1d6c8adcad84308ed07318308c1046179d06518304af0432ec91d6c8adcc1c36382717285408611da16c70f938218c18c609a31d6053f061c2a08b4bbe0cbb2450723b7312c051f0616120b251ab48be7c1c361efb072385d1c71220b6d0fe485eb443dd4dc185a282792eb830ea11154557063fd60b3b05fd8381c2db20a350ff485e52e3830c33041954706164a0e631339827943e8a0c13055393504134d56c19a0f82b62cd831f3b252051b062e0a0ceebd60c2e642f32301eb560ce9a42ffd4ac1966c8398ae5832979163854b0616120b250bff85e0c2db6087b041385d241b060c25055c5130610460d2d0b8656306de820b24b460c2c9c194e1feb0b8d85fac19b608db168e57d066ff63c00b7a0d6e04184a3038bba0c346c1175574186ac9ed04608947418f94831b2f683080106ac896c4513d4b418bff87ecc88821fd307018f362fa83372306315750619b616db26a0c7fac1c365a40aaa0c20041a121f6d0bff85f943fca0a3705418390c17561fd30fd987d2c13120dad05da5d90611ea3e5eab20c20041a1208f105148d63ab4830b3b0593929062d8e2822b920c2c244d0a09710ba4509062ffe17b3181482ccc3e060c6b07215510674467e810704511063eda17ff0fd9831cc3fa60e3305d587cac5c8940418400834241a4a08a505e2826241d220991071851e061c360a1b1d6c56e0616120e630b6d85d1c134e174917d8835b2fb030d5b05ad87fac18360c870743827d41119458186928e304128a17ab1f2c98602e30317ab17a182c4ac3031f6d334085de2fd030b090f788f54457a94e81869285ffc10f24680b340c5d7411f1468185928396417a67081069282c94f9020ba5155f8bb32f9030b25155f834945d9a09a51fb8835ac3fa60dd704798342c910317e91d1c5c2063eda17ff067687e741cb222f115df8bbfc7bfe4d01059b823d43e6e0e0304a185eac18661ecb044a9c40286032abf05925f4062ffe098304e8822e29a030d250fb685ffc15aa49010552896fc82020b56a480d840416ad7101840682f0c1bad6101a800904062ffe7c01059a8380c12861fab0418838cc189609d50bff85e0c10aa16f5065b8221c780e3924be00d90042f560c330f65888c41386080cb200c7db414c617ff1c608390c12860a831b6f540063eda17ff0fae8257416ba09430bd5830cc16160cf906eb48ffe77c20b5a9effc23847bbe1fab07198312c16ae0c91059b82c543fa92eff869285ffc19a60ad3065282694174a1fa51fb882d5c1ad60b6b0fe9830cc3e660cb3075987e2c2d960a2b05798322c4afe08e106488d904166d257f8592889fc2fc209310fa8827442dae09d7054c839e4752a09f905eb489fe15aa27bf04188a1fc1c36275f10484a1fe2ffe178304438defc5f7f0b350b7a4defe3ffe343093dfc7db416ba29e695dfcd8fc657e0e1b0f9d85b1c3e4e26be92dfc7d7412ba0b5d04a185eac18660b0b057c8375a4d7f0b2514118aafe1cf216d6995fc5ffc2db6174704d38e24416da17cd15ef87cdc1c0608950bfa85b2c79e21eca9d9fc300411da0a1b0f9d8341c2d8e179d1ff485df41c6a1f5506de87d042e420cd89b1fc300411c22c3f059b87c441c223bc90fa04b0fe16ae3ad9050d8fcc41c3616db04d38e24457be0b150f9b8da7c5a612bdf85848867c1cc523df86488f97a7bbf17ff07218250c71820e030f9b823d4166e3c65176fc2a0c598136df872e8338c101a2f4b06b54cb7e18020b0911b68fab4575a0e1b0704824242db6097106b88bd7e2e9216f10fa049d7e3d8629e69dafc7d543e812b5f908f8318a66bf0b09073185b6c2e8e09a71c4882db41a5a0b2d174f4857e50be3e5f8584893a46ad22f9f0484838241c3616db0ba38e24416da0bc90f9485d2250bf0c01050885c443e813f9f870d8be7e2d8e1f27118f49e7e2f3a3b9f85848398c198e16c70ff58386c1a8e16db04d38e24416da219f8f9685cb45d3f24910ba44da7e164a3f7106b583a143fa616cb0bfa820342f9a1ec318c84e27e166609ca944fc2c641301309f8b9182872413f0c011de4820441a221f40938fc7ba413d209810f8c82872463f08ed108f8fab418c60e35049a87af413ba179c908fcbd2411d93e1f84768398c1b460ea31d0fc5e743f860c12990fc34241d3e0b370b8b82622683f0c010476821643f32301f952e85e72403f3e8517288386c2eb609091bc28ec1257df0d0905d585eac3fa60c330fd9835cc4ce139ef84a18390c1206284290f7cad3c13c93eef99a2835b25ddf0c290ba44dbbe15420ea10ffc4ebbe16120af510d68b1c44a4a0e1b050d85d6c5cb2287905cd8d8647ca13f6f847687cec2d8e21d911fd8b4e256df0c990f9e4cdbe1cc60cad1bac4f5be12060b1296b7c2c24164a0e6314378f73c4a9e1749066d82b6c13b61feb060d85c6c15f60d4705238369c13ca0a2515a78a16250df0b0904768398c2ffe17831b9787ca42e520b2911578833c1ada0d4705a387fac18360abb0bdd85f1c12f60dd9065c823143d7216bd05718360a455f0b2504768398c2ffe178304f289ef415f60ae30ff582aec5371372f860082c24164a17ff0bc185d2419b60adb0f6d87fac18360d1b059d82bec170e0d4704cd8256c3f761f7b052387f1c3d760dd91be7827943f8a) (ReplayFast.packedGroup 6 0x4ee0a324c38bc1cb25f893524c7b343ded4a49858482c9414c60e630bff85b6c3df609a738248338c142609030609822d4144a17cd2cf882792e0930a6304c98258cb1820aad1efd57e262ffe79f11fb89a62487120db30bd9932241c660b330541826ac18d6097d072150e261a120931069887b441ca209890fd987f4c15560bab04be96bc2d3130a63056a9fc24c5e21fb3043987f4c18660d4b04659d5c42f5e62891efd8338c155a09932c608386cf8421ef6b144c5ffc12061fcd045a572261c221f110fa05322614c617ff0759836cc2f661fd3071982ccc1ad609ab06358338c12fa3878bf84c3494174a0b25053185ffc2f0679f123048338c142609030f7b94fc42dea5909049887d4413a217af0717829e4f8420e1b19af8b1d4e8a15909859283acc13661fd3061987d2c16967571045a85ebc2f9a0a791c488386cf841460985318258cafe20d09059285ffc2f061ef73df894fc4aa8209890b7a85ef410e62ec906198eb6411963dfb3ab882ab41d5a17af07178a7046b6209df063c9db84400d57f18f68824c4501271e0bdf8c39441a6209b3061982d2c9dc153f1869287c1c110e1feb070d85fac19b6175b1d6c88d748d82081ebcf8d66c41a1159f19fc182d142e9149f185518304ae3e30a6306718f7ec13260ead05568277cb18237fb1add8386c3e4e7a211f5656bc614c617ff04a1955046cc952f1a5608b942c5e30d0920d8834241a4a0a630759826cc17661fd30619824cc3e960d6b05a582e2c7ee2477104c483944196a16c905168219419c608531efd51dc61a120d25053185ffc3da271e10bda8240c125208b5068982192dae30c6926b8cef2442bd75718bff8274413061fb4a2b8c20041a1209310698829441ca22d68a8b8c20041a120ea10bf082b0419820e310f6882624105a1ec8a338c3424478237e106985a9c615ea6e20a538c5fac14360b1b0ff58386c2e360b2704d387b1c423e2bad06319b084e4427450ac38c7ffc131e1f1f2e588217aa0e30801069287db42ffe63b105f285f943e3e1fd50fc587f4c1ad63f71043c8298c2ffe6ab114d858ec695621f5704c7834942ffe08793758834241a4a1fa51fb8966c61ad608eb0fe982ccc1d660e7320d8c34c412625eb187288cbc2dd630e15053185ffc3faa39310fc58bc94120628b8b558cef545e494ab18fff972c4136e085f3f4850ac61ab609db3328572c61a120d2505928298c2ffe4f5104c282e142f0a0c170beb820dc171e089f0fcf8397c2ebe0831043c99cc4ae630e79061759cc6164a17ff2f188380c122a0af70634832149a6208e118b09b0c44f6217d2a698c20041a4a6f510fea87e943f160c4b0fe9838cc2fa60db33098c34c412620a511924578c6164a1f6d0bff82bdc18d20c853a188238462c217d3069987f4c16660bab0455828744b8a6c31846987b34b8a174318bff85e0cd5a247d1046987b34f8420e1b0b6d87bec110e1f870ba3902441636171b0f638ab042dea2ec8a3e8c7db42ffe315d0f669f0841c3616db0f7d87e1c2e8e09a7204885fac16361feb0b8d82c9c3d8e0e15156087f5410c60c630fc58312c1c463e1f0fe9838cc3fde088b059587eac1bf23f29050e5ab46164a0bd3069287b34f8420e1b0b6d87bec3f0e174704d3902442fd60b1b0ff585c6c164e1ec715608218c18c63e1f0ff797d462e0a08eeb7a8c24545a614f51840083424fd220eb104d8836c4176217b107338235c3fae0e37055b85edc14ee0e010b8085c241a4a0b250bff82d5c18d20c85043c9b94411c25e511fb89a7841ad55e51b5f09f382dca31ecd27405394618027ac104765594617321f40b328c3334c2414651858482c941cc60845062282792e4a30c010584838241212396d251057146f8422ecb2ea092242e8a30b09059285b6c2d76087b0f7d87e1c1c8e1747041399e44df2217492fc8c309466896f91858482c941b120b4510f759e46164a0e632c60835b415c60a2526e0832b2a7230d0905848298c1cc617ff0526839343f5a17ad071185d2418261f49050982624e3230ce305418c0f2c3230a1b147899c42fd230801069285ffc10f2601118b094a44d7c273110fea85f541a2a72918bd082602a5230d250fd28fdc41ad608eb0fe982ccc1d661f8b0739834c42faa0e5105288cc4291232673070d87e1c2e8e4091860082c2475b2501112278382472da2f5eb388c5fac16361feb0b8d82c9c3d8e7be0b988c5ffcdc223bb10fd9831cc3fa60e330fc582eac3e563ec2b288c34943f4a3f7106b585dac3fa60e330759828cc62c20930bf08c2c9c3d8e7b60b708d3c8412614e118592823b42fd60b1b0ff585c6c164e1ec7156085e7410c60ca304d18c0e4b1820c2515a75304610021fd50bea8370466e144118bff88c4c14062fa4b408c20043faa2ca50bea540463d9a3a22b008c5ffc5f4a0903053185ffc146638eb1552838cc3e062664bdf0c233455825a20b5f0c7db414c617ff0fc58312c5e4a1fd3071982cac1ad61fab04a18380c12063c24bcf0c21d41b5a0ce2b4f0c7f4c3f167ce0b8f0c298c2ffe1f4b06b58338c1b5a0a83043a53b86105a0cb4bb70c23b419b616db0ff58386c167616c715608d81415b20819198c50b867f061748be70c38543fa95ce18400834241a4a17ff0fff87c0411020a910748826441b220e89053385d9c102e0917074b8365c3f2e0e57050082c0410f25b60bdb0cab048c415b61869283964da4254a13eb087e9456ee3f70beb0d65849ac26d618f668259a9ac30b253f5082a14164a096705e992582b2c30b2534b0c39e419cd4961860082c241a4a0b2507318bb2cba8226733e108e88c489e0e1b0484838242e9254410b5d82eec10f60d7b0fc385d1c134e2e511d7685ca42de21f2905f38279c152e09e50fa0835b42e0a0a9304628e5b41a420a2106098ce74136a0c3905298388c17b208553cd088c64114a0e31075985ecc3fa60b330fa582cac1ad60c6b162287ed2f34317ff04458322c3fa60c3305d585cac16d63c44bf50c2c942e2e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcff05df835b411ea0d470ba387fac1c3617eb066390de296f37d7926b48ee7c1c364379868395462faf379990592575e6164a0bd33e5c9c5e4142e0c37054f8357c11be16f706349f762e2f30b250476919e4133a0d9d06ab825dc18fe090f047a831a4b47146798592961e411ea0bf7045b8253c192e1edf0fdf831a4f7b15c7986058382c18660b33072582b2c1a6a242cbc3ccfb84776158798592823b41cc65bb90bfe8200c18ae0877048e85b8c3f7e0a0f0634920e2cf73080104c08a7242fc15bb9860082c9411da79b9060a82854162e0d370f6f827dc18d24d69070d8341c19220c34bcdcc2c94fd720c690bab82ddc17ee0d67379c8d082fd735b3921ec95ae2dd730b250b5c829941b7156b9860082c24164a5bd9064b82e041712793906b354ae6588a2aa4b15cc7b4415a22560be5cc2c24164a0e6306e682f34132e0eb70fa782f7c3efe0cff05df87fdc11ea0e8507368351cb5b21746b79cc336c2db61feb070d8381c143616c72a8c56ce618020b0905928350416821fb104388292410ee0977045b85d5c11ea0e85127483022f2730e8512748324415fa7e99048497a641c36174704d38e24416da31710b938306c18b61770bd1cc2bf410695a3987428c614164e1f270ff58386c2fd61747142f85db43e5a3e84ba1cc5eec3f761feb060d8351c15b60ea72b10520e61d0a0c91057e97a64155e0b25073c8abe47d0a0c632eac8288c1c360e26bdecc3a14d9b15bd9859294f6417ee0e8511ef54f66773e211f2f2c50f669bb20b24beecc2c94f3b2178f26ecc253c16ee08f507428324460d179d9b0ec85bdc17ee08f51dcf8847cb6b161d9859283a14164a7cd905cf823d4145e46d9073c919428db30afb0f7d96b663fd60e1b0bf58a17cfd3152d985928324414f23672be6cd35c411ea6cd9864890564e9b37c21133997504a0222ecb070d8382412121f87072385d1c45d940d98400834243e5608ab071982ccc18e60d3304c49ed666b820980adacc5bdc141e0b7705fb823d4bcb16359859287ffcfab30e79045757566161216db0ba385db416da1f2d0ba48fa143e520c6307048288c16b60c1b051350566164a0e79059757966e6326698b72cc2004b1321f6cbb2cc2c241cc60ae30b9691d041ad95a59860082c9411da175b069d87cec2d8e1f2733608dad41c12179d0631829e41bba0cd905b09a166140a0a58a42cc2c241cc63ad9058885fac14360b1b30c887fac1c36171b042d8356c1a8e0b2704d387b1c18c6086306099c8842e5a0d6d15b5836243e5217710604596661cf20b0ea2ccc3394f33316e51e0082a9c134e71998ff58386c1c0e7fa8a0ccc39e4145d7e9986838be7abd33092d064a85db4126a3d710ba359a6611ea7c98a34cc2c943ffe0d8f046785b3c179e0e4f047a82f4cf9333b9f26b494c641c360d073c8c552661cc60c6304318208c6ce1589985f285f943fca081505f690462c13317eb050d82c6c4fda1feb070d85c6c164e09a70f639e882f6330b2507318274c2da60c12b98cde864a6330a1b1f988386c2db609a715ef8e2429a330b25044288d72aa3308ed3d0c8810cf2330c010476824d41c6a0a95074a9846676be179ca08cdc864b4323bb10439830cc11960b25053c9b9a28c337c690b6f5e866b9120c00ad0cc2c948ad20a790bd75c866d5d26c190f7b5886650be08f5050d8386c9ad16c19869293fa43f4a0da91dd887ecc1ce61fd3059987e2c175608eb05ea8337c9ae208f52d7885b7a9fd351e923f4823d47792285ea3f4c5ffc19be0bd50fc58212c18962f250fe9830cc1c661fb306b587b2c1b661fab1fb8834c4126261e904a15a7a61a120ac9046485fd2a3d348690b6f587a61a120a630bff82a0c3da20ce304c48244c1c2608c906065eba6161216db21705aba61a1217bd34b485b7cc6d21ef727349f08475b21f8b04258312c1c3617eb058d87f4c18660e3304d387fac2e361fb30f65836cc164e1ec71dd8834c412620863063187b443d86722104c48f5ac6d4963698600823d49ad20e1b050d972229ad316db0ba38269ccc423890a2b4dd5c413a229d90fa55a5a6166a7c691dd887bdc3f661fd30fc5832449cd16e69bab885eba9cd30cdf06ea8eb64f84217eb058d8386c3fd6171b1eb58269c164e1ec723105f1a6d8d24868ae34c7d2ceae16c698592839e41c5d7469857a9cb0475dd6469873185d1c134e2858ac34c386cd0d30d073fd4521a610625fa8b834c349414c6086515588ad42ff5372a110ec57ea62ffe1783232482384d4924da90f7b8bb2c4ce65d4115b98386c110e1f870ba385bd4812217bd3c10536a615aa0e2f2514986a47ee20b6b0475830cc166608cb073991d22c35317ff365485ebc13a209833ab887d2c11960acb0fe9830cc16660aab05d582fcc1c160e430f6c85ce412b2097cb654d62a416d608eb061982ccc11960e732da4562a6b4521f4b04658332c3fa60c33049983acc2d96082b043982fac1a120b090f7b94484ea520e1b0b6d85aec10f6174704139852413120c29127385d22ea530a630bff87ffc2eb616c70f938fab41212211f06318388c18e21ec3314499924101a0ce30ba682a0c1d5a40410629568a676e64a48b514c328c2f394a2986a582d2c2e961fd30619824cc3f661f4b06b5826cc2f560b730b759d5c47ee217af253887bdc1a120b0928909572413125af1061487b442f7a24e70bda9c7842e9209ad05098336c2db609df0ff58386c6ff6502105c38351c66dd55c9869285ffc3e920e51071887d44cd920e1b0b6387c9c423e0c6338f887b0c12060d45051682c4acd930c01058483494164a0a630bff85b6c107616bb043d87bec3f0e174704139c1242e920ce306128cd141426090306a2828b4cf223899163a87b24162672510fa0831c43d8609953ec051d26eae217af2da4c342416120b251fb78386c2db616bb043d87bec2e8e082730a48262418521ed10ba485ed4168a0aad04f282894b1816149858482c943e920e510ba4832d4184a17cd1f77599261ca2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc850fe9830cc1c660eb3068585b2c14560af306458232c18e6094b1dd895e541a6a7b9507189a154199208c92b425a1563ffe0e2d05fa82c942daa2be53ab8831c42ede0909053c94042af2b0b25059a9af14b8a17b958592830c413a23b130bb782a643e920a791d11951041c120b1f0fb889a32ab2b2845398a9ec54bd2a3bb10fd9831cc3fa60e33068587e2c14664494af4ac5ffc992a17d3051987f4c1c660eb30fc5836ac17560c730698824c42faa6c9506da8340c18856c95af5883422992b5f15071985c2c189644958fea82004a28a080105e085f0419f217eeb04ac20041a627ac5049857c5610020db30639824c415a20981148b98512f62b09bf06489ac56164a6bc53a6c5cc562ffe0a750bba87dd410fe40c504df5b45610020d313afc824c2aa2b17ff053a87dd49ae209beac8acade492296915847a90012922b080106849509414ea76a504709885413620db105d885ec4151208d7071b82edc18ee4a15870085c042e124e80b10ac303c15ee7414be0ac36bc411209d10f9c53056f02a0b24ba0ac34942ffe087907079ff92f02b0a7915b9899cce44a0e1b258285aec134e71a4bff2c3494e24a63e518b087e9477620df70fd9823d43fa60bf705d59c482e7cb1f6d1e5c85ffac7cb0d25059285ffc10f20b7704fb9c49479d2316106fb823d417ee4ae50fbb829e4d1ca17771fb782bf44ce62ecb070d9c8942d7609a725829c69419ee1705047b52b9610020d09069285ffc13063ee11c68827441c620e51052882624cf7209c507508cde2d1cb0801069282c9412720a7938b283294134a3f7106b582dac15fa2b7313398bb2c3fa60c33070d9c8941a160c8b0b5d8269c960a0c6307119c6943d860cf724d282604158216c10b7c823dae2cb0b09069282c94e2420bab0bd5821ac3fa60c33049987ecc13160d6b057582e2cff4a0cf70fe29a19410ca17771fb78386c2db61efb181c8279413260b45177785f12d0cb0b250522827943df60e1b1fb785ddaff4b0b25057e8adcc5d960e1b391292c1418c60e230f6197694148a7d0518a183094144a0a6d2dc0576961a120d25053185ffc10ca16c50f628262419c60a2d1eb7526966dde0800b8d2c2c941b321fc51d5c83a8c1b460dd928e094b02ed4b31d1335255a96fe0a1f6cb352c2d5c181e0e0f3b9256a9657a209d11f6852a962ffe17d3069987f4c16661f8b05d5822ac7d854ca58527823d4129d54a5853185ffcc0225f250fe983acc1756457104a1839cc9682090317e857c963f660d6b2d2253c969b0a2bacbb92c34942ffe0af738928d694e64a1fa52592d6fe477617325853185ffcaa4a0df7047a82fdcf3e25a251fb89c912aa4b1f6d26089a0442faa0d31062a89d441d6571258be9828cc1a662aa50fe9838cc16660bab1ed25d8961b5e208904e8824c451121f38ad12d84c410016a258bff9b7e41c85722585938229c3fd60d1b0663822ecb1096c25874f961c41b3d7425afc882c92a84b0b77057b9c092884b0e1b3c12c5b1c3e4e2b5eb412c7f4c1d662c20b812c2d5c97895025bfe2980961c360a1b29e25ff163df617471c4882db416120b25073194bc45ca217531c6c5af161cf20eaea5e2c383c181e63c4a9e2de864d0d163c5869285ffc13ee08792d6287e947ee20d6b0bb587f4c1c660eb30fc5828ccde8a5ec506fb8ef24f4324f44af62c20042ffe1f753288834c43faa17d53d62c3704e5215ac58bff9bd149e8a64453d0c837dc3eea73111e1e82b44918a17d306998be943fa60b330fc5822ac7c4948c58400826042e2a35a50fea50316773e6d852f2c57d1677624570b7a2c23849e8b0b2532229cd141c367e9915b9837dc14f22ee90fbb5cd16164a45f9117882fdcfd220df72922935161cf21776baa2c300414361f3b068385b1ce5421f4136c298c1419b15145a08282602c28b0d090bff826241aea35c0b722c34241a4a0a630b9285b143d8a7c4504c45691614c617ff22b89c916be422f08a922c2c24f4325ca134345f11653ba0ce2ae22c2c9414f21faea622c2c94e88b0e79053c820bac88b0b1b1fd48bb22f08b659905925611614f24884b422c7bc41c123db10702541161a4a17ff04818251440795f85aba087db2df0b0935071a91e142e420bdd308c51e1618024b85046c87d843e814b8584769b614126a0e35046c836541b7a179cb6c2c810c11d94d8584d198262eb0b080106508268418e945858bf58286c16361feb070d85c6c164e09a70f638ab0418c63e1f043153a1614c21f40bb42c972410e55685847c85fbacd0b0b0907048913cea095a85850d87cec2d8e5884b942c23b41cc6086306318224c7c3e0c133514823b41c3a0ddd052c87d62f10b7b1904f25621615b24e510b6c52216164a1fc515b854216164a0e8506045021616c20a58bf82c5f54d0223ca4b782c7b3416ad4f05859a91412ee0b0b250fe282412ce0b1feb040351c162ffe09751ad290412d60b5d050bff52c16164a0afd05428218ac60b1f61071a50c16198e179cbe82d341416495d05873a9c482da0b211f3c8c53416150a3672ba82c5ca42e9155059dcf8ab04ef8145058bff82dd4a0e15905850d87cec2d8e360515609394415b141058bff825d414aa17d4b702c9d244c594e0586488359aec0b0b2506428fdbacc0b0b09073185b6c2e8e342106e682f341cd95205858482c941cc6480506e682f34880a48f904b683394cbf14405859287b9411ca65f9073652016164a400504729e3e4684140058592823b4d1f27af9067285df419fa279eb3fcc2c9418d20c85070456fe63f660c73073987f4c1c660b3305d587cac11d63c44b6fcc2cac1ad62c44bafcc270417420980b2fcd61a42e8d45f984d3913e2f3f30c0104768381c160e17070ff58346c2e3617eb066387d6c19761f41070482d8440860ad8bd7cd9a64a6323c0105538269c3fd60e1b070385b1cf2315cf9861a8381c1a0e1feb070d82a9c89f33c0126b45e3e619b671990b6d5a3e6a6324b78a47cc2c241cc60dcd05e687d3c3efe) (ReplayFast.packedGroup 6 0x762d0f87829e47a120b3b0f9d822ec3fd60e1b068d82a9c3df61f5b045399fe412121f7106389e3b4194a09a505d287e947ee20d6b05b585dac11d60afd063192c143fa60c33071982ccc3d860e230f9983acc12e60d0b06458242c1ce651710ffc8f8e411f20c8ebc76c3494e2420bab0bd5821ac3fa60c33049987ecc1ad60aeb05c58eec4161e0c8f057e8318c960a1ec307118eae41d1e17052ed283914128a3742b6b6cdae4ff894d6dbb369d5b6e24a3160aab6d3334129e596d2a5a93292b2db74393b368bba4916a4f21398892a943e1e1f512d9a909b4dd71766daebc8293aacdb0c010692823b42ffe0c15050a838dc113e0a3f043c9b1b284db3bb10b818bc9486696c6d9ad29c49490da0adf2c369333411c277acac36c7b7c19224faca436c349462c247052b529bb34aa4a4f2104d4903629f5b08f52e7c5deb6164a7e91300882b7c79d20c853b1687ebcb88a41ad04978349415fa0a3507038341c160e1feb070d8346c154e1efb045392c1475720c1f0b8282bba835b0d252f9683294134a1fa51fb8835ac16d608eb057e87f4c18660b33051a87ccc1d6609730645839cc160e170728b88346c2e361f5b0453832ec1c124b05056c87dc41c460d990ffc8307abe5b6b053cd082eac2f56086b0fe9830cc12661fb306b582bac17163bb1069282bf4146a0b070b838346c2e361f5b0453832ec1c124b05063182b643ee20a05071187b0c1c320c1f0ffc85c94bb49762dbc3c92b92ac5b0d25059287db414c617ff279a9bf343dfa09fd047182edc10f20c43311a82eac18d616bf0fe982ccc11ea17d30fd985ecc2f7e3bb12d1282384190a51352e285bf3663a2630d398696d34b79a47cd874f83244ae195bcd8bff9bb34f9424b2529e6c20043eda17ff049882b443da240d920e687f4c17560e4316228220c11d60a1d0599910441ce66ccca0e6c20042fa61fb336665bb3610020d250bff82b4c3f4a3f711189835ac11d61fd3059983acc1ce60931056887b44d99b614504c0533361a4a6011306687e947ee20d6b047587f4c16660eb30739915c2c19b0a630bff9529477626f4d8fd9839cc96821fd3059982eac11d62e04ada6c23841cb2570d142291234cb1a6d4d2ebc8fba2ba9b0ea133dc5b53618020b0906928298c1cc6244f2ebc87cfcf8422ecb1d1197504a8820e1b0484838242e9266851d768287c1c8e174704d3831c43e5216f10b779f414ecb20d6d0fa085c14148a0c130be6823041326478d06718370cef1a6f8d061985eacd44a1fd33fc6c23cc1a162298b7c6c33cc16162298bbc6c5ffc71820a0338c051e363eda17ff06b585dac3fa60e330b6582eac3e56094307218220c143a0e5d04ae82832cb1b0c01058483494194a0ba51fb882dac18660c8b38bc87cfc7dd2244f3e108bb2c74465d412a208386c12120e090ba48ebb4143e0e470ba385bc4ecb21f411c4e823041c4649a533dc512361a4a0b25059a982343f4a4ae53a2297142c11b6b0505d587f4c3f663bb1257293114b8a1570d859283a7c190a0c2f073c9d362d61b17ff04c185ce2e61b0b3706489bfd2c61b0ad5040099fd411c20ae104f09bfd4130217d30419828cc1a661fd30619838cc16660d0b05d58302c1916176b04558a1141a120b09069282c943eda0a63295c83614170a17850fc29f05414f2244f1d1197504a88217490484838243fde08ef063887dc413e2170530c082fe4613e179eb7fac3424164a0a890642958d2cfeb0801068482c943eda17ff278299bd413620db105d885ec415120e010b8085c24190a70811ad285f5418aa0a1d059587cac3fa60e330b6582eac2ed63f7104a18390c5faa2edeb37ac34241a4a0b250531952d4170a17850fc287c2416c60d9f0642971d4174a1fa531ba8eb64b1ea0a793b12563d616127c2112278e88cba820e1b2a2085d24cff20909072385d1c3fde1f710b78827c4ecb2389d07118a1248b6a0bf8b1bac20042fd60a1b058d916143fd60e1b0b8d87fbc164e09a70f638ab0418c608630f618388ce44228490fc58212c18961fd30619838cc2fa6088b0f65838ac1b660bf90698824c41b42224904c0571d6164a6475053c9e6d475b27874b23ac36bc60627c14bc3ac2c241a4a0e633e108913c74465d41070d951042e9267f9048499a1410f60e470ba38269c3fde16f104f89d96411de179f1c4e8304c2e0a290707118294c5092231922daccd443f1579b5859287db42ffe17eb040d8286c16361feb060d8386c2e360b2705238269c3d8e2ac106318218ce442179f1f4c88264520e0e43053c8220c143a1f9d2708830baa96b48b5255293c84b66a3bb11ad290cd2916b0d250fd28fdc41ad6176b0fe9838cc14665734a79acc7448e6a6d34ab9ac3acc3f164334a39ac2c94190a5d34ad9ac7ecc18e61fd3071987e2c3e5656a4a19ac7f54c12a17d4ae9ad911475b16d35859283214f46a4935052f9a4d4166a512136125a4d6c7aa0d9ea49ad18d4c26971358592944d61cf20caeb09adf8d442be6e34bf1ad8f54a2421f3eb71ac2cd47dd25c50bb1ad804479d1563584009df541a114635b11a97f52f46b0b090bf589fa47e621feb0f948cfeac46b1f6d053185ffc3dfa09fd05db8310c17561fab0635881643fa60e330599827843f660c4b0bd98e9943fa95fd5840083424f7aa77d584d8836c4176217b1250a5ef56fd222cd131ea82c94b8a20a79063758f56773e45f9070d85d6c14761f3b0f939575612120c010592823b4cd820e7915609696410c60e1d04de833641a420a18b76ac34943eda0a630bff82d0c2e861f43046185d8c3ec60c770be782cfc2dda0ded06b1821e49aaa0b0506d282e941aea675506929835475b245852eaa543562e0a17eeb06ac3494164a79552d5285dbc14f2244f2a2097552ceab08e10bff9e55462c209e10be9881643fa6094306d595e541a055d558bf785c14163d4d55aaca82384508a551528aa9e556d62a09beacaac34942ffe098304e287ce2a2ab0d09059282f8462c20ae10be9820cc1466))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8550609826341ca60dcb06b687f4c2f9a16cb0ffa5108e164a0a792c825608ed07a45dcb411c7ffc1a860dff04ff83004164a0bd318c282c9c114e0ca70ff58346c2e3617eb045d8236c121245dd0bde829e42db20ad9069095942db8779c306a1829dc1a7e0dff1ec487dbaf3870801059287db43ffe6d4305f285f943fca0815051b8377c2fbe083f049f834043dda0bed0bd79830c2f7a0bd32ede971a43fa60cb3075985b2c7ad668c3230c82cd413a20e3134f482542d1873bb10439830cc11967570b061c2c9414c617ff05e99c00c7ad609d50fc58212c18962f250fe9830cc1c660e8306b587b2c3f560ce3121889842da87554326a1c2c9417a66942aaa1c7ffc15fe1eff04db8f62412dd69438400834243ffe738304d8836c4176217b1055b826dc176e0c77070085c042e12724327409c00c62d57243859285ef443125dbd059585cac3e56316b0fe9830cc1c6616cb04658252c97060e15040687b0c18c60b2704538329c3fd60d1b0b8d85b5c2fd60cc7045d8236c1cf23c6aa5c1df9f4eb797383840087db414c66c030bde96ff4bffa5dbd2cfe99c0c3dfa09fd06fe82ff446d60d6f070a9520c62c272830fe987eccd87a09b306d9830cc1c660b4b062582ad41baa0a511d245ca0e1d661f8b06a588f041baa0ab533248255414a22560aa41c34241a4a17d30419828cc3fa60c3307198352c17560c0b06399992472920989065285b443e716703868487db414c64e3d05a185d0c3e86176f1bb5838549c0617d30419828cc3fa60c33071983acc2d960bcb063982fd47762082d23388af043daa098d071482a329c070b252d018f6843f661fd30b659480ab4070b2504d9830cc3d9652038406831c41d5e0909073c8e88ad8071fff22019a00c15fe1eff10515100e2efe08ff1668839bad007621d1f759c00ebb7a35bb15605800e3ffe1eff12f0825babffb1fff0bde96ff4bb7a73fd057f87bfc5b12096eadfec5dfc11fe2d8907375cff6b3fa55fd3afe834cc166608ab10c4823fce3f975fd98b0997f2abfb177f38fe597f6e3fa537d047f88622b3fb0a6f06bf839fc5b1171fd8fb68298c10aa4d7d18b094df4b5fa0dfd06b79d5c48ad208cb15248eec2b5fb0b250fb68298c2ffe21890ba187d0c10fe176f1bb58260c13a258fd0532839e49cfa567cac7ec3494f8425011070d8382412120e470ba387dc4ecb2098d192e82f2c2f960b1f0619838cc158a0bf305058d982a6fb0b2b0f9587f4c1c660eb30639920f29afb08330519834cc18660e3305998232c129608ab3f3e9d5c41ade176f10c45f9f63eda0a6306fe834d29cfb0bcb38e092ef2acfb0c010584823b41cc6098d054687dc4155a0e0906ad85d6c3eb608db0ff58386c1a36171b074d8336c2fb60cc7055385d1c11760ca706b68318c10c61f2d0b9685d2418260aa9065185f442f3a096106ee83362977b0dcb05e587f4c18660eb30439916f2bb7b37fb1add9a3048c4175bd865b8275c10aa7570a2decf684105d79bd8400834241a4a0b250f8083a4413220d910bcb87e5c14ae0b0110c482f4c1656172b0fe9830cc1d660af306458232c10620a31071887b54114a0da534b09f084a0222ecb2ea08386c1c12090904438391c2e8e7fc50fb88ebb4967a08973b2c9d5c4673a325d054c8388c3ff20be6a59ec5ffc2f062fbea99ec7b64b2a9633d86ad8236c3fd6171b066382a9c194e5a20aa9ec2cac3e564c3d04555e4f6b07a3c00ac9ec2c242db6174724ee5c4f6180208610404584f6164a0d2d05368eaf418ca0aa8a71ed5d7443120b2b0f95822ac3fa60e33059983acc18e60d33361e588f618660933060587fcc6cc16c3d98b097d12987b1fd3071982ccc1d660c730699920f2b07b478104d35a0f68fba2188a41eceec4dbb9703daaee835b2a07b0b3b0f9d822ec3fd60e1b068d82a9c2e8e08a72a4c835b28fbb0b2b0f95822ac3fa60e33059983acc18e60d331dd88c584dbbb0931148b9d77615a240d8aaeedd0942e9165dd84709b9628bbb756d2de65e7762f2e0a572e705a7761d3e5bcca4eece6c41ad971ddb0ee83002a3bb7edd05b658776126a17210b6c5fb762eaa0c6caf6ec2c243e4e0ca71f428386c2e361747046d8c3e2b5bb08ed0bf582c6c575a1feb0b8d8381c3d8e211f049a838d4152a1ebd0bce593761ab61f5b0ff58346c198e0b0736825c376164a0a790737583761c1208bb068d87d6abebb0d5b0ff5831ec16f1775dbe5094f32aebb4ccd30088c5828ebb0b4d0bfb5ed76161216db0b5d821ec3df61f870ba38209c873a1748aeaec20043eda093d0b9e87c64554a2f2505ea85f041301695d859282b54b4ba0bd32b2e5857617560c6b0fe982ccc2fa61fb30bd997872acbb0b2505429af14e9b20e0ead2ec2c94f8ba0bd3059282a14e26a74d906075f176164a6d9d05e99547298bb5bcd3b1a9c5e2a8bb60111e749333288bb0c0104768286c2eb61ffb05038341c2d8e78251f56824241c12211f2dce87d042ec20a3504ee85e52b73b0c0104768360416420a350f5e83352873b234f05925f67616b2411d06ac5b6762ffe0e5918ae9a454f33a17752cce5e67682b2691caccec2c94166a6a9d053c834942ffe1fff043c8f41c56f2174d06fa97144191a17771fb78386ce8a16a9d8400834241a4a17ff338e826c417620e0104eb85ee413066b0505d585eac3fa60c3306f98202c19e60b0b0692827443db21f39179c8375c2e4a4581244059c761a4a17ff318e821e4c19a2b793b16971443eed631d85dc93472863b0a6337a685ffaba3b6bc505925b476ae620b24a68ed3334ea3b762d2622554768f9a0af6b28ec7cec2d8e21d936c295b02d23b0b2505fb83214b8a1511d84e89ac32c23b3ce92fa2504761002271f0fb65787679d23bb12d1253876164a0ce52fa055876164a0ce51e0082a9c134e0da70ff58386c2e3642b0b10ec2c9417a60c01069282c9411da17ff2c8a9bb5445e2566d2b16823a419d208d705c787b3c10f2556d0470935b4fd22601105278f3a4190a) (ReplayFast.packedGroup 6 0xaaf04d792fcaf897410b070d8366c2db60bbb043d87bec3f0e174704d39812ca09655f31e005412ec76674d8b025c2c24164a08ed05318398c2ffe17fd0ffe8200c3dc6448b304587ecc10e60e730fe9830cc16660d8b04f5823aced160cc5063287f14184a0a39068f85d247a7a17c9043182fbc1ada0e231d8082ab46a4a0ce2bb45c300416120b250f5c82ae413ca25070fa882584168a0b290454838c41c120d6d04288356c529e2fcd1d305122e164a09650bb287ae414721f510428838c2c1170d09058482c949fe60e310fa887b443d720989061289ca2f6170b2504768398c1d6609b305d987f4c186609330fd9835ac3dd60aeb05c5957cc97e61ffd040187b8c155e0bd320858386cfc15410b9edc83002fc170b0905928366c2db6087b0f7d9b02c13ca25070f5c82914eba60b29068f83824bb4a08db0f619f502d8170d09058482c9414c617ff066287f14184a0d1f0ba48f4f43e92086305f7826241c463b0138c853fce1a120b25042883944147209890632830a44a0d4bf3ad428386c134e3c013a6c50fce2fd60b1b0ff585c6c16761ec72ee9557ce164a0bd331d9517ce2dea7fc4bcf9c24e45b1270f30759826cc2f661fd3061982ccc1be6080b059582c2c18d61ed90f669abccb5e777d30bff5abce1a4a0b250fb682f4cbaf278732e9987afca022090904e89ac342dde0c712239828f41c8a5b53050e5c3ce3d9a0b2530b982f4cbaf20cbf040085ffcf7a65d3338bc87afc3e2e1f3f15b98e88cbb7a0e1b33fc8242413a20983072385d1c1c6209313b2c8330464ba67b9050f83a8413425c791356585ce10020d250bff8274413060e3104988394414a267b907508268488e61fd306c582eac14861f350481890b4e0d20acb0b9282ccc1c167d00a239d5acc1a1178738600823b4182a0a15062087c7415be0a35070382c1c2e0e1feb068d85c6c1c761f5b0453832eccff24b05342c82b62a767092528e058ece18020d5718c282c9c2e4e1f2704538329c3fd60c1b070d8346c2e3617eb066d85e1c3df61747045d8236c72da0ad917c299fe2ad671fb306f98202ca67a0988ad59c20041a4a0b250fb685b9414f20e79399987ecc10e60c73053987f4c18660e33049983acc15e60c0b051987cac3fe62189041787cbc3db20d2f0f669c5e413a25a25358694ccc1d420a3d14185ccceea66082ea999c20041c623e01052897532ba670e6305f19af4c1b7d753384d7820041a120d250bff82abc125e1f2f057387b34bb7a172f3c199d0cc1a5e543338bc826248ce209c50b68826b413060e31052899ee4154209a11bd6834a4199609330fb95d0ce15aa6dc2aa19c34bce2f20e511a4c5e0ce2ffe0eb30bd987f4c16660df30595831ac3db2218906979c5e4efa709d104c18bce412060a42bde9c2f7c15be6bd38f669c5e297a70a8307568314aa7a70b09059282ea43f521748aee9c23b447f62d390b6c5d74e1b321ef1342297d741c1179d3869282c943eda1fff07429cd8c157e74e3072c82bf4bb7a7c133ea9822941d4a0da51dd887ecc10e60c730fe9830cc1c660d0b06458242c3e567353063891d4c12de0a791d118bb2c1c1272250fb892c1418c609ef071187b0cb6a608f9050e8f8e4147a1ff8a3a9c2c943ffe4d52ada9c7db414ba0c5d0b7c5cd4e164a1fff04849f56474457d53859287ffcdb264d53849c9f564e2a555538600823b41b020d21066c826f414b14953965483492e2a70c010584823b41cc67c2113398e88cba820e1b0704824242d760bbb06bd823ecd4260bd937c98acb441d64b050631835c41ce20a21069082c8448ba2645051a85ca43fd61ebd3e828331c2f3a0893056e8cd3adf270c01058482c941cc616f106f882d842e920ad906e4822ec13ca0d1b04928229c12a64b04b6c9c300416120d250592823b414c60e630bff87ffc12de4423053c8386c4ce63a23176597504134e0e0904849c8943ee20c7125828318c13de0e230f619a84c982a0e1f0b829144c86261f41045085bc42ec20b610ba4828d415b21f4906e482774167609e50ff583314144a0cc7060985e74142617dd1b89838cc18e6176b06f59c6446441431386b8839c4b73a670513225344e18020935071a82c8462694513840083494194a09a51fb8835ac16d6176b0fe9830cc1c660eb3068582bcc19160a330b7c87fe4eb826d14b509c30042e0e79f90b8d83484197616d8be09c300416120b2504768398c8bc64423053c8386c489e3a23176597504134e1749070482424cd0a72250b7894b64960a0c6310758224c1ae20d2105908304c4c8a16d9065187fac19760807066385c6c2f3a170718a75178e100217ff0fff825bcc0063ee11c688eec4e5c6098304e89d8b41c620cc133dc826841d425c791c709ac3454620baab971c200447820931191083344f6b15ce3ade69c49479d14ce38f689d772e9c70b250b729ec64154e0ea704d38369c3fd60c1b070d85c6c1ab60b3b049d8286c2d8e09db0704824249a320c0122118ea7450824084b9b1d550c127245dd069282c942ffe1fff0bde839f418fa1fbd10c482cac2e561f2b0455829e488461fd30619838cc16660e1b0759823cc1a160af30645831cc1a6609a71dd88c584f63209311d118bb2c3ea20e0904849c894752a1f710638827bc10c60c63070f8388c3d86170527d18c88411a216c5116253e8e1a4a0e451ae088a62cf470b250fb685ffcb646177f057682f4c8e4617bd073e976f414f2501113398bb2c88465d41070482424e44a0e1b0fb8831c41bde0863063185aec10f60887072385d1c134e7fc5071187b0c18020b09069282c941cc617ff0bc185bd4ecb271a506098b674123e0a5304a987d04523a170504f28230416520a4504dc83864df1a0c33064585eac3ff20ca51ca451c8ec43a700311b556c8e3eda0a632c1182d0c2e861f43047f82c9417a60b25053c940445d9644232ea08382412120e1b0fb8831c475da0887072385d1c134e7fc51bb5835fcc43a17bd39128218c1cc617ff0bc185bd4ecb2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c212db59386abcf717ff0bba938f41bed767b965a8847aacf717ff0bba951728cf70b25053c96212b4f76ebb058482c941cc60b490422831142f12084904f185bdc18d20bd3074296b74fd3264dd070d83824121217470bb6824b4bf757fbb8fc685e8abf770c01057e94b64cb760e07048382c1c2e0e1feb060d8346c2e360e3b062d8229c19764b050bb89554c1a420a05066c596ee18026d05049a838d4198e0ac7074a87fac18361f4106a38291ca3b96ebbab5d82c9415ca5204ab5dd1aec91f24004a35dc2c942dca5204ad5dc7ffcbaf216fea55dc5ffc1aea5ce2a95dc324416ad62bb864885bda857766053e5dc386c14367a18b65dc5ffc11c26219100c9b962c9770e790f6b512ee2ffe0d753cee562ee1d660c73069285ffc11c208791dd8900eafe775b3b075887f5cce760e1b04d391ceace770a1b3d9d51ceed6d67b3ba70d82d5ab6770c01058498e6c1c3616db0f7d85d1c134e7cdb05938329c3fd6171b0bf58331c11b67fdb309d87ec410e20c090bab584eebc760985040b93f6abc774e1b057b9d0ec12ce463b06fb598ee1926224ea31dc383c1a4a17ff043c8303c3dee36e910c487ddc1156596b059982384a4d5743b859282ee414f20e791f748259cba3a1ef706578b624105d603b8638820a280774ce304985ff6ef3ba67db04c293f6e193e1f5f342d8267acfb70d250bff9af6c10f243dab5edc20dc126e1fb7073b92e6c2e6d43dba88d9666ccbb608e1270d94c6c8eb60df6b2edd046cd536675b34ee5676ee03651dab4edc5ffc16563ba50f955476e13e20e08b0edc35ac16d6176b0fe9830cc1c661ef3057987cac16b20d5913a498dac13314adb8fff988742e9a082b3f108f41af9b76f9b3a6d8267cd6d6429aba6dd136c193e6b6b2ccd5136e91b6081735b59386c12cd48dbb06d82614d6d66a9ab06dd756c2f7a2ac10f6385c6c1636711b342d99d6e9c36475b869285ffc181e539ab5adc298c3d922bef04b98fd046661435b858494ecc2e915d5b84318318c1546455b0faf9adaca235455b869282c941cc617ff342d9adacf6c24e1b060982b1c11261f1306078306c1ada087919c48361c2f1a1f8d05c687ddc8bba0a7910c4827942e561f2b0662830cc1c6609eb063985dac7ee25390b42dc3494164a17ff04af9194410f20a791ec482ebadf370c01058487ec410e20a493db08331c3fd60d5b3c8d52e6e1a4a17ff29cdc21e48bb9639b869285ffc1436175b0b6387c9c10f25c9b34cd824dc193e599ba70d87bdad337719b073b9c46ae3375f1b060082c24ca36629b10c482cac11561fd3059983acc1a664a9b04c29aa6e9c360af6a54dd4a6c11c2471aa94dc8444a6f9629b84cf90a6e9c360df6be4dc31843e815c9bbcee9346c11c2789b04cf85cdce0060df6bc4ddc26c126e0c9f380187bdae1375f1b378d839dc3ebe7003070757c6e3f6e611ab78dd0c6ca636471abb8dc3494194a2aeb1fb851c6e5582442304318268cb4b233890fbb54c6e130a7003057b50c6e18020b090fd8824242ead4d1b860082c24b236651b8fd8821c4f23750850bab5646eec36611b3f0d9c46e3ebe511ba70d8383ac237095f208dd386c181d7e1bac0d9386c15ee5bcca70dceb64e005761b840087db417ca17e50f8f8327c107e093f0f768337c17aa1f8b062587f4c1c660d6b0fd58fdc457a265dd221185ebab03709850faf96f329037236b0b5f5c06e18021fad04f894214149a082127425bfae3eda0d17049b87c7c107e1eed35609e4f4cbb96beb8fba9177297d76d7105925cfae15fa4f253d0c58fae19b616db04ed87fac1c36171b059385b1c1b4e4620a2f5c2c24164a0e63057e82a14edc243f339128fdbc68424b05070d9ed74154609a706c496e04182646210bc68ef0cab820cc6a975c3004164a0cc7056385b1c3fd60c1b070d8381c1a8e0b270fed8301c134e4b05063195264b27a646906b68389419460e0d051a833542ec20d6105545edaed2ba621cadb5ca3c4d6d717eb058d87fac2e367e10b1b5c20043eda1fa10f8c82f543eba0a1cbab5c2004138217e8b2b5c7d6456226604bcb5cb1041675596b95609c892d2d71ebf047a87efae2d70b25073c829e4105e7a6b075985ecc3fa60b3306f9831ac3db25af2bd35c34c412620e51052898ae2e4d70e7904d7549ae1a66537cb135d54f44311426b9178834942ffe786b059a821e410627bab057e957caf0d70d250bff820c410f27bab056a975e2c0d70c0106ad87d6c3fd60d1b0bf5822ec160e0ad938ee95942f7570dbf34119b70ad7570801058482c943eda08ed348a821bc82160e1b0b6d820ec3df60e4720558291418ca0b450ba28c0e42e9216ef3d74821b4125a38991d11883ac565a090904608218c18c60c7113228328c3d861feb066385e743f3a6f8d06198232c1d56097d0fee830f4ff1a1fd30be98292c13027e7d1216502ae164a09e5051283094b7025dbd15a755cae180208ed060a8285417be0e3f0f6f93eb415bd532b859282d142e8a7b5d3d748343418c54d2b860082c24164a0e6327a582e442f221f9106a48315c1aae0b890fc487b9c15ce7605070d82eec10f61efb072385d1c178e09a724428f0042fce482b06328c0e43d720a5306a98218c770608a70ff58346c198e08bb2ee9520ae1a120d25059287db414c617ff04f28b70c14720cc5154e835b418060a1305568ad3c1bce0c8d23658338c1ad60b6b0bb5823acf3e21fd30619838cc16660eb306c582eac1916096b0519839cc10ca0a43072287f743e46098924d2959046e2546cb8684834943eda17ff05418290c1756086b063587f4c12660b330be987ecc2f161f4b0f7582e2c2f664571062982194eb0a083d072282d5413121ed1063a53d2e16120b2507319f52c1b9a0bcd0fbf833fc1cde5a85070d85d1c17a60d6cbea5dc92c16de1f6f24a59d3647802561d055387fac1ab6264504845252e16120d893a6c8f0049c3a0aa707538269c3fd60c1b070d8356c1676095b050d9947454a667f8b925dec2cf896) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb09236b8cb7c93ae090907049475c2de217490b6d8276c1c36171b0b639e0941b4e6c20a4ebc356cecf6633ca8ebc30041ae21f410bf5929c43fd60d5b16b783822adaf35bb108f976f28daf7b5d070d8286c2eb616c7222e824241c12211f31f58ebb2b9af4ea706275b35e1cb24c96a66bd8cf4121174d7858482c943e8a0dc904848356c16b6175b046d87fac18360e1b0b8d82a9c144e1747065388e9c720d675785928391ca6f65b5785128ad3cb7014b57869f909aae6af097105968242447fe1f0cbeabc20043eda17ff048a83454143a25ed04c08220c56dd5957860082c242e925e570b6d8210418827e57870d9108abcaf0b090ba48336c15b61feb060d8356c12b6080933fc5a95e1ce6431d0599823ac7ee16257859587cac3fa60e3305d585dac7ee26b04aa2bc34942ffe08792c115e15e1a4a17ff043c938f290af2b7927cb5c15e1ad6176b0fe9838cc17561f2b10c49cf929f2f0b250fff9325c1d521ee5073282d94fb2e080f29bd8386c14363ad922115f65e164a0c691a108336c15b616db0ff58306c1c3609bb0fdd8286c2d8e442315608238416ae0d250bff821e43eea7a9706a687d34d52d7a97b1f591d74d52f096706078383c2fee626b245a93c847d326d7b0bbb5325e10020d09069282c942ffe08312ad382f4ce62e0e9104c885e5c14ae08790fba9e7743f7a2189059587f4c1d660a3104b39b584962f08e13cde5cc5e1a4a1f6d053185ffcbdce1efd04fe837f4176e0aed043c87dd4c3ce62350bde8303c3d9a7c2120bd99e8c1bea75a729238386c1cfe08e1048f8218c18c60bdb0ba38269c3d867c173a0b85c141bdd7c17869287e94776238091ca45d05e1a120d2526f387f4c19660eb304798342c3f160d4b05d5834c47292085104d29af9c10aa0dd50b8a9d5ac12a208c936f35af9e166a4fc13dae9d5ac2f9a23a70414831c4dbcf16f906f75379e2fa61f4b040082154622e242d04c0907342e2a0db314a883752c3cf0d4d0607905ec90355ee7869287db414c617ff2c3382d0c2e861f430461831dc10f21f752e73835341c1e7ce7a0bd8ddaab9cf0d25070787b34f842417b376a99e8c1bea0e1b06bf85ef475b20b110b6d85aec10f6174704138269ca48e75a70bf58206c16360863063182c7c3fd60c1b0b8d8216c1ab60b3b04ad8349c3d8e796729bd94354f4cd796784768398c9e4e23a706098328c2f3a0ddd042a87d642ee20e19060487dc4131a37cb13465e99e164a0a25061285e8ce27a1799060485fbc90b21f590638821fc2dd20e15067c82034713e1f0aac33c20041a126da706d882ec42e0243a705ab9bc14c43a17bd10c49491ceb4e172b043182f5c18660e2305798322c4552268ca1d3c353416ae417b18b55b69e1a4a71a70bff5d69ed84e0b24aad3c34942ffe1fff057f87bfc1b2e09b738d3c21e43eea5822b0d3c7ffcf3a6080ebf53c7db4195e0eaf050e53a9e10020d25059287db42ffe1fff0734825a41ad20b690bb482d9c3ece1f57066b8363c3f1e174f046782b3c2d9e0dcf05e78240417a65f070bde82a1410f222d9389357c9e3d9a56073d9353c9e16120b25073187d141526703cbd93c30041cc67c2104488386ca0225d4113398bb2c11f61f870ba3824241c12396d394387d04b24f2d9d0b7882b8c86b57127869285ffc3eea4c270754822941b4a3bb106bb821cc3d9a0c3306058322ce44e511d0b875c89e164a524704318388c1bf20a8f3613c7f14e38d4c27b62385c3cfef66bc73ce3823841aee1ecd29239404418c608631765824241c121ec30711831c4111e1f713943833e4a3f60a8eb5e3d371c1aee0d25059287b34f8420e1b29bd87f14adf54dc7869282c9418ca0d7738e395beaf38f0b25276387f141aee71c78f669491c8b0a08631d6c83a8ca3825440a763c2c24164a0e630bff82a3c1aee1ecd3e10905ec1bea0e1b06a785b6c17b6083b0f7d85d1c134e524706318218c3d860e2324a38291418ca089311d38304c2e927b5d072982cd410aa59470fe987ecc11160a4b0fa5835ac1bf2268d069a8fdc43ee20aa90fa8824c43f6a09b30fc1830cc15d66e44aca3c342c3ef2088ea4a3c2c24164a0e6304f283314144a0c2506fc8304c2e92088b045687f4c111e0eb30685834c4b88e0cf8a923c2c9c3fd617eb1d6c9c892b88f0851301d5b11e164a09393cc382914bef6778713445e11e16122a9d1d5e85d243e5a2ec2a823c2c241cc60ae304928362450fa172d331d5de1e161208e106bb87b34f84250112ea08bb2cfa0a0e1b048483824e50e1729047d87dc42e92435b073889e2c73e5798786928343c850e08e13fbd835dc3d9a7c2128088bb2c1c36090907049921c18e21f7104479ca1c151e1705140b5ca1e1802544106f889d62850f0b252fbd835dc3d9a7c21070d9021cc90f0d25059283314158a537b054782d14a88245851d6c5021efa026825040557c1e1a4a0b2518e89041c174a3f7106b587f4c3f160a85124c8d924f20e08e13fbd835dc3d9a7c2120bd975041c360e470ba396feaf20f0b252fbd835dc3d9a417b06a782d3479a1410785929fdec150a2499330387b341aed5607867a95412cc0f0d77116c83494f842417b070d8353c2db60e470ba382d34c3f65bfb04708eb642fd60b1b22c287fac2e360a8f059387b1c55820855043185f541c461f8b0fe987ecc11163bb106fc85c948df55bfb858497144489e50110ba4951041c120909334282a3c111e1f710b789d96418e2537b1c4e829141c46177928fdc982c4d1961fb869283694154a46fb04708913ca88256fb854785c14111d46fb86848298c2ffe4f05042a85f5453621f8b04258312c5e4a1fd30619838cc15060d6b055982c2c1b660ce306988384c12a208c9057c8223afef70b252fbdc31a41aed6f7b8592831a42d9a0d6cabbdc7db42ffe0e8313008290c147a085d050e5cdeed7d617fea9bdc2c942db61efb04d394f4cf1096d7b8498834c43ea20851060085ffc12860e43060185c0c1c7209b906109f26a82f7) (ReplayFast.packedGroup 6 0x74ef07188290c19821f35378785f82953f781f069285ffc8cf2561f270f9927c114a3bb13a4fc260c13a2650eb24fc7db42ffe6b1f26669d3bc1d6617b30fe982ccc1be60b2b06b5831ac7ee226a91dd08287414860a3d0481898e2d63f17ff04c182744ec5a451f2787985cc3db20eb30bd987f4c16660c6b2d795147e1a4a0ca504d28fdc492a60b6b0fb5830cc12660c0b0ff987b64a6654e1f86079d87e192274d8ab0fc34943eda0a63253b827f417fa0aed04e89857472920ca50f9c884c418161fd3061983acc106608732f0e5e07e8cf20b35340fdefbc9bde6bef370782bf456e62ecb070d9c894134e4b0506319923c8bd61776bdf7d57bc19221f76b5f7d37bcebde6191057e8adcce44a52eb070d8269cf7c14defba6c87ddaebdf0afd3577557be16120b2507319e864e7d617eb040d8286cc3222bad0ff58306c1c367b5d057d8351c148e09a706c488e9c4cba3f90b577cadcc4ce62ecb070d8391c2e8e09a73f17573be2e2e0b370b5f9a3bae9df0d31049888f0414a20e51066889582d1df0df720bd822fc1bea0d250bff85e0c1cb27c21070d85b6c2d760bbb043d835ec11f61efb044387e1c1c8e174704d39ff148e5e08e11d6c82c44d3ba17eb22c285ef43fd60a1f3de78216c1ab60c2705938218c18c60e230f6193cbc2dde17050b7a8200416120b250fb68398c2ffe0b35242c82b8c12a60e530511827941ada1f9d052287f242f9a0a1d0ba48220c1aaa0c292ad798ebc643e0a7129d787f4c2fa60a4b0fa5834d4485a098120e683144599153af8759992bac75f1fb3063987f4c1c660eb30685828cccd5d55af86928229477627685058482c941cc6485904a98294c1ca609e506b687f242e921771118c83022cd5f08010476834c4126208510568826041a5e1ec104e0938441bba3ce10b77838e4148a16f8b257c342477620d31049887b44643e0d2f1ae08232419924e110fce9fe342ddd4f2f859587cac3fa60e332c5d51cbe18020b0905928bb2c74460e0904849ca1c825e0bd9309787d04523a0d2107388288472da1f290b94835b413ca765904da8cd3ac25f59270731504be1272608ebf17c2c24164a7b5d39128362410c623a72dab82792f45f17ff056a89264fd9e782f3cee839f43f7a218932e782cac2dce1fd3075988444962e36e8bc17c5ffcb046083105ab905ec62d6621d0bde839f4cb9e7c2136a18386c11f61efb04d39ef3e164a0e631d6c830442fd6081b058d916143fd60c1b0b8d82cec164e093b22e75973e12724f96a2e7c7b1c10c60c6339428279412a60925060987c4c50f97ecf8fb685e5c176e0aed04f68303c164a7c2121a79879c969e0e1b049c9887411223ad9060882a6c2db616bb05dd823ec3df60bc704d382f642f7a17eb040d82c6c8b0a21090ff58306c2e360b3b0593824ec3d8e728504f29fa9ca08e7846a5a7d0d3c12725f2739c158d3efa9e0b58a1a7d223c1add7d4faeae9876aba9f0d09053183614170a17850ff385f5c171e089f052f87c2416c6748f074f9ca3ca71e0af70692905ec2f3e3b6b310e85ef443123ad9059585cac115617eb22c287f4c18660b330ff587fbc2e6616cb05158322c1a660d5b059d82c9c18c608630f618388cbea2080105fc837e43ee20af1070c9421413021f590638889242e2a2960a9c7cbb2c74460af706929386ccff209091db587dc411de0c713943988743fde17bd10c485c141656172b0fe9830cc1a160c8b047c85de413f21ec30b748386418c638150bac5ca3e11c2531b18b0834cc16663b6b045588624c439748fb4479d36415ed648f87319ef84104649f129755a23e19220af6a447c396490ad708f8648835daa11f08f528125823e9c1e0df6a047c5cac18660c0b3e0a5bc3e13421fb4a787c298c2ffe0df305f985fcc3fe61fd30619838cc12660bab060587cac3ed60a432bbd8d9929a1f0d2504528eec4ca1f0873311e829caf21f0b352d3d5643e3eda4e0f0bf687fb43d9e0a3f06ff9b83cd9ae16beb707dd1a4afad4e0f8476820c4941e099d06ce8395c14ee0bcf25ab5283e180208ed3afb85d041cd21767046b8213c2f020841058e82274dbee6d6d1e84823d41676173b045d832ec3fd60c1b068d85c6c100e17fb0fad8229c2e0e0909070482bf4960a0c632efb85e54146a084d066a577de1a1a503cb6fbc5ffcadee0a4ebafbc30041a4a08ed0bff991dc1bca0c15050a8245c1c6e1f8f0fc0834743e3a0879337b82b7cadef1f752a2b59bde161217ff056a93eb4ae56177539bb82bf4146a0e0704838341c160e17070ff58306c1c360d1b0b8d8396c18761f5b0453832ec12120e09063182b642db20d99256d82864191a23dd3a288362410460d0d3d745cdde2f7a0a3507038241c1a0e0b070b8387fac18360e1b068d85c6c124e0c3b0f7d87d6c114e0cbb04848382415b216d906cc82c94960a0a19299582794144a0c253fdd96e0294ef567b16a482cac3e5608ab0fe9838cc16660eb30639834ccc2396477abeb9bf5cb06e6937383b9fceca0ed7077853a8807aa0ef0801060082c241a4a0b250fb68298c1cc617ff366b85c5c166e0879072c9108cba8254411765899cca0225957070d8287c12120e09061483094165216f10f9485aec10f60d7b0fc385d1c104e09a70b77831c43ee27d050fa0835b42e0a0a4527938230472da17cd06098ce74118a0b3504c98294c1c4609b9070c9dc6cb26e5bcd3e509e684cf721ff904d083284114a0e31319b9ccdc1786778d0671835ac3fa60d0b05d5898a42df173378fb6934dc143963378bff8220c3e7a0e431b18832aa9a6f0a6305959a76c3fa63c1107099fe32b26f17bd35d55a4de10021f6d05f285f94102a417b06fa8f5ac13be783705849108cba825011070d85d2412120e09072385d1c3e520c710fb89d9641ada339d0be68388c2fea3f4b04c65e0defcae7b5cac1bc2c241b12244f0bde976f4efae74d722118386ccead6fd7840083a04b9ad77d784b89335aafaf0b0925f59d904adae4bd706c48939a97af)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4014b0082bdcdfae0c0f0f7b837dc6dd2df41b2e787ddb3e835d3536e17bd06164a08570607831a590025d35053c9350b2e839801070779d0616129341062485cdc164a0a85057e8318c164e0ca70ff585c6c2fd608db6b40ba20326830c010584ac50417020b894ea087c5b7a830a3905737750750025bb8cea0c2c94150a0afd3c128318c1c36172704538329c18360d1b0b8d8316c160e08db06b3831a4192209091c48824d4121a1770d8a0e4505f4820b24c8a0c2c953002fe4115bca05069a8ac800ff20c2c9411ca4425330267906164a0af70742831a4ba9e7f3b1db598c3443120a79204769906cbba0a793ce187bdbf4830a8518108fba5cf019a418592837dc1d0a0c691f749a3bbe483f4812d596c9061cce8241310e6490614f26dc2f120c215ca8ada241b5e2b2003848309793cff60906164a0b5707429fcec62d59c41859282b5411ea0af50542b5103e8830c0f05abaa003a8837825070d85b6c10f6a0814c20820dc16be6d1d73c06610663a20b2558208299c14ae696173c06c10740820eb1063b90c05cf01a041840082c943edaa78106b482da419ae0acf06e78393c684244ff5bc0d23fc2e1e0c79068779e06684279fed3c0f7604e2f1c781840083494164a1f6d05f285f943fca0815041f87bb417da7c6904528eec5000217af063c838bb07030b2554009587c5e51dd81859287db414c60e59057e8318c164e08a7065387fac1a36171b0bf58331c117608db6b40ba2046842467b6400839e52302081d0bb1b9a0323030caf0400834943edae68105f285f943fca08150f7682fb4f8d217af0452a00047761d681864885d5cf431e681869282c95d1023421233db20041cf28a8104528eec595038001041762a061d5e0d25564082e943e4ae281841785ffc13a2098338b59267c95ca1f39278787b635903f4813db596acc2eedf481869283294134a3f7124a985dac11d60e330599828cc1ce6b08122b87a20618020b090fd8821c414121756d840c2c9414f20e79358f820bb41030c01058483494164a17ff052082a443f220e670fb38305c1a2e085704ab8325c10f2a801057e8318c164e08a70ff58346c198e08bb06b38324418d2d5017a8087b9c13a2098326879ac7dda024ccd3cf88fdc4b565ed01b58f93334f3e23f713cf97d406164a0a797080754061a4a0da505d287c9532021ee7408085f9c2e0a0de6cc80c2c942ffe09d104c182b9c933e08b9073c8386415b1e101aee982b9b420308e12702bf8030203584505927f806164a0e630fffb580417a609d30b698317c18267cbb04d375807cc029400cb00d0aeda801e601b84782c943edaea01064f87bb43dee0c69365d7a806c5768201202fb500414ea0d2538bcb08043f4a79f11fb8708077802716ac100cd084f97616dade00c34941d5208a51dd89017c19220b25053ca00043eedd4019de49e86328031fff06488203b480309db2ea085c6c1b4e7b18dc00c7ffce6f60abecc00c2c941d0a4bead400d117c2ffdc8018fb69e7fc103a0c1d052b937fcfffe09bf3b0f8383b0003749f0bff5fffe2ffe0ad50fba8383cfbfe65cf3e10905ecdb860e1b1bb5823ec3df609a7310e85ef4f79d7dff8bff839f4f9ce621ca6ffda9c4137e0e5932e797c9c1c1d79ff869287db42ffe44ff2abf837941c2e0a37042787c7c107e1eed043c820c4a5fe508f066f9ab04cbba1ef73faf9e70aa5ff17ff0bc185b7c2eea65dd15b987bdc1c36761f0443917ca89ff0e6904c787e3ceafe6fd6a47fc342414c617ff04e88260ca23a080b06058382c3fa60c33059983acc1756087305b582b2c77623f7107188290c1ca209030f9a9e7841311757fbb0f835daaaff0d250bff821e4f2ff0c01047685ffcba9e7bbf060a82854173a0917071b828fc3f020d1d0f8e949fc14ea7fc5070d8341c12ea7a39056f549feb0fe09f72a2b82b7c88fe4c5d26669d8b411c266f70fd7511fe3dbe08f52c3c561fe2f7a407f3fe28386c1a0e083523df501fecf7e1edf3c2b82b7c13ee0c9139bb9e1cacf7f08f523dfd515c15bd7bbf860082c2411da0e630bff85e0c80be1f690474833a415d21767046b87b3c2f020841058e82274e8be0a752c6f82d3c93be473f0bde87d641676173b0f9d822eca07a1feb060d8386c1a36092d069682cb41cb60cdb0bed829ec154e0c9b06dd825ec1b8e1f5b04538304c2e920b0306319e17c757a0d0d0462830e42ea21f310598824243fe2613ca39fd577c19ea0af504a78293cc4ae6a5730088215416ee0d09058483494164a0e630bff82244bebe3d09059d85cec3e7608bb0ff58306c1c360d1b066d85eec190e0aa70bfd83a1c2f361f5b04fa82e54121273572260831c42e927ae911808304c18520e2505948dff4757a17cd07478264c14a60989055c822c4148a1f0f04289f77c3f4a705735828d93c175617ab048187f4c18660cab05a59f55c1d697ddf869285ffcd6b62bef05699cf92abbf54572de69329411c24abb2b6f82dda93bf46df310e82d3416ee0a4f265282bd4c0be4c5d047095b7eec5a4a0f0f8751b7e2f7a1f59059d85cec19761feb060d85c6c100e17fb0b839515c149e08f50bca83354146a78df864882ddab1bf0c8d06fa9837c15467c5f206f5837e9ebe40dfa2ee92b6afebf09392c8757d7e112260dd0bac53d7e16120b25073185ffc2f0617bd0fac82cec2e761f3b045d87fac18360e1b068d8336c2f76177b0be382a9c18b60ddb0f7d85d1c3eb608a706098218c18c6089305d187c4c13ca287d06b685d24124a1f8d06c188c0cdd720b310b98820a41c120b70be2fc5ef410c608a73ba087d62e8bf7fc5070d87cec90bd445f8bba929daf0bf0b250751820941209485f85bb9b7dc19223d08b02fd3334baf1405fbd1788bc410625cef2bcf9d87c12cd579fa3cf9d87c16ad479f869292a7c1b4a0ba50f92975e4166a5d9f0f82837bc94ed5d9f8bff9387cd03e759f84c182744933e1f390f6c93c3cec5a775ca4cfc20042ffe080b070587f4c16661f33075982eac1596) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87b055c71a47da027d4ac348c3004164e08a70ff58346c2fd6aa91845d8d6e395230b25073187ffda92217e3072b8355c14ee097705e785d7c1a7e09ff464882a14164ab491048763246164a0c6904876d246e4d6426aea48c7ffd4822e89104c28305c106e085f059282f4d30020af6f448c7ffd81220957073b87d7c3dfec611070d8269c78029740e048c34943eda17ff0fffb6c442fda1fed0bcb8215c3f6e095f057f9e43c2f7e0879059282f4d3002f4410542a1f03b623921118e88300416120b250fffb0c441482094905cb82a141cb2a3a0e188c7ffdb422b91106db8317d8c220e1b0b6d8269c56f27b19057e8e88c5d96080f29e9824241c126a1326896e4461612a611052482c9510220b2505e982c94150a08ed3f4c8d5a41c36174704d38e24416da0afd18b8838d4126a2da9059382b642db21feb06de82f748609a611c308a7e838c230a1b6608618463fae0d8f064fbb583b4230b250fff8299c102e0d9741d082c948b32b5a1059264846164a0bb90b72829941aca1f650592839641cf20ce72180bd04398230d070b63b5583e8231ed74a08a1f04c6b194118fffaf98418bda411859287ffc14eaf01106db992ec164a0bd305428e88dd1018811863485d5be0230c01058483494164a17ff0fffb0b8415220b910bc887e4412920e670fb38305c1a2e0b97042b8255c17120bd3057a823d538820c970f61821e550020afd0542b0f8523c20b6505728adcc1c360bbb05e3b8f0387c30d2506d282e943e4ad1e115b98386c1776087b05e3a8f041a4a0b25047682b9c14720c390ba28379c1bba17050bf38ffc502024b050f738229cee829900e8f0f0784164991e185928359d03c2c1e1873c82b9b03c33a2315b9824241c360c7105dd835ec178ea3c15ea08398c148a089304628379c187216e90b7c8342c16161fd3061987ecc1be60d6b0bd58eec43db23f712d79934acd609c2e18584834941cc617ff0fffa9384130a084506228205c3fae0c5f04af87d7c10f2be60d270c2c9576c20bd3047a82a14164ae76105dc82b94da3a0801059287db5bec20d6905b482d9c3eae0acf06e7ade041c9ddf6185929a585eec20a37049fb1e042dbdf761b89a82c94d78a430176b079d8663a2876105afbd6830ec3c80152008d08376c30d25059285ffc3ffe0aff0f7f8365c136e08cf042f85f7c56f2087930d382b943ffea40129e98203b3ac3efa10bff7b58616120e6348b083734179ab961065f75586164a6d8552d0824d43eca754506ca8ecfb72c30b250ffb8321512c20b25073c87cbb12c30b2505e99f08469226f7ac8b0c2c241cc6b661042283114133ebe61859282f4c150a0b25508085bdc18d241993e826d9861a4a0b2542d0a7e8414eaffa1057abb184160a0da50f92ac98417a6d0610634be184aafdb261859282f4da0c20c696400829941aca0b2538bc94b641cf2e280f630c2c9417a60b256830831a41d0ac8015080829941aca7b6b0bdeae183f0c3838138bc6e186164a0e59296c839e41a4a71797920a0184114aca80e830c2c94150a8141059282b954a4180619dd896acbff430b2505e9b2c8534819fa1872cabe83df430b2325e96be8656f2a3a0e7d0c3004164a08ed0bff87ffc182a0a15054f82f7c3fbe1f81068e87c7415be09f7063483244190a572b0bba82c9462ba2c09293f68e86164a0bd343e060e8611ca0b25057298095ab419da1859282b94684216db3e5d97503eb435d4173c06d686150ac800ead0c2c943dca6604f2d0c31e4911da5a18600b7a8411d985a186928234c194a09a505d287e947ee2495306b585dac11d61fd3071982ccc3de61f8b051987cac1ce6aea0ef50c7cec1a0e16c737c26ba8611da0e63445083274153a17fd0ffe8200d75422d491e749f67417ddbaa1859282a14106222f17e5085ef443121ebf233c8283c8ae20c91645082dbc14f284a0fe50c2c94a8ae1ebf233c82bf4999ab4a16450829e416ddb4a18507919e419224ccd645082dbd09430aaf20858386c1b3616db05dd821ecc115c8a184e89147b114308ed0731aac84133a0ac30b61820c4164a090f063483a14630a0b270ff585fac14f6fb2116a48f3a4dc0a262d2fc287dbc1c3277050b8f7ec8675b222f121359eeac15aabe20d590e6485e641cb21859282a156441f321c69082b5586422b793cff8bba49889c321859285ffc11ca0ae50634827dc3eea2ee94410b7d031a430b25072c82a158a420ae50634a948742423420e290c2c94f3fe0e797f10829d57c4199218bff8210c5a922189059282a157c4279ff73c0831a542430df704fba0804ba81fe218497a1f037c43f48138bc8fba33c430c010592823b43ffe1f6904748239c15ae178f0fa78333c139e1fcf072ca48842f7a0bd30542b2084f08a1f593cb5b9e0364430b250534b090324430b256410a3084160ad021053aaa08417a6557f2a2b96f34ea3a4ca4c610c2c9417a60a857010829d55042557f053c87c3ca8ae3ee1265296f3477626b1ed410f1f041649c8218f6682ddb10433ae906ac97e14c69dd021859282f4dc0430d250bff821e4164a8fc1052782bf59f820ae53c6f8c1a39f83656b3cbf63f06164a17ff0fba8f6243e1e0a793cbfb1f0618d20b76c3e0c2c24164a083154e082a441cce1f67060b8345c10ae0b894ee0831a41acde3c1dea0a8f0611da0e630bff85e0c2e260add058167706db4e1f1712748d5a415fae74107318359cb0f20c91059a824245f3e0935070d82c343f0e39831c486a707918279ff58e09b475bd81b1c184b385ffd30025d350b8b97b743eeaf6c10bde9e773bd838cc14160aeb04164a3ee94c0093513ed832da963608386c2e8e09a71f648e2438d83175b051d85b1caba9bac18fb685ffc15aa1f75456085fb5de818ac1859287db525821eed532064b067b120b25053ca7d043eed82c1859285ffc16ae0a794c00974d4166e1f7536e16330610020b250fb6835a416d21f5705679bf5c77927a19057e829e48d3222f1247f85c3b91830b250572831a46842) (ReplayFast.packedGroup 6 0x9370eb78c34942ffe86f15378c213c2f9ec370c378c300515e20b41049b87edc1cee6da77ee885cdb15e31fff747882bfc3dfe09ff05cb8317c2fbe1fdf6e787f3c61a4ae3710bff773c61a4a17ff0fff821e5f962b4f1073ea53c369e31fff5278a53c742a29401055f693c6164a17ff056a87dd45b125543053c9215bd1e30d250bffb3dc561e2f0f1869fb4dc361e30d25047685ffddee2099d06a1837fc10f256f706dfa00c522a1ef718692b4dc42ffdcf71869285ffc1a2e085704ab8355c10f287714f1887c5b0ee317ff0fbaab5c376e30d250bff87ffc15220a670bb38365c3f2e0e5769b8c21e59ae19371843cbf5c3c6e31fb9073ebf2c386e308790f67a7883fae31fff04cb83adc16fe0cff66b86b5c7c482ba70e6b8c2c24164a0e637f3883734179a0e97055b85d3c1bbe0bdf0bbf823fdf962de3105e982a1449321ff7063487b341ada1747070d9f0845b1270dcff38c2005ece20e8105b387d5c3f1e0acf06e7aa2c3ece30b255d3887d7c167e0bd30707831a43d9a0e8551206e9c61002c47104408205c122e17977e58a89c42e2e0acd65488324412cda271859285ffc15aa1fbd10c4839f416561fd3054283acc164a6d6104b38926418d279bd04708844388e30b250fb6ac1c42fda095f0607831a417a61ecd07429c4d4f2fdb0718bffbfec43fae0c9f054f95bdddfa2099effd8c2c942ffe91b1056ab66c51b62fcb110c4839f416561f2b04558ade43fa60e33059983acc18e60d3349d8827dc17a61ecd0634955fc3eea3d892e2264ec6164a0bd3124c82c955b620c690f66b200414f20e7922de6b6c6164a3d897d68636c6164a0de50f7b831a456f20bd30f66b2c8590026feb3560a4903b3630b25071b82f4c150a0b2505ab9bc1418d22abf6400646c7ed620e37059b82c9417a60acd0542b2a44f4320a1b21808386c2db6e780fb58e5ac41bcaa3d1056f65ac78d620cdf1878a45838d63c0d1040082c943eda0be50bf287f94102a1eed05f682f4c159aca91047088bc4164a0a854ed090463f96317ff0fffa84c5c9620eb105338335c1b6e08774a5895bdc2e6d94b1856aa78c3c9631fff445882d9c3eae1f8f0ba78233c2d9e0bcf5458e1f453fa20c4ec458c23b41cc617ff0fffb5cc4193a0a9d0ff18204c3f2e17b70b7fabcc4adee1ebed798c2b55efa20acd059282f4c8cf1d7318fffa2cc413fe0d9704db87f7c16feeb315c0082b558fa1eb31dc00aacc63ffe09cd040762cc786620e97055b82f7c19fe95d1056ab78c386630d094298832243fae0e37053b82c9417a66f055a98a1344166db5318bff82b543eea0b2505ab831a5648185318bffbc4c4897656f76ee8a7744164afbd107428243be2639131072b82b352ba19131b9bd82b353ba1a131860082c2414820d490fb3b5743bc63c3d1065f678c730628c30f718c2c9411da0e630fffa48c5b8621ffd040187f8c10261f970bdb8397c123a171d0b7187b8c2dfe0c690b6696aed0b4290514be8648c61cc61fff06f18395c14ee175f4618827fbb863cc31074b82adc3f3ee7d0e618c273595218c31e21885b354862903165488377dbfa1a43186f2bff438863090f04fb87bdc1ace17576068660c69c0abdd14018b40c5606293d14a006c0c619221ef6e818c3244141d90318584835241ace16cd6548600c61922090effe8c2c5c1a6ee3d0efe8c33fdcfa19fd1d7e882c93dfa30c9f60686bf46150a0ad50566b1543efa317ff059a85dd5f1a197d1859aae543cfa31fff075ba0f438fa32b7962a861f4615aa4ea6fde8c2c9411da0bd30566a4f44133a31850487b2a44164e3701142f64f4747a2c0d0f1e8c5cfd47a30acd67d070f463ffe83d1e06882dfbfba3ca915ee8c32442eadddd1e7d0bb5833ba31fff055f82b7c3d7e0cbf0b9b836fdd3a1d5d1862bb6b432ba30d250bffaa74415be1ebf065f8293c2e2e087974e8f474522c1a9d1869285ffc10f21f753cee91773a3a30d4d50e887b3415eda1d1869285ffc10f230f10bffabb442f2e1f75311a6bb46de0a6d614f10a1b445dd20b250f6685bdc3eeee5a10bbb61b463d9a09f6fd68c7ddc14f24f96ed68c300416121fff0720825041522094907338305c172e085704ab8355d79a2fcd18f668359b79a30d250bff821e445e2a4d1064bb89043e2e08f557d082c9417a6dd40d268c2cd4f0aef8d0c268d4aed9521f8d18584acd4526a20e63586887f8c18ae1ebf0566a7d4361a390d16da887c5b21a380d1067f832fd81a30acd76b0603477ea2855148a86fd46159a1ecd2f3d67d46164a08ed0731bb94506a20c9d0ffe8200c123a171d0b7187b8c141e0c6942a8be543b6a30b0906a48315c1aae0d670b66a1545a921b3518584bf54526a30e49043b85cdc159a8351c2a8b2a43faa39d510f8b8c3c5caa19d51858482c94159ae55106a48315c1aaeca910542a8403caa3ee516f28a16838aa3a10165486154611c24cccfca8e414572a308ed0731a4544193a17fd0ffe8200c2e3a1ee37b2887afb22a3ed616548836fb42a31fff0b7f827fc16fed491055f779463efe0cff76b07b9463ffe0c5f06af8237d0c21f651859285ffc1062a8010bba82a14141e0b09069282c95a0a2f45104528eec4d4ae17bd05e997b7410c60aaf157c8981500021feb05b78336c124e606b7b4885d241c1209f10bd17d146164a0bd3057e82abc18020d25157c82fbd8d22170513028347c3fd623010bf585b6415b21fe91100741473f220b24c828c2c9414ea696b047a82bd550020a0f0642bbe433f230e7905577be461a4a0b25053182f4c15fa0aaf073c82fbdfd2208a51dd887ecc10e60e73400087f4c18660b3305b7833ac13d608eb2085a1a45ed220e1b04318318c1a3e16db043d87bec3f0e174744c88288ca08a0c2705138338c3fd60c1b4eb085fac1cb60c8704c382d6c12fe1ef52ced8ff731323e191040d8ff3418360d270bd178646180272510fad8346d5521fe91869285ffd8d221f250b828347ded22759f05b77da46164a410b0fe2836641c36))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8c090fbfa4dc318130d250bff87ffd88121fdf071f85cfda6e1c409869287db42ffe1fff52f8a0024103a0d430faf87bfd9ae20bb90bdc87ee42edeb3f10566826fb00131fff65f882bfc13fe0d97062f85f7c3ffe0e596bf8aacc4157dd7f1859282b54150a87f105dcaafc30fe30d250bff87ffccb9e096f0bdcaafc749e2fcb0e5f8c34942ffef0f169f86cfc615aa4856e9f8c34942ffec3f1046fb4dc387e30d250bff87b35abe20ad504878303d9ae2fcf105dc85ee456f2df40eaf8cc7459ae20acd06df697c63ffe16fd0fcb830fc17fe16ff36d382b343d7da9f18692823b42ffebb71677882a741d3a16fd062b821dc187e0bff0507821e4adee1ebf6818bb8c39de30d250bffb5bc43e9e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd370dc84c34241a4a0b25053185ffc3ffeda0904c282e143f0a1fe7060b820dc171e1f1f044f87e7c10be0a5f072f82d7c2ebe8609074f82f4c10f217ff0fba82bdc3d9a9e40c304c2b54159a688f6548768261a4a17ff54f8a28242ecea6f0c504c7ffda412fcd105cb748263ffe9c090533824dc1b6e1fb7073b82b34db4e1736ce04c34942ffe) (ReplayFast.packedGroup 1 0x1a4a17ff0fffab4241cd21f67066b8263c119e16cf05e7b4dc35a130d09069285ffc3ffeb909075882a241cce08d704db85edc14ee))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124)) (b8 : f 8 = true) (b12 : f 12 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b60 : f 60 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 44, 79, 85, 90, 120, 169, 180, 206, 249] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 120 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 206 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h44, h79, h85, h90, h120, h169, h180, h206, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R0.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b39 b42 b45 b60 b84 b90 b103 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
