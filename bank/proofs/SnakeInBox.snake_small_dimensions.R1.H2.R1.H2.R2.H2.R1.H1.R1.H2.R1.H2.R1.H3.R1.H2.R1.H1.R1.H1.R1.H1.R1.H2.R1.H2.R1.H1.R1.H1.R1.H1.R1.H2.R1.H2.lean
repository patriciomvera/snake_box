import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(19,false,true),(49,false,false),(35,true,false),(31,true,true),(47,true,true),(11,true,true),(11,false,false),(21,true,false),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(19,false,false),(49,false,false),(35,true,false),(31,true,true),(47,true,true),(11,true,true),(11,false,false),(21,true,false),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R0

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9866109059)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934560485379)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 21442020302851) (.fork (leaf 78624276406403) (leaf 83022322917507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (leaf 22541666230281) (.fork (leaf 92918464454791) (leaf 110512261111943)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110512261111941) (leaf 110512261177481))) (.fork (leaf 118482109704489460334379140) (.fork (leaf 1138699) (leaf 14844279480323)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565))) (.fork (leaf 42333143965709) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 112709673787525) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))) (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 113809185431687) (leaf 113810124972175)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))))) (.fork (.fork (.fork (leaf 26939175854089) (.fork (leaf 44531361898505) (leaf 26939175837705))) (.fork (leaf 44531361882121) (.fork (leaf 44533509398537) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 83418980840616371454885892))) (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))) (.fork (leaf 13745439023113) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88521223397517) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 125736550106432867944038544) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 99517145063557))) (.fork (leaf 99517413499013) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 101716168319113)))) (.fork (.fork (leaf 128104984289417) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 91277957943849737030778894) (.fork (leaf 131403384971431) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416572945))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 132504104607919)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 132504104607917)) (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 65424633258007) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288703145))) (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))))) (.fork (.fork (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 112713432342661)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 98531217821732469624815622)))))) (.fork (.fork (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023109831) (.fork (leaf 127007486173319) (leaf 114912455614661))) (.fork (leaf 119310502125765) (.fork (leaf 110514274869385) (leaf 119310502125705))))) (.fork (.fork (.fork (leaf 114912455598217) (.fork (leaf 119310502109321) (leaf 119311039013001))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 100344827939109294114947140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306960629957) (leaf 121509793800333))) (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751)))) (.fork (.fork (leaf 114912858267791) (.fork (leaf 131406606508239) (leaf 131406606491851))) (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))))) (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 53331750412365)))) (.fork (.fork (leaf 53331750412305) (.fork (leaf 53331750395921) (leaf 114912858317001))) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 1744981) (.fork (leaf 64327672045589) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (.fork (leaf 65427317907539) (leaf 103367511432038939215151174))) (.fork (leaf 135804653084887) (.fork (leaf 135804116066455) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 53332287348761) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (leaf 136903762043081) (.fork (leaf 136903762026697) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015))) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 106389051217826615441096736)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15772442819) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 59930162520133) (.fork (leaf 64328209031205) (leaf 1892455))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65427854876711)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66527500754985) (.fork (leaf 66527500738601) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567755)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 68726792429645) (leaf 110016824881924623630630956))))) (.fork (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 139104127393965) (.fork (leaf 148707174039094307952623788) (leaf 69826438291503)))) (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 141303419363565)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 141303419363561) (leaf 141303419347153))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 151125025727869210456785108))))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 151729562424653919393988790))) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8255332443)))))) (.fork (.fork (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 935920755438411884356153589818))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 4309291) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4243773) (.fork (leaf 4227393) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4211015) (leaf 4211019)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4276567))) (.fork (leaf 4227421) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424073))) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4456855))) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4538779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424097)))) (.fork (.fork (leaf 4489633) (.fork (leaf 4522401) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4555191) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911))))) (.fork (.fork (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4522451))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4538839))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4473319) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11543928876) (leaf 11678146606))) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))))) (.fork (.fork (.fork (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))))) (.fork (.fork (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 116559910174766)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677818926)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 16308879406) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 109963377180726)))))) (.fork (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 14698332214) (leaf 131953610063926))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))))) (.fork (.fork (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116561923440716))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14227824724))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698578004) (leaf 14227955796)) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))) (.fork (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))))) (.fork (.fork (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 2348851203) (leaf 4496334851))))) (.fork (.fork (.fork (leaf 738254851) (.fork (leaf 4496351235) (leaf 9329221763))) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 13087432835)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37935634227203))) (.fork (leaf 20342374506501) (.fork (leaf 78582687194285503361908741) (leaf 108311895646339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21442020368391) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 110510650499207) (leaf 110510650499205)))) (.fork (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806))) (.fork (leaf 118482109776551452888604804) (.fork (leaf 23641312026627) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 43433863553039) (leaf 96216999387271)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 44531361898509))) (.fork (leaf 79724190736521) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 46732801187861))) (.fork (leaf 118209782210711) (.fork (leaf 48929945346069) (leaf 1946378251)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 33537051025429) (.fork (leaf 121506840682651) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)) (.fork (leaf 127005875364007) (.fork (leaf 127005875298439) (leaf 127548389367904913555996806)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 31338833174537))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 130303739076749))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 105015105904783) (leaf 131404458746027))) (.fork (leaf 35737416622121) (.fork (leaf 106114751766673) (leaf 132504104607889)))) (.fork (.fork (leaf 33538661834789) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (leaf 33538661720085) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))))) (.fork (.fork (.fork (.fork (leaf 134702591025317) (.fork (leaf 131781917195878797998850196) (leaf 1499191))) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 34638307581975))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 101717107859607) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 135801968320663) (.fork (leaf 132386453874649108426571926) (leaf 35737953542185))) (.fork (leaf 136902151184567) (.fork (leaf 132990990575935767857922200) (leaf 67623924883483)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472861) (leaf 35738356146207))) (.fork (leaf 54430590853123) (.fork (leaf 55531042021381) (leaf 97926681115941660810297348))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118211393151111) (leaf 128106595147913)) (.fork (leaf 128107132035269) (.fork (leaf 128106595131529) (leaf 128107132035209)))) (.fork (.fork (leaf 128107668906121) (.fork (leaf 137826103698205960868233352) (leaf 99740291233316286277107722))) (.fork (leaf 51132458688525) (.fork (leaf 59928820162629) (leaf 59929625468941))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 52232104534031) (leaf 100949364644900102929465414))) (.fork (leaf 100949364644899552838074382) (.fork (leaf 122609439694991) (leaf 134704470319301)))) (.fork (.fork (leaf 117112149942421) (.fork (leaf 103366625961301253300994070) (leaf 135804250415303))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 66526963769429) (leaf 53332690001999)))))) (.fork (.fork (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690018385) (leaf 70925010313297))) (.fork (leaf 70925010280529) (.fork (leaf 6913024067) (leaf 6644326435)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442787) (leaf 59930430972003))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 65428391780451) (leaf 61029808365607))) (.fork (leaf 56631493189671) (.fork (leaf 128108608643239) (leaf 108807751488355205487820872)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 147498100627510491568734376) (leaf 67627415068771))) (.fork (leaf 1941613) (.fork (leaf 110016382146554406048989228) (leaf 148707174052606756505026764))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203773255855) (leaf 132507192107241)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 141303419347177) (leaf 132507057856721))) (.fork (leaf 141303419314385) (.fork (leaf 67627683438643) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 69826975162423))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113038991888536552793096246) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 136905775554793) (leaf 136905775554745))) (.fork (leaf 136905775456441) (.fork (leaf 136905641238713) (leaf 152334099125940578825207992)))))) (.fork (.fork (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 8389615675) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 16980599027) (leaf 16846315739)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 141304224768245) (leaf 141304224768221))))) (.fork (.fork (.fork (leaf 141304358985975) (.fork (leaf 141304358985967) (leaf 141304358985951))) (.fork (leaf 140204578889919) (.fork (leaf 154751987681179281534091488) (leaf 4243717)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4210967) (leaf 4243741))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4309289)) (.fork (leaf 4292907) (.fork (leaf 4276531) (leaf 4276533)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4292925))) (.fork (leaf 4260161) (.fork (leaf 4243781) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4292943) (.fork (leaf 4260183) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4292959) (leaf 4243811)))) (.fork (.fork (leaf 4243813) (.fork (leaf 4227437) (leaf 4211055))) (.fork (leaf 4243829) (.fork (leaf 4325753) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (.fork (leaf 4292989) (leaf 4292991))) (.fork (leaf 4505987) (.fork (leaf 4424069) (leaf 4456841)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4407703) (.fork (leaf 4440475) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4506029) (leaf 4555183))) (.fork (leaf 4440499) (.fork (leaf 4522419) (leaf 4555189)))) (.fork (.fork (leaf 4424121) (.fork (leaf 4473273) (leaf 4440523))) (.fork (leaf 4538831) (.fork (leaf 4473299) (leaf 4473301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 4456935)) (.fork (leaf 4424169) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (leaf 4489727) (.fork (leaf 4424193) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11274616851) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11543085075) (.fork (leaf 12080021523) (leaf 12214255635))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 942115)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))))) (.fork (.fork (.fork (leaf 136350717116456) (.fork (leaf 98967589650476) (leaf 11677491246))) (.fork (leaf 112161863598126) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 15772057652) (leaf 12214362166))) (.fork (leaf 112162400469046) (.fork (leaf 12214689846) (leaf 12214755382))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [27, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x2b300b34399a0ccc04cd863302334019a1f4c0f4dc0e98369a0b4d01a60ea6c1a980a9a194c094de014c1e4d07268193069360a4c024d0e268313011370426002687e341f180f1b0dc605c680e307637c1b180b1a198d04c600c6c3d181d1a068d0d460546e028c1c8d0646812306236088c008d0f860786f03860d8682c3406183a1b06860286864341218021b8783038340c1a1a0c0a0d8083070341818081bf0406000687fd41fe80feb0dfa05fa80fd43be81beb817d067d413ea01f41ef583bd01bd435e815ebc05e839ea0cf5027a0c7ac11e801ea1f7507ba03bae1b740b7501ba875d035d60574197504ba00baf879d039d40cea1a740a75809d071d418ea04740875c00e83f6a0fb503da0ddac1768076a1db40db5e05b419b504da806d07ad60eb406b50d5a055ae02b41cb5065a812d062d608b400b50f9a079afe07341b35059a80cd074d60d3405350c9a824d004d70f1a071a818d43468146b011a0e1a830d010d7820d000d43faa0fd407d586f502f5407aa1dd40dd5c0ba833aa09d500ea0f6ac1da80daa1ad40ad5f016a0e6a8335409a831ab046a006a87d541ea80eab86d502d5406aa1d540d5581550655412a802abc3ca81caa06550d2a052ac04a838aa0c540455c10a800aa1f9507ca03cac3728172a03941d95f836501654332a0994019587a503a540d2a1a940a95c0528392a0c95024a0c4ac1128012a1f140f15e07141b15058a80c5074560d1405150c8a8245004570f0a070a818543428142b010a0e0a830501057c1028002a1fe507f203f2c37c817ca03e50ef206f2e05e419e504f2807907b960ee406e50d720572f01720e728339409c831cb0472007287d903d9703b20db282d9406c83acb06b202b2865902597f8059079941cca06641a6582990099438ca0c640465c10c800ca1fa507d203d2c3748174a03a41da5e0da405a50cd28269006961ea40ea5035286a902a9701520e52832940948314b0452005287c903c97c0e48364a0b2501920e92c1a480a4a192504920092e1e240e25031286890289602241c2506120212f0412001287f141f880f8b0de205e280f143b881b8b817106714138a01c41ec583b101b143588158bf01620e62833140988318b0462006287d141e880e8b86d102d14068a1d440d458151065141288028bc3c881c8a06450d220522c0488388a0c4502220422e00441f8507c281e106e160b8403850ec206c2f816106614130a01841e8583a101a14350a0a840285c3908190a048504420042c3e081e0a07041b05e0b0403050e828341014161904090500820f02e0e0406050d028281008161c040c0502020402fe00041ff907fc81fe06fe60bf803f90efc837e017e70cfc04fc807e43df01df3037c0d7c82be00be7873e033e409f218f808f9803e07de41ef207781b79c16f006f21d7906bc02bcc32f012f201781e79f073c033c869e414f004f30e3c063c811e410f000f387ee03ee40f721bb80bb980ee076e41b700b73c3370137201b90f5c075cc0d7035720ab802b9c3970197204b90c5c045cc01703e720f380739f86ce02ce406721d380d39814e064e4127201381e39c1c700c721a39051c011cc3870187204380839e00381fd907ec81f606f660bd803d90eec8376017670cec04ec807643db01db3036c0d6c82b600b67c39b019b204d90c6c046cc01b03eb20f5903ac0dace0b5803590eac8356015661958095900ac0f2cf072c032c8696414b004b30e2c062c811602167002c0fcc83e640f30373305cc01cc876603667fc0b303332099900cc0f4cc1d300d321a99054c014ce1c980c99024c86260226600981f19078c038cf0d8c058c80c643a301a33028c0c8c8246402303c3383860186434320a18021987060306408301033e00181fe907f481fa06fa60be803e90ef4837a017a70cf404f4807a43dd01dd303740d7482ba00ba7873a033a409d218e808e9803a07da41ed207681b69c16d006d21d6906b402b4c32d012d201681e69f839a019a434d20a680269871a031a408d208680069c3f501f5207a90dd405d4c07503b520da805a9e19a809a900d487aa03aa606a81aa9055480aa072a706540254862a4115001530f94079481ca06ca7c165006521d2906940294c3250125201290f140714e06281a290514808a070a60c28042904140014f0fe407e481f243790179301e40ee48372017270ce404e4807243d901d9303640d6482b200b27f0e640664813243190119300640fa483d240e90369382d200d243a920d48054986520252402903c93c1c900c921a4905240124c38901892044904240024e1f880f8903c486e202e2603881d8906c402c4f86620262403121e880e8981a206a24151202881c89c19100912188904440044c3e101e1207081b09e0b0803090e848342014261908090900840f04e0e0806090d048282008261c080c0902040404fc00103fe20ff103f80df8c17e007e21df106f802f8e19f009f100f887bc03bc606f01af105780178f0e780678813c431e011e300780fb883dc40ee036e382dc00dc43ae20d700571865c025c402e03ce3e0e7006710d38829c009c61c700c710238821c001c70fd807d881ec43760176301d80ed8836c016c7866c026c403621eb00eb181ac06ac415600563872c032c4096218b008b1802c07cc41e600e63fc3660166203310e980698c0a603262093100980f18e0e3006310d18828c008c61c300c3102180418f00180fe883f440fa037a305e801e8877441ba00ba386740274403a21ed00ed181b406b4415a005a3e1cd00cd1026886340234600d01f5107a881d406d4705a801a8875441aa00aa30ca804a880540794783940194434a20a50025187140314408a208500051c3f201f2207910dc805c8c07203b220d900591f86640264403221e900e9181a406a44152202901c91c19200922189104480048c3e201e2207101b11e0b1003110e8883440144619100911008887840384703080d08828440420382306080208820400047c3fc01fc207e10df005f0c07c03bc20de102f00cf0e09e001e10f7083b801b861ae00ae101700e70f067002708638411c001c30fb007b081d806d8705b001b0875841ac00ac30cb004b0805807987f073003308698414c004c30e3006308118410c000c387e803e840f421ba00ba180e8076841b400b43c3340134201a10f500750c0d4035420aa101500e50e0ca004a10c508228002861f200f2103900d90f82c800c843a420d20052186480248402421e200e21c0c4034420a2101100e10c1840084208200021e1fc00fc103e086f002f0603c01dc106e002e0e19c009c100e087b003b0606c01ac105600160fc3980198204c10c600460c01803e820f4103a00da0e0b4003410ea08350015061940094100a00f20f0720032086904148004830e200620811041080008387e003e040f021b800b8180e0076041b000b03e1980098100c087a003a0606801a81054080a007207064002408220401003e030780038086c002c0780c0074041a02050019018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e290473829b478522529845485fb414120d131094c8a842de53e2986ca821d42df61efb067585bac138e0e471f584f0a612120a9d0b4e87f8c3ffe0e6d177085e2419a617f30b59832ac3f560ae30b7185b7444120dbc96e4c200412120a2b0495834ac2d660bb30fd982acc2fe609f30fb9828241c1208a90bc485ac43d9228d09264c7a94769221490ff3820dc46913f498b4e8ddc47ce1374984e38251c63013b498f528345c166e2349863c8d3c27a931fff0555831ac629125498fff832ac3f56314986de8238a42930c01068487a947be22cf10f98832c4152e0d57063c8f02419ae3709102487eb455e216d69024c24243fc60c9d0515838ac2d6609b30bf982b2c1cd60dcb14b888a241a2617ed0bc4824345f6209551978828d41a5a0c95103885b5a4513090d17d88255465e20a350696832542dae09c305c64fc261c0e088714704dc2612120a9d0b4e87f8c3dda09ed10f08327414560e2b0b59826cc2fe6172b073582dac2f120d130f628f5c464130b5d1104c5f7415b93c0985868ed8419d6090704e38fac4128e09eb056d8d5842d3a095504168afc6117a0adc99f8c242474e21fe29ef8c30041a121ea505f087f8418f23ef098f8c336c43e316eb041d4fbc6121a09551db085bd475e30ceb05fd4abc61a5a32f184868bec479e30955071a4b3c6676234f184868f6c249e335611c78cf4c415b128f1848885f4261e308c104ca483c62eaa0adc9fb8c377413f92f718708830c26ee30b7b0fbd827ac2fd609470f6d88d827ae31efd0f618314a6ae323b104a3495c612c6090306194a5c610020a9d068a832327ce30d2d049a830041a5a28709d38c21b418da2ae09938c25ec16f63c718675827ac138e09471f584e1c6126a287197b08c1c62f2a0e409038c26c42f193fb185a8839025f630b7b04f58251c57013bb1857882a02576309eb05bd4cec618f21ea491d8c27ac15b53db19db0833ac17f62b8104a3827ac15b60b7b13584fac61c862f8105214dac612aa0a349358c5a746ac22d6112584cac63d4a0ce90b88838c259630d2d1a58c3654126924b186008d58415b22731051a837d43f820aa1072049cc62d3a3b3186aa82b7256631fe30719824cc1a253d31860085a7412322531856e82e641c81293185b987dcc2d661fb30735834ac77220c9c9d18c30043ec20b610720488c61a121ea5040982474168a174506248252415d20c149fe8c7cb45fc12fd18400830c410621741049082a0267a30c010f528250c1a2e0b37070787fbc14be0e7f067f82ffc157e0c450fb082d843e5a2fe1072048b4616e616f317884b346153a1fe30fce821741a2528d185408c346124217d09068c39f41bbd3f5184be835da5ea31fff050a8259c1aae097704378327c133e179f062f8f80472a30e1f060087d8416c20e4105f585fac170e0c010f52831e43ec20e41047587bac19d609eb052382f1c4d212051848483824141209c913c8c22a42f113b91848487f8c17da0ded1ec8c5e2412da0d129ac8c23ac3dd60beb0675827ac2fd60a4705e382e1c4d232e0116084ea463fc60e330499829941cca0d131a48c39ac1ad616b3063982dcc2de60a0b1788c38245a220a089388c23ac17d60ceb0bf58291c170e2b809688c242410620c310b9487b242f11311185de82b724223200107204f84612121fe30bf9839ac2f120d1306368270c69413c1186f68bb825823090d15c04d0462d660bb30bf98a0462ee6092b1008c32744fc2089c97f0c2fac610233e093f0c2424106239e106184cf8611d61eeb0675827ac198e0bc718904e78615520dc90bc44c786198e0be290f0c27b43dda2ee1848487f8c1cda0a6d1570c5e241a260a0b0639835aa59c30d1105644d3862d3a24e19ab082e6415b928e1840982474778120e184298fd8619a60d1297b0c5a741c6a08d5056e4ed862d3a08db052388d8614863d619ab08b5862e7a0adc9ab0c7a9418f20cd89cb0c38d452c30a4318b0c2cf415b9216186758291a7cc30a4704a3833ac13d60a870b638b50264c308eb05f5833ac2fd60cc705c38b50270c308eb05f5833ac2fd60cc705c3894826f430c6d04368ee862f1217ed06894ce8612120d6905b485e225b430ded06894d6863f5a26a1064e838ac13660dcb0f5582e34138609fc9350c7eb4193a1f351020838aa454316b307354f28616ea1f7505e64d286171a0c9d06e5826cc1c5530a18b5283052414309b306e54fc863fc6084d04e58372c2d6609b30735821ac1a2616a305714d48619d609c69290c90842d3939219d108e0846243169d040985f8c17c60c231310cb90417253a218b4e8271c178e0ceb04f58331c130e242191a082f8a704308130543833ac198e31c09fe0c204c18460d53066649f067b8208129de0c2d343e9a0e53057648f06194a0c149ee0c291c128e0ceb04f58271c2d8e31c18bf182f8c18462b409760c204c150e09870675827ac148e0cc705e387e0c2fc60be306118f5025183081305238251c19d609eb05438271c2d8e394095a0c7e8c17253341863182af246830c63056e4f5061ba60b9296a0c5a746a830be312a0c34f415b939418bf18850462830a5305c9485062d3a0be31720c5e8c15b9364184f58261c67013a418b6185d4a54831fe305e5839ac3d9a2c418f768344a68830c1505e282e4a70830c1d04b44a10610da0d129820c2d541469204184d98232a7f030d03056e4be062d3a081306fe89a02770309ed0bc44ae0614863381868188e0615ba169c9ec0c5c0c5b030dfd05c94d60614862581858182b727303169d0bde82b726303169d04098390c14860bfd1340c2b7412060b929540c200412121fff04f785e7c3f7e35009240c30042d3a09191c004c2062fd60b869040c3004138e0bc70675827ac11b61eeb056c8336412322d0184cc839026a030a810bc4836cc52030bb304054c406115a0dbf17004f80612fa0e1e9700c7a9410261733045982e4a54030c010b4e82b6419b209190b4c87a6470030add1400c390460030b871000c5fac17d5) (ReplayFast.packedGroup 6 0x2295867582a1c58212c95856083902692b0b2b06398352a712b08310bc88f512612b088307068210a7e2b093b0b758371a6e2b1f0305818ec5617262b15856e8c364178d23159b42831d27a2b0ceb04754b456110621449a8ac7a943e060ca50fc1830541a8e0deb063d4b8561c1a0e749b0ac5ff41d1d2615867582a1c64e12a158f6c87ce2642b097b067582a1c138e2e0119384905612760d3b0b75827ac1b8e1f8715f24bf9664320e469bf2c27f4156927e58fe385fac17352be5855e8cf9612c60b9291f2c7ffc10fe097d046f4d7963f06173905ec4e7963f0629e585fe82e4a63cb1ea5040982a1c1d0e0987067585bac13d61fdb049d82f1c46b20b930f818cf6271cb1e99056e4a3962d3a30e585f585fac170e0adc97b2c2cec1576276584bc8381276cb091907204ad961b22178899b2c5a8c1a2523658475839027acb0ceb071d4b5963eb2356586758236a4acb08db067582aea52cb1fff065587eac1b7a0ce29732c5acc2fe53665868985fb43d513a659c528da9254cb2bd91a524c99618021ea50fff8265c154e170f06c78213c189e0e4f0bc78223c121a0955044185ee4408a3981054382e1c770a0ceb0bf585d4412f60beb1838830d25d4b09eb069d4da96137a0b5c9352c24b41a1d3aa58496835fa554b092d04af4ca96102617e305f18288c568134a5933482002494b0d7904fc4e296614a0a9c9452c38b4167d30a5872c828f418b13f2584b58acc25e4b0c01048682554408a39c505fe890945c020e8304e38371c178e17c7067585bac13d60deb04bd85fec3dd60afb041a82cd43d821ef50b9083902484b169d04098af14172609c705e3833ac13d60a4704c38d262578b170305218291c19d608fb05fd82cd46c8939c5860085a74418a0e4305238251c19d609eb0475823ec17f60a8705bd82cd4106a1ec1072085c847f021ef49062c5a745c0209c705e3833ac13d60a4704c38fe0410853d458400824241862083105088384410a2350090a2c30042e4208a1055c4d916103a0af49322cffa4748b0d9518344a9163d4a0cb317008ffa4138e0d951222c33ac12f630689422c25ec12aa0c349022c80646f0a370497c2c33ac150d378584bd89e166a422e009dc2c3a1c130e16eb04f585fec19f60b350f7a4961612120b090554824443fa1218585328d24456612e85873a8da161c8626858f7d85bac1c8d2a858faa820d2650b2ae9049548a161726170306214b21610020ab3073582a0456620a11064e8cda418612f059a908331a6e0b32f1100c82a1c19d6097a9982c24243fc617f307358ee84620925058618820c4142224589882c24243fc617f3048582c2c19160e8b073585e242db20d130fc887aa46eb209390fb88300c193120058b59839ac56612ff986758291c4ff3088316cc4efe63ee620690fd9834ac11393df98f54834941a2535f9868487a9413521fa9060a4c7e62d3a0813061189a025df308130bf182f8c5a820c2306e98261c17262cf984f582f1a69f308130be98374c3f9928f9868487d344b320d4c9fbcc204c19a223b917dc85f8c17c62d4107118374c150e0e87067585bac19360a5b046d85eec14f6097b050382eec6ac22a0104cc8806410aa0d090409888c472b23f390f56836b416992fb9866387b1c19d60deb047582a1c667123b99f5c82a1c19d60d5b046d8331c15b217e3071185c627d73169d16a087b1c1bd616db1eb04aae61a560c9c995cc24243fc60db305d98202c12d61789068982b141c4a21389f9cc34243d4a0e710fc4830a43f9230a0999cc5b6c49e123398b4e8236c198e3c39056c8d58417c608bd1240484e615660db30b5982ecc1496096b166c4a8e6150e0adb1278488e62ffa0bd89e1cc211c148e08030fc1490e6576209469c1cc291c128e0ceb04f582a1c5fb316c712904df6610f2084e93ecc5acc14953bd985408af662d660ab299ecc3294197123d98ba982e4a7bb3169d05f18c484138e0add0675822f411b635609f6cc207473312ed9868988a84145526d98f858222c2d660bb307358392c59b32b3106b24d3663ffe0e7d06be85b7a51b30d99056e4c36613d60986906ccf1642d8d3f5986b0839025eb30ceb04834dd6619160e8b1acc4ed6610020861073082a0246b31ea505fe87f143fb13559844e82fb458b13959840982a1c130e2ec10675827ac198e0bc705f185f8c3f463140912cc26f44c313c5984f58251a58b30c9d1e088227248b30801048487e4417220a810559836cc2d660bb305b98202c18620e110bc44f6665a820a4296ccc2434148535998b6c830e24b330a2907384e66610261f8305fe82e4c7d3317a306194ba66148e09470675827ac138e16c7189048a6613360ceb06638948269333f810521492663d4a08790ff283794154e39191f0c4bc6618020d9515b4835ec2dd60d1b0f7d8381c10ea0b4d04e082a427233090d049682dfc6fd23b689f0cc223c6c312e1986f587b1a6c3332e91c0c498663d7a0b5c9d0cc33ac144d2a19849185d4a643316eb061385d4a783309090ff183914128a0d649c0ccafa47fd237e9100cc243479e13fe98496838b43d7d37e98bbd837ac3d8e252095f4cb5a46bd133e984e38289c128e25e896f4c30341a7d35e984968253a4bd3169d18f48fe042f0531e98b4e8204c1bfa0add1b74c2e4c103a25709d74c7db42ea52ae985d9827ca65d30c01068485a743e620cb10496822dc4a420cc706758241c15ba0c630baa85f3276d33d690b4e4ada6161a34b099b4c7dcc3f660d2a9eb4cecc41c692d6986008cf84121a387104bd85dec19d60deb04e387b1c624126698fd08298415012a698ff18204c2dda0ded068985e4c172638698fd1830ca50d30e4b06b24c1a612aa08349034c2dcc2ee616b305d985fcc13e6205095d4cebc4148d33a98600834241bc21fe10f938259c3fce0d1706c28b724193a17ad155482b9c121a2b289554c24243fc6086d063689ca42f1233f10bf98334c2d6616f30fd583824131a0ae29394c24244a521fe29594c24243fc6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9eb06f58266c13b60b3b04038241c150e09c7054d87e6c107608bb04438309c16f60c7b05468305456fa33dd131e82e541582093495bec34246afa0ac91c9e821c45279357d8600834243d4a169d1afc839a4114a09d90fec8224415ba0e41046a82f3244fb347d0b4e4f1f64dba20c51c3e4d1f63fb2258104ec4e1f618020d090f5285a7446da2a8d05238391c128e0d47067585bac13d60deb040d8266c16760bfb04038241c150e09c7054d87e6c107608bb0f7d8221c184e0b7b063d82a34182a2a3d0f6a85f54172a0add0720898f4527a393d0564839a46bf20c690416822f41b41393d8648834a2527b081304b88324410722f1d057c88f624c7b21dd04b88cf72547b36b1060083754707a21dd19ee82b0412e1383d8600834245c2a08910648839041592338105a8839a41be933dd868487a941026091d10ee82b2419da172507298929243bb08130648823b45e3a0b92936ec34243d4a081310628ba7446d93cdd86848204c3d5a0bad0b9f8365461bb1fb50b7d87bec19d616eb05438391c6702084299aec33ac13d609c704a38d5765c02236c92aec5a741026170306818ec5242bb1ea106fa4f97618021fd9041c8f17413b20b1912164c9763fb22fad07214f1761802169d0fc18291c1c8e0ceb0b75823ac13b60e3b0543820ec3fb2083904ec82c6415720add0bcc839024b3b0d090b4e836a417520df50f9e830ca5d3b0a4707238351c19d616eb06f58266c138e0c27063d8cdb4182a0b9305528bc7419220ac8978ecd454663a16eb06ed820ec7e99331d8f528204c3f760e47060a87f4c3f05391d85a385fac1135311d860085a74162a1f15063a4d876612a09d8930ec7c6c1c613a1d87068340c1085321d8b8687c4414e93c1d8600834241bc217e1046482c5c603b1fd917008d4843fb52fed84e3833ac18020c1b046d87f6c3eb20ad91166820e41142089106704a7b616e61f730b5987ecc2fe60d2b14988227275db0c01068487a9410720bd904488324413b20e41056482c0c3d320d5104528ad343f05276d8723887c417b12b6d870c87f3a66db0b6d150c48db62ffa0b0d07214b5b612120c310be887ae46799296d85868c5b61b2a17fd17424f9b6153a1fe30ba1832324cdb0b2d1cac4e9b610020e091e3685d042fa13c6d848483824141216b10b9485e2250db0d090564835446d593fad8f4c88f325f5b21f107234deb6100209090704828247c9a092118ca4f6b612120c9d044e837244fc209110bf985acc14e53ead864e8acb4113936ad868487a942d3a08eb04cd838ec150e0ac91e9882b74114a0b03055c4c2b611b61fdb1af287d625e5b0a9d0ff18350c16860ae29596c31b410da2b0c9196c94b415b93d2d858c820e25a5b17510bcc82ae24a5b0a8704c3833ac13d60a4705e38b8041885362d8f5282cec15760b050b8282e1412f13c2d858c822441071342d855c890b62ea20e409c16c23c42f11282d854e8250c11fe0b5c9fe6c9dd4148d2fcd8559836cc2d660bb304058b332679b0aa9062848f363d4a169d040982ff415ba0a8704c3833ac13d617bb05e38b80447820b929d66c5a7418862b15170048b363e2217fd041c4b3362de60a2b182683272719b0d090f52823a419d20ac89fa6c27643fb12f4d8b5885e226e9b16c106ec49d3619e20a809da6c5bcc1c112b4d9dda82ae2669b0b25048248d3619d6171a9ea6c35b42e392d4d8fd5829ac2d660c73055985fcc17e63e4d8704899541411364d8f78828224c9b1ea504098271c144e2e0105c985c0c103a1f2506194e13610262e0111424c13640a2089c9026c7eac611a0c6a97c6c7f8c3f5a0c9d0515824ac2d660bb30735831ac6b1b16e30f718e636194609c306894c6365c022b8090c6c5a74102608fd067e8210a4d1b0c010bb08fd62551b08eb0f7582fac19d609eb0bf58291c178e0b8718c04c2362d660bb3049583274113a270d8736829b4561b09090ff185fcc1cd63ba09686c242418620831070882aa42f11310d8ff185cac3e5616b305d9828ac12d62c0c9506c5acc17660e6b04958b036193a089d05368b102701b0c9d10f082272601b0ab306d98ffd62d660bb305b9828ac1016201095fac204c14a60d2291fac7cbc2f9e31f50617834cc2ed2393494fac7eb4193931f586c287cba43eb09090ff185cac3e5616b305d9828ac1016096b1e7ac3274113a0e6d05368ee8271eb169d10a28edd412760add0b7583a1a6eeb092d06ef49dd65f0a0adc9dbac300419423e9499bacad0413c5237585fe82b747db20b929abac30043d4a08131cac89484198e0ac7067585bac13b609c705138381c7baa0e41056087b047f820b93065287e8c40eb081d06194fed6181a0b5e97dac27ac160d37b5860685f7a4f6b2eb5121a4eed67aca0a4695dac34cc1cca0c1f05ff82bfc430935b58b4e8271c178e0ceb04f58291c130e3580975ac30043d4a0ce5170083a0c1b8e0bc70b75827ac12761eeb10a2839043d823bd4905ac7bac7e6b2cf917004bcd61b4a1fa507328ecd6566221390735835ac2d660c730b79894d614162a349c9ac7eb4193a31358515824ac2d660bb3055985fcc13e62a358400824241c120a0904d882ec444a924359d188bfe411d5283585438261c19d609eb066382f1c654927d5845282ae277ab2ad504a3827ac16f63ad49eeac30043d4a0813045085c84428a08b906528a7943db12ed58fb98efe43f662ab89d6ac243460d12ad593fc8b8041706244504e34b35617c633410663833ac2f0d28d5850e87c0c70d120d58b9585acc19552f558f79826cc2f1527558f52831147fa23a3099aac200412121fe30689884e41cd60d6b054085acc18e60b7305058ad94106126558400824241b621eb1112ac2a042ee21788962ac2a7474ca0e58922ac7e5c2f5e3c1905258392c129616b305d987ecc156609f30fb988e561c122fd105044b656125a17169acacca141c1125958fac87ce41c321ed898cac5f443d921fb09f4ac3004102608a1120a88512752b0ac906bc831c413f1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fab041187b8a6e370b5d068987cac1766096a998dc2b4c2dc5231b851589ca42e392d1b848487f8c2d520d25176c85c7262370dfd0ba94846e12120c6d04368acb42f122cd106928faaa64370a9d0ff185b8c3dc60bc304e182d742e561f2b0b5982ecc1456096b1fb085c7277d70b1105288390267d7099b10b08366c173609eb0bf58261c3f8e21ea98f5c7f1c7d6121eb9cc08fac27dd709db071d8a8526dd708eb05f5833ac2fd60a4705c38e6041c852ceb8bf9837cc546924eb854e833bc17de3c1905258392c2d660bb30b958222c18d60b5d1f35829627ad70bc30f718d5ae3f560a6b0b59831cc156617f310d54f9ae1c7a16e29735c2a7460d616b30b7987eac5e5a0b5d0f95822ac17660c730405821cc5469306b854e82acc2fe6172b151a82d7417e62f2d0639829aa4757082b061585acc136616f30f5987fcc546931ab919685a7243570bf3151a4faae3fc60e6b0bb58274c1a253aab8684824743f6a0c750714833b2595716b304d985bcc15e6364c9455c9574108530ab85aa83902415708ed05c94fcae61a60adc9795c30043d4a169d043c83714525617e9040c827dc3fee090f1a4982f6252570d0904098bccc5d66322b0f5682eb42d3e097f186e4c8ae1802169d1dc58cb2c3e2a0b57072f82e0457c630cb06488884c63960ceb04e38b80446da0e470b7582a6c3df6088715d9825c455a531cb8f52824742df61f07052387ed446da08b306764cb2e18020d091fa585cc41162173718658884c7f2530cb8f9d8e24c11753f4b860087a942d3a08131c2588db42fca20c50fa182b0c75e63e4b0f9d8cbcc19d6089111b24f92e18023c4b0f7c82c641c8209710475833ac19353c4b8b4e8204c3e860ac304fc4e12e18020a470723833ac2dd608eb041d8f0b41c813b8b860087a942f021f81074089c2c17ca17e50bb288db4148e0e4704a3833ac2dd609eb04cd8216c13b60e3b041d82dec71160c9114514e22e1a120ac9060082d54146a1f210b908e1024e171ea5167988db410860ce5040a822cc5c162e0104e3833ac12f60b551e3e820d25c17169d040987d0c15863af31205827ec5de609eb065d827e248170c010684824746aa61f3b045d832ec19d616eb04f58266c10b60d7b064382b2419da1fb505aa82d4411ea0a350f90825a25de709fb04f585a6c12e13af386488d54c65e71f3b1891833ac13b52cf3868485a7410260a4707238251c1a8e0ceb0b75827ac1bd608eb04cd82cec17f60a8704e382a6c11761efb044382dec18f622730fa182b0c13f209710648828a41ce92273860087a945c0235b3047282d54146a172106848ce0478ba0df5064882ea415912bb384098247418ea1fb506488faca6b671ea5060a898f416aa383c98d9c204c123a3eb38729833b25d67169d04098247415fa16fd074982c4c431a0e470b75820ec3df608870fec87ed419220cec9799c30041a12169d040983a345066175d067e82bf42dfa0e93061b88634148e0e47067585bac11d6099b05fd820ec3fb2089106488390415920b5505a887bd250670c010b4e88e4c11220c9115c98e34c2e2a1f15072f8884c4ba6097b19ae82dea4ba708351969833ac138e2e0111b68391c2dd608bb0f7d8f34a55a70e1905fc4cb4e3e7616fb1e69c7ed41c320a4d072682fe271a71ea50fc28834a61a70d55051a4834e2d3a08131ca987d0c11860cc3056185cdc4aa60ceb0f9d8d54e1c321ef892a9c23ac404539538600834245f260a470723833ac2dd608eb04cd82fec150e08bb1c298390415923143136e4e14e18020d090b98822c47f270e190b7c4be4e46da084317008d904178d2b938b4f825fc79b92393868487a9410262e930f5682f5c2d3e097f18b685f9443852e9386008342457c63c130b98822c42e6e22131f898d24e3fb6083b1c49c33ac2dd609c707238d5727e272313067587cec148e09f904218248c4ab923138b4e8276c150e09c7113e82b745c02084314b68c9c41c8e16eb06aa822ec106a0a4d04fc4884e3f0a1ea49e09c30043d4a35631cf185f9446da0a470723833ac2dd608eb041d8f4b41c812be3860085a743e2a0e5f188e88c544f0a16fa9cf1c300445c60839058c8390411d61eeb0675827ac148e0bdb118148b8e1802169d040987f6c10760c3b067585bac13d608eb04e38391c19760e4111b6829c416322e010fa182fe26ac70c010fc08d68c60c620c511b68391c43e21ea50523833ac133609db05fd82a1c138e0a2717008f20c11ca3a429831c7a942fca176511b68aa34148e0e47067585bac13b60a87041d88d0a6b471ea50b4e8204c3e860ac3179185f942eca236d05238391c128e0ceb0b75827ac13b60e3b041d82dec51471fd905aa827645a2a0a349791c988c5c460ceb04ed8c48c13f22303041d828ec2dd617eb06bd837ec50453123865d88c0c13d60c3a9711c7cec484609f89311c391c128e16eb04f5822ec3df60b7b1411827e24847097b0b7d8a08e77060e4d073a4808e18020d090448832441c822dc305648266c19d6097b13c14b70e1a5a1f5504f88ee0c2f9a2f5904bd4870e3d4a3cdd11c18205411ca236d15468291c1c8e0947067585bac13d6099b04ed82fec150e09c70513820ec16f63e4306178f50c4687227d1f2e4f50e18020d090448832441c820ac918a1c36a4175236429f21c36547f063a429b21cce0416aa0df49d21c34242d3a08130fec8a5b413b20b6d0bb682e4c1592088312ce82b727f070c010448839044f070d2d1dc1c300456d20ca1041a48e0e180235030617836545106236d15468291c128e0ceb04f58271c16f63c830448839041a5a2a849e41c204c52da2f1d05b682e4a71073a3112784a20e5c0209c705e3833ac13d6097b05238261c10860d2d1e8148c0e6c3a1fd89e81c5a745a073161041a4d40e78fa37fd06ca883141802081311b68aa34148e0e4704a3833ac2dd609eb04e38309c16f6336d15b4820d417260ca1178e822441c8137fd860087a94418a236d15468291c1c8e094706a3833ac2dd6) (ReplayFast.packedGroup 6 0xd649afbc5aa43fd925f78b768227273ef0e0d10db4a7de10f20a4e98fbcff9c1c1121f7953b820027def0bb10704821344def20a10f794ebde18da09b10fc64cbde10020b730b79820c412420a08927bc2acc1b6616b305d9828ac7eef096b064e8fedc11392777864e8227412121fe30f76827b47b212d778b758381a6aef17fd072189a14643929778b4e8204c19fa0afd10c68aea415e926778bfe8371478b92a7785b985bcc1862174107044b1de10f21f8e9a3bc24243fc62b311e7a4a1de3e5621f5103bc2ecc7e493fb784848de843fc537b795988327456623b91044e4cede12121fe3065682ab4163935b785b98801453d939b78708839b4196931b78596886de4736241705218d0dc7d6126b78b968e884696d2ab78699894dc1aca27d90b954b2de4c2a097a9a5bc5cb4482e2521106c887aa616f0beb18408e55a7e6f0d3306b28292c1c9616b305d985cac11160c6b1c9b8b1526a6f1f410540494de44b20a9c9c9bc2a7449d60bdd0f71484de604e0a9c9f1bc28ac486e092a9b1bc3594692a0c9c9d1bc276446b12a37840082dcc3e160831069082962686f2f05177c490de2d660bb30559827cc6bad20378b9687afc1a1e0bff1d9a49f5e12120ab306d985acc176616f304058935a6baf080107048282417623bb098ebc291c128e0ceb04f582a1c15b634d69d6bc32ac2d5616b30fd98b3aa79af0c01106b8342269af3a311b2b4935e1c120a090478826c42f1120d79c66838c414620e5104a88b3841c812b57860083424719a32b10718828c477d60ac89cabc23ac3dd60ceb04f58291c178e3eb09b2bcd58470b60ad89d2bc291c652d2a57840082424422e305712cb834c4151217d7049b8bf9a60af09090f528262417ce0e17067385c5c5662084507358269c2d6617b11da64965e3d4a319706228307a632f1ea5174b831141a1d2e978f528ea5c188a0afe9d4bc7a94188a2096994bc290c5bb60e429e4bc30042d3a0a4704a3833ac13d608eb1e8b4825e17fe21391598839ac1ad616b3063985bcc14163afa9e8bc2a1c16f60935071a82e5415ba08d507204845e582e1ebf060f85c5c3e6e0d0f05ff82bfc7669221785218f6041c852c1794f38e05c482f38e704094e05e4a4228178b63827ac128e2c109ff3cbd543ef12fe79598884a41c1127e79d7385a7277cf169d047582fac19d617eb05238331c170e354105214a79e148a1fa7042b821dc2dde1fef1d9a85dba75cf254105214ab9e18023561056c8346459cf09a107204d39e10263d671c73c2a1c130e0ceb04f58291c198e0bc713b3c290c1c8617e305f18294c7a813d678b4e8f99c2d8e1ec704f5837ac128e177b1cb04f99e17c62d411d33890e414853a678b4e8819c1c6932678b4e8204c2fc63fa705f14d19e2d3a097b0663838d417c620678f9e82b727f4f0a2313104be9e3d4a1fff07468cc9c3dfe0c17051b8203c13de179f0bbf837fc566221390f96839ac1ad616b3063985bcc14162f471a53821147c9a0d2e9a53c7ffc45a23e4d0606834bc147e0e2306ca85f8c3d8e0deb0bbd8c1a2664f212704b38355c10de0c9f04af87cb43d4a275518434849e3d4a3bc7052287dbc183e1f2d062288e6c14862ef90663833ac150e09c718c087c3a604f083d051e820127f8f08010704828241b62274c9de3cfb1c3fce08370b7782efc15fe1f2d13aa8b51c3f1e31c785218f76c1c853ec7840082424698e0d310598824dc56620e6b0b5985bcc181134c79ca382e847a8e1717068782ffc7e8f213917a3c20042f42254693a3c23ac17d60ceb0bf582e1c76c13d478f968dc125a8f0a471e8a897ea4a8f0c6105404e51e18020d090f5288a1c2e620cb105a485d24124e0a97059b82124116e2b31109c87cb41cd60d6b0b59831cc2de60a0b15c3821147c9a0b9695c3c204c123a239b05218390c5df20cc70563833ac2dd60a8704e38381c110e3eb118fc85d341aa60aec9143cb41c3fde0e7f05ff87cb43d4a33d11843c311447360a43177c8331c3d8e0ceb06f582a1c2ef63b689e83c7dc42f112d0786848acc442720e6b06b585acc18e60b73047985bcc14162bfb057087d2411921f270f8b87cb4400e380791cd8290c6ff62ef89003c7a94108a3e4d06d34dfee198e0ceb05438ae0257f7080104848bbec2dc21ee105e84d7ee6b6a0b9292fdc291c128e0ceb04f582a1c16f623ba977dcbdec7ef60d0f1d7dc200412121ea51f26828241c121f2f05c282ebc19e21f7117a682a027ef70c450f524bdee12122ebb05848aaec4cf60a8706758291c198e0a4307218b9ec3e5a2ef90bf1821dc54752e7b850f8b76c7b75267b86008a6ec143e0d0f1add834b47776094704f582dec7b760d951dc18f9341c120e4104a087ec2777733bb05214aeee11e20a0899ddcb6ec7b7523bb9c38830027b772de915da4b6ee64e2383a9addc23ac19d60a4715c04a6ee3e5a2b8104a3827ac5fb12ebb848485e242d922d3b155dc5bdc16fe1f2d1c1c8290c5e760a8706758331c2fc60e231f26838ba5e772d41066387b1c19d60deb047585dec74623b68969dce56c6fb61f2d181d821dc70720a43111d82a1c19d60cc70bf18a8ee1c463e4d05e7488ee5a820cc70675823ac48773a311fa44e0ee2d3a0d9516814c0ee47360a43177c88a54198d37db850f8343c6bb60a4307218253c7bb70bfd12ae4b76e1bfa255c9aedc34243d4a081305238391c1a8e0ceb0b75837ac13360b3b04e3822ec184e0c7b056482e4c6eb61ee515da8f9345bd21f2f06fe8cdb26eb71ea51f26838243e5e0ab105e28248c182a09f90b92835e272b7081304498816c1a1e259b05238251c19d609eb047582a1c15b63a31066c82b646736385b860085a741a322530902dc5a743e5a239b05218240c5df2277506634ce6e7c9a1f2e91cdca3045d323e6112964d66e107a0b5c92cdc5c0c1485399b958a85a725337331b06b24c66e100209090fd5829ac2d660c73055985fcc17e61789070482824693716b11dd84926e3fc60d13073585acc1b56)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f31a08827cac583080104848aeec69361788b660c2cb4b2014cc19cac89482e98359412ba055306181a329705af513062d3a081311ba87e0ad18339ff070682d7ae18308132ba082ff467021f82bfa0d0d041d1d5f41843182412de830c010b60833041071574185c987e8c457d474185b987dcc2d661fb307358252c59b15341988885a72c68322bf05c950d061a121ea5040987f142f8a0b93056485a742e063f0f056e5650616da0c23188d525061a121ea5055287c9475294141868487a9410266a4105b283294114a0b9305648308c17fa3ae8b520c34243d4a0813060a85f143f8a0ac9146a82e4ad883169d1c7283362e8836b813ec05510657e20be2b220c5ff488830c010684838344f1e329733c08bbbc616e0c91044882b247f62385ea7c0c38ec6ae9778186868877aaf0317fd33c0c38345dde0c9104488d47ad703170d18678b2fae7031fe3064e8227410da2da0bec0c9a349a02098306008204cd5026501067582a1c7bb20ac70f6385bac1bd60b5b07038311c2db60ad91b2b8200c2e320c2306a985f043f820cccb540c300410262fb905fe82f8c7bb20a8707438261c19d616eb04f58236c467217fb067d82f1c19b209a1055082cd417260bd305fa57c0618026501067582a1c7bb20ac70f6385bac1bd60e07062385b6c15b234e107208200c2f8217951fe0534065d822e993d0087e0aca030cc737008308c2fc559019df398402d2030c0106608dd32e2030a5b0bdd888c2c2034e010bc790804746208deb700c211c10054e01b3008e8c41cde3806b300ce01c8402088ebd00c5a745a820add0f6385cf41bd616db066c508062d3a2fb905f190004150e0ceb046d8291c19b20ad907218290c2e7a09190bfe8fde44901400193f38d5c449e12fff8b5989c326fff0a2b159f824aa77ff0a0b1f264affe2dd60b5a99ffc9f04148523ff852a85bac1cf52dff864e8227414da27289cffc30344a0929ff848483824141209b113c84bbfe1a5634769b7fccda4193926ff8bf5826ea75ff1f2b063588dfa65ff08eb05f5833ac2fd6097b05c38eda271ff099b06cd82e6c19d609eb0bf58291c130e1fc718c64adfe3dd63f35138848dfe4a6e1ee29ebfc7bac7e6a2a8c9abfc7ffc1872367f071c4a5fe1a5a204498bfc30042d3a0b150b8a828d26cff09250501499fe153a1fe30b95839ac65bd227f8ff182acc1b6616b305d98292c3f960a2b0fd5825ac3dc63bbf0b7149efe5b7e1ea49ddfc7b0c17860d131dfb8334c2e392dbf843c82ada6b7f1ea506728b8047e2a1f3898dfc2b242d4209689f5fc204c797e0b930723837f42dd61efb0fda48afe2e0620749e5fc885c10252cbf9cab89a345e7e0ceb0b8d8291c56ae27e51f584bcfe133609c715ab8e4747d612b3f8b5982ecc2fe609f31f264b4fe153a1fe30f4e8328c1a26249b0735825ac1ad616b305d9831cc2de60db3129a488fe153a1fe30bf98202c141616b305d9831cc3f561f2b06b585b8c3dc60dc3156f4af7e3d4a0dfd134748f7e184a2b5e9eefc7a94178a0a2304fc4977e14d631df063982fca63bf2bbb18cd4877e7f9e36cf1f2f8c634138e234d16e74ab7e2f8632df86898328c16b93cdf86128e53c749e0c6b19d082ecc50d130df8fe085c6241bf16fb1e1787bea5ebf0d090409820cc1cd216a495afc359442720e4b15748ff1a5abf0beb138885fac170e3e5e94afc300415421721046c4f97e2d3a1fbd056e4d97e18020d0904c382e1c13d617eb06cd82fac1c820b5105644e17e18020d090b4e8291c1c8e0d47067585bac1bd608eb040d8266c13b60bfb05438271c10760c7b072082b2413b22e011fc0830043d4a0813144f87b9416ca1fc505c988c3c1c3a215c944fc34243d4a169d05ec8f4c415ba0ad506fa839a417520869060a82d641b41351f8600834243d4a08831e0f8291c19d608eb04cd838ec1c820ac905a885a644fa93c1f842187ef47599341f8f528bbbc19ca09e51700890bc138e0dc705e387f1c11060ceb0b75827ac2fd6252d0fed824ec3dd60b9b041c8ccbc7a620ab89777ce3bc439e34cf0621833ac130e08830fed827ac4aba0bdb1d1b4e3be18021ea50b4e8204c148e0e47067585bac11d6099b04ed838ec17f60a8704e38289c3f36083b073d87bec184e312f1f978dabc110633af041c824647a620e41056e8a1b415721fbd0bb28329443ba0b93073a85d4c727a094d062a4cebe1a121ea5040982d942f8a1fc5056482e4c461e0e1d0619837341be936af860085a74102609d911c788d642fb20b93048c85c0c1c3a0e41056e82b541be93f2f86008ccbc13b2238f0bec82d4476c9332f8600834243d4a17510fa883904159209191d474c4be18021ea5047287b943fb2083904ec824647a6208831a164f0be19d616eb07238873a485f2e011ea785f1c13b20deb0bed4ff3e150e098705c3833ac13d617eb0b8d8366c17d62cce96e7c2f1c3f8e09eb0bf587bac17362cce90e7c2a1c138e2e011a674db3e148e0b47067585fac11d6099b044d8b33e4d1a3cd69a67c5a7418860e43049e82b72619f0a8704c382e1c19d609eb0bf585c6c1b360beb13468ad5a7a9f1ea504f28c0726a9f1ea515478204a729f0a9d0ff187b8c2dc617c306e185a8c1346371a9d27c2a742fe6080b0b5982ecc3f561f2b0f7185b8c2f8609a305ae4813e1c7a0b5c9fc7c288c3df12f8f851182e4a6f1f2e65051549e3e1336320f067582ef474ad238f868487a94148e0e47067585bac133609db041d82b2413b217c50fec49a3e178a336c9d47c5f1410712a8f8f9982ccc1725228f848487ca4195216a9160785c72711f169d0409837f47629208f864887f627e1f0e1d1f4c4bc3e4aba31aa9b87c34241026091d049482d4c19d9230f84098216c138e0969070e82e4a721f172b0f95822ac2d660bb3063985bcc101608731f264a83e18da17c89907c366c13d6098711c04b03e12121fe3068e831b410da3df90bc44803e3fc60d1306b683894158a0d649dfbc24243fc60d1306b682b4c1792) (ReplayFast.packedGroup 6 0xbff04868b57c7462172d1a73527c64a9234111ea4547c63d4a1f05062287e1417fe0b2f16a682b8aede31ea5066f8387cc5e21f050bc287e141aee0aaf1fe387f3ac5e30e6f046f903c2f9e317fd0bc7573c61c862685053a533c618620811044785ff464b944f18441832e4776a0a42b478c2dcc3ee616b30fd9834ac7d5940f1afb887b7c8ee15f718f52832cc1aee0e1f36e899dc65daa2394a3b8db9c41aee090d16af8e8c49ce2177733488bdc410624d7114bf823da9ae3090928e887eb4193a0a2b0b5985fcc2f1217290fc8820242d6e17b113fc8c75c136d6e71bb3896ac29ce347b122385d9c6c762090d16af8e8c4d8e247b126388dc1452fe172d05ef834fca3a20d8511ca5b1c688e2098ea638cbb541b0a37050b96834fa88e32cb7194b8291c1c8e094718eb833ac2dd609eb054382d6c15b60ad93bd8c9cc42e320b95051a51ec646da0a4704a3833ac13d60a87056d8e20ac7630801048499a445ee225050418830c414220a810610836442f1276d10b769c6c61802090d16af8e8c41c8234f10543833ac11b60a47056c89fe41232170ead58c2004121240b133488bdc410620c31050882a041b2209210bc485fcc2d6608f30b79828ac193a1fad050482024190a1fb0a058d0cc416e61f730b5987ecc2fe60e6b069583274113a3fb705af968442ebe31b736e88efe286630c31040883a3cda63593105af534c641be0e74ba98c5e2c1366086ab298c5cac7fea1f2abc98c3834683d5931870685ff4683d49318f858d04411155131840982a1c1d0e0987067585bac13d60827071382f1ce98146318fdc8313af4630ad91c2d83362d46317f307358dedae46308db0b6d833ac1bd609c70f638204c165a31c0ba18c398c1c1a7f50b218c200414120e0905d89a0c61502092114785c0c61016092b04b589dda80630db31480893dabfa31ea50bc287e14fba177d18b4e82cb47072266d17f08948415ba0cc717dc82c0c19d64f810fc15f746115e3fc706e75b7461b0a0ddea6e8c5c34619e3e5eaae8c204c150e09870675827ac148e0bc716c08390aa3a316f304f985acc17660e6b04958acc47d5976d18bf98282c2d660c730515835ac5662089ca568c24242de61ef30b59826cc2fe60acb06e585e24191a3af6aa68c342414d217a904165e3463d320b030fac8d5947dd570d1864e8bf346ffd60d1846d8f1c415b57f51994b98d44148e0de306758288c4c9967518735835ac2d660c7305058b33296a31ea506e28386417b16351866385b1cfaa30ceb04f58271c128e3cbebaa8c22745ffe16f2b2a8c5acc176617f30735824ac6f6d4951861e82d72e2a31f0b0445985462d660bb30bf9839ac12563476a728c5f0c1b86267eab28c3884181166518559836cc2d660bb305158202c12d63476a928cbe1411b562518fd5831ac14d616b305d9831cc2fe6092b05f99a14440a25851a42882272d0a30c9d2428ccedc1a661f3715da58146153a16e305718bcb42dba0822a7c8c2004153a09e906f4828e42d6d7b9184868f5fab723169d04098236c15b60ceb04f5838ec150e178704a382b7463020b032f8887e0c17fa177505c98358c157971918b9d87aec4ec961918f9689d547fa234e7058697c049a0176919d368deb41501669185b987dcc2d661fb30bf9839ac5dfd729186bb8387c16ce0a6f0f6f8337c3ebe17570bb482cb4b6216491850498b041c11789185d09624649e20e8eb448c2acc1b6616b305d9828ac1016096b3e0857c46ae2208830b4e8e394157157118f528204c194a08831cf256c465fc25901174c8c484e88217f5066382b1c2d8e1ec7067585bac13d60deb04cd8276c1c76090705138346c10760c27043d8386c2db67a1105d083a3ce0226c110f5c87d3af4232fb907475684616e61f730b5987ecc2fe60e6b06959f0461c1a347705af5b04611060c010b4e87e0c7baa0add072087a642d821f58a408c38643eb17011860087a94dbc20cc505d282694ddc2556104729050413b21f4f34809a30419c20b730610822842d6633050fac82b1456d96de1860087a94e9c26ee1041282394828209d90fa79a404d1820ce123a082284190a2b6d0fac5bb8618020d090f528204c182a44c104c18220cde8209d9067087f6419421f2104148d3e41d22594105c95d3863d4a0b653fa0593865f7217e305f18318c3f4650e112905c3866a4208daa870c300410260a8707438261c1b0e2417067585bac13d60deb046d8291c1a0e0bc7060382b6419b20b9305468920414a616a11e5087e0aaac31ea50ff18204c18261793049982e4cb9420a6d37d0833143d8a16c50fe783a3c3f0a446106168ddd41c5a175f0711899b4707232a5114c8331c158e0ceb0b7582cec144e08bb24a09c30288c30909064e828ac1a5616b30fd985fcc3ee6178916428364410616fa184849968416121ea517b882dcc3ee64741176a85acc3f6608251bba838b410560e6b0695831142ebe17033de0596868d4209090618820c4712a4e21065485e242fe61ff30b59826cc14560c2b064e87c74145a1feca350c242416e61f7323a085acc3f6617f3069585e242d521f1cae50c2d7c121269c10618820c4102209910b819bc8496420c110f6483a3c2ffa44411bba8d6547b596f218f52833142d8a1fcf074787e142ffa59c104728bc72964309090f5293884195217890bf98202c141616b305d9831cc14560db306b59048443ee3775071683114d842175ea090c20043d4a0a8138e08cbda9c43080104848359442720a4b072585acc176617f304f985e242e520d910ff885d0415016c21840082424104a0ca90bc485fcc3fe6080b0b59826cc17660a7305c5830ac1b667bc12ee087d04150232f7061683834b2017bc18f8e83274185a0a2d0ff6899b44a422a691d0c8331abb8308010ff18214c1d1e09112ce085d0419f21fceace0c99dc3d4969c18f528bb54e3830c2d1bba838b4188a39f70baf57b0610f20e8eb760c30c45ee20a1119aa55b06153a2537162a8ebfc2dc60a5905ee8813ae583)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16ed0f8782d3cdeb208af2f2c834b49eb16f59adac87a929eb31ea5054e82d7411324b59045796d662f0a0a993b0c52d663d4a169d0ffc8201416e217f104519c5641b9e1f85070c82b6411b60ceb048382a1c41e21fccb8acc5f0c3ef15159922a87ae43e1e7e1905a757966134621370b7153966acb21fe72a0c55966ff3216e704f387b5c1afe37b51d528cedc1b0a0a2b0495834ac2d660bb30fd982acc13e61f7317a388e543d720b8f3f0c8333ae0b30a9d0fff832d47ee208b4bfccd4e643e0a086506c287cdc17fe171716f4834fc3e2e4e1925ccdc8645e8e7670a9ccc2a743fc6419906a182d0c1c2e093706ce8217417fe0e3f14b283034125a16b3179682acc5e8e6250a0ccd7a641a4e5418af4cdca6415c25418a74cc2b8c2dba16e2ab4cc7f8c16e61f730b5987ecc1cd60d2b16065ca66c4326e192a4c8239ca8317c9998e38291c128e0ceb04f58a8e2a933080106069c864cd22601927e488e5414123559064e822743d7216ed102887fcc13660d733d8c8c3445ad97b198400830041a120811050882a0418420cf1228c82f842fc21f17055387a9c63ca33a8a28cda4641a5a5e19288c5a4663d4a0d4f0bc29c6c2a23332651d18824345abd7e19869697866121a4218b70cdc1249c33090d20a45d86641025b911ab0598666b361ee2a30cc2a742e56495105658223454817219860699942a4331f272a0c588661742297ea10ccf5fc74622d4705218390c17fa4648aa0cc24345abe44199d188a5faf0330a9d0ff182a8c3d460d130f6182d72c03316f330a8827caffd3096104dc83162dfd32f4720d453fa63ffe0d8506ff55fa62d3a0c7d056e51fa63fc60c9d107082272d7d32e0104e382f1c19d609eb046d8261c6cad5de9849694522dbd31fff0b6f537a613360d9b05cd833ac13d617eb05238261c63d549e986c882844150151e99bba94522c3d30a2d3248507a6ef027ee98f529d9a43e0a17650572831142f0a1f8506ef82abc3f9e0d3316a68e43c729e16bd36749e3a416bd6ce9860699944cd2270d127e49d5447f8d78e987068ca5c616e38ff05238391c19d616eb04ed82a1c2f0e09c70513820ec153a169d18f482b742fba0d03066a82d742f860ae3045182af412b23aed07475d5a6153a1fc30bd882b8c1c1209a306d185bcc3de62e6b0b59826cc3dba0acb06e58f9b410997669be34829941b0a088506428377c41a20aaf0fe7909a4e8620b5ea134c3034a7917c69bc34834cc5e6a3a9106ef883442ebe17f536605e1a612126aa90b5e883447cbe1fbd0543833ac104e41a905af83834e3525da90fe78b534a85216e30f7182c249ca21fc306e185acc4e526ac8aed4c2de4b3523d6b17358d5ac2dc61ee304e18b4fab353175f15ef8d8545e1d71a98f5c83a3caf021f4ea0d4c7f8c181a66513348881349f92089d064e8b7fc2dc60cd317705aaa6d1520ddf3154991041d1d62a985af83034cca2669127e496ac4193a0e8f0f5c87eb43e9e77d10baf5a2a63d4a0a9d0ff185d8c8c520b5f06068a1dccca266911026907249f925851064e83a3c3d722dff1c0687eb44e1a0e6d053687d3c5dc216b3066985bcc1b5660510571828247f8e0b790be182dc4155e774905ae82c9415320c210bee958a65eca248116b2518a62e6a0e0d194b92424616e0a4704a3833ac13d60a87050d9a0a41d1d4c298b598362c1cf15429848487b8c447e0dc3396485e22d0530c01369885ff4cf0224f106488330419c217211c2f53f2610020e2b04958b724626a09b305d99db4419e609f33b4854f2610ca0d85180688344dce15dc9b94885d7adb9317fd190e537265c0275c9b8708a802ab9316b305d9828ac1016096b1bdb5a726153a0a950b6e82e32a3932f8d190d5872617323560a0e4d9944e58276f0af64c37f45fca1782a764c7ffc181a26a1064e827f41c5609b30f555ab263f960a2b1ea65cb263fc61eb10562838242de609f305f985acc17660c7307358392c14d6299b06895a32615460d12a464cc854e1930d2d1834543261b7a1ee2b064c3034cd220830bfa4c7f8c3dc616e304e18cd92ee9309090bc485fcc59561ff2bda4c2a743fc60ab306d9821cc2d660bb3063987eac12d608ab129b87b8c2dc60bc304e18cb7af2930bc305ae5652613620c6d070489bdc2f19514998069cb04e61141498f52830b490926a492d24999243fca6248b324de92488914649ba248204af4932a453fc456926125a0a1eb524c24b416fd4a498600839042e32295eb124de124125a0a1f05bf951245e4a094eba24c7c0c6bf554498f52821e4129d444997928d7a2f093092d050f82dfcff1148498496822dae093092d0f8b5412643d60a430f8195742ff13438904aa92e241b2a5b893dc4916248f130e2d0b6b5ee261c5a0ae6adc4c7a94188a26b6a5c4c7a949e12083506f28b2da87131ea51322825ec16f62cb70675827ac3eca6f08a2c4c7a943eca16e506f2821e470c24189289895c2283130c010b4e892649e120b9504ea8390415ba08a106818318c59a96a898600834242d3a0b9506b88390415ba0d03055e85a8415421ef504da87ad42d6a1753069488c3c15917089b298924c4cc126b0905d994c22be1308790bc75bc26150e33e8a784c2554ce120834ab84c38b41b1d670984bd8be146fd17b0997d3880dc54ad6b0984058a042961317fd184a5cc261b0a6770a984c2614ad8163098675827ac150e5d0984a38d262da1379093478833dc1a5a0d9504aa9f822f2130c31040894424156d4909846d9f54415b551098bfe85f645f5a236cbf04c20d4bc13097b3ea882dea9c1317fd05475d8262e7e0d2d178c598263f56341106355e8261a5a3a44ad04cf77c17261f25043183412a41353f1360487c14cee17c098b4e836547e556c0986848204c8ee20b450ba282314121a67f10bb7980241ade669123f8580261b2a0d2d04aa820d412f60ceb047582a1c487567f1b47891fc6106209912678913c41ade25050ba754fc6153a1fe306a182d0c3fde0d9d042e947c493e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64b8b8b2c300474620ad9066c85a6476c95e659d1888062dccb0c0d046b539963d720ca70b53907e45401466595ec8bd1af4cb0c0d329c98324cd222b312a325499614ca5784b132c300416aa1ed50720822441ce94c65b9608c034a4115465af3c830c2c8cb2d5f1d18939c2f0cb09090ff18acc4df4a171d04f687bb42f120d1304d892f62df4b57a5048453e9611b62f85306855e9618da382d160751e9610020d4121d256e9614aa0a34b5d2dc8645e8d4ba58b969029418ce0a5730d250e96168208b4bed2db5e477ce71a5056c82b1c3d8e2fb90b75837ac16b6177b375c52696792e236cb8d2d1ee45f0a3e66b0d2c7a94188a0c7904479ca94e2020ceb047582a1c7462497904f58396c10f62230b952c7c3411c247b936bc8ef9c19d60a871c41532961c5a2f35386855296161a2cb715b45129619d616eb05238371c631948a5a3c485b5c626a1fad3bc2502963d4a4d25063c87a94188a43252d928349c12ce09e7209256c96e64a6925049895612e64b0d5739ec97e14191d4325868b82cdce7b25f850527534963d4a1f27054b8311418f273d92fc2832dad24b1ea52d128311418f25e252092c219c3fce77c4af12d9894ef8a0c5739ec97e143e1d6625841b9cf64bf0a1f8ead12c24243d4a1fe3065682ab42dce09e706eb8311418f24f853ac29cf64145e37b5059f8a2942f620c85058e828ac125616b305d982acc13e62f4707045df16958a1f050432829946762758536e282214190a0ba706d38398c506a281705f15b716cb8a092727c283214134d65c5b4e28335c9f0a0c8504175a716181a0c01068482214190a46c50b9887cc411620b970bcb99ae4506a2c10a362d3e14e7b24b990716830ba958b1ea531a295514898a0c790f5297614188a7585066b99614bf0a098ea262c5cd467620c0d3b229fe143d4a78450622830041a12534539ec8e48472b21731065882124158e2b870b758fc2417aa7a00a9a2c5b5cab0963458f5282b84124e0c45063c9cf64bf0a0ca6aaa2c30041a121ea525c285cd4676254450b9887cc419620849062283034f48a16d73b22c38b4cca22f472bc29f112f48b33ff1c908331c158e0ceb0b758fc242daa7a38be22c7eb41c5a0c9d332899a449f915445aac283034ff0a7845abc290114dfb26651334893f2453ea0ae6a022d80e4f7117f8585d088112bf0b66791d18993829f0b2835263c5de165e6a0c9cabc2c38cc12660da50fd2839948e826ec0a5c2c7a9418f21ea52ec2956149b0a0cd6aec2c7a9411ce4d8586229d616161a26b6aac2c2434f971658584739cf628b0b64052242830b4e00a1f570f52831148d0961858b4e8dc5410257e8584098291c128e0ceb04f58271c2d8e3374a342c39bc13be08df042c85d9c1cfa175f3e428e564bb917c8584e382f1c19d609eb06638261ca6823920a242c7a94b20a0ba1063c8277c2eae0e6f046f8d3643dbe1f570f52831142ece1f5f398285fd44e8e0c0d2a60927e416bd7305870f82d9c3d4a0c452e825f41612d676f8ae82c29bc2ece1f570baf835dc19be2f4734489b302b20b1ea52b028299c12ce0e5706ab8227c193e1e9f042f8317c18f24f78ab02c7a941cde09df0fab85d9c11be0d77066f829bc3ebe0b670bab87b7c18f241e8a602c7ae473fd74058fca82c4410e9640584ef88344a00978058b5982ecc1456080b1fbb5c016bd821ea4a802c7a94bd8266f906168237caff16ff98b4e8236cc6120adaabfcc387c1cde1f570bb3835dc19be0a6f0faf82d9c2eae1edf20f482e843d4a0c4517a3905e4e43217f52a6082d7c4e8e49f985239242419d60a873c48507e611b60adb0675827ac150e3748bb7ccacc4e06156f996af9f262cdf31f5f307c85fd41c5a1edf070f839bc3eae1767046f835dc19be0a6f05b385d5c3d4a0c45120b9a3e4174241e8b47cd25e413d609472a60543e6154216f4b07cc7b7c1c5a08df0bb387d5c8ef14f79870f839bc1aee0a6f20f451de62eae0cdf05b3829bc82f20e6f3ebc8387c1aee2f46bebcc387c1aee41e8b6bcc236c15b616db0675827ac1bd60a8704a387b1c7b314979856d85b1c6ac26179aa2085a7282f30db3103b900c2bcf31fad17b882844193a378f221c599e611d63261147290ce419d617a318f05c9e63ffe34d904be837fa84f30d190b4c83902b8f378792a3c9e8c298f378791a6b951e611b616db0675981e2f0f308eb0f75833ac13d60cc705e38c99ac0f32e19259c501e62e5a6db8bfdcc5a7410260add053182af41bc60c8317c751ee6180208db04bd8d19c15b20cd9049a838d4170e1fc104d088442db73670904aa9d2e41c6955b9946c83362cb73172d22dcc204c106a097b05bd85dec19d609eb06f58271c128e1ec713b35bae618020e35049a8ab9c61bd66b98f528204c148e0e47067585bac157662b8a95cc95941c0962b984e3822ecb4117cb98f528311469ce3be71d185d2e670c23a30aa5cc5fec2de964b995b4830041b2a3b83164a87d3291730c6d0b8e5c2e63d4a1fff0607832cc161d7f3986758281c2e996f39848487f8c4eee37b7044e87b4c6bed7b3985868c2dab6730da50fd29ec2296730a8704e38c99aa6730a7d05bb58ce6141a0a3ea19cc204c11d61eeb0675827ac148e0bc71cf2594e6100209090735825ac1ad616b305d9831cc16e60db30505820c45ee20c3124f485e22ac7316b30565598e64eda0e42a31cd7824e1917a398b4e8241c150e23410be65c8e6158a2a0ea91cc39ac12d60d6b0b5982ecc18e616f306d98effaa873601933288ff1a8873080104848b4342f121f1d06c88ef64145560398f52831144f82266d16085bf663d4a6019332899dc43d721ea7062282434110633fea5ecc7b142f9173d98f52831144eaa619117dc93302bbb3085904be9976412ce395114bf5976612121fe3290c939641c8a094506a285e9c10ce1f97067782fbc183e096f0606824b41b0a515905d085e845e8e0ab30f59821cc2d6609b3063982e2c14960a2b0fd585c2c109608ab1e0c822743d72) (ReplayFast.packedGroup 6 0x8df06069c8645e8e51490f5c9d914c0320a09056785cfc121a095505b88220c1a5a0bcd308a82bd2ec9b710d232687fd49fc9464d8b4e8204cbf1a458d0fa18230c198609df04aa83034e4322f47300c99a44ec8a0a09070493f242d7e0b710558832741a5a17cd0bd69fce4120d5f8d860085a74162a0895048f83034e4322f47048698064cd227645070493f243e3e0ab1064e834b4e19217ad06bd8b5dc1699458dbd8687eb4181a768cb4c6c5bcc90ea1ef2b8c6dafa463ae2c110543833acf8ea08db068c82b62ed1b0801048482a74c03221f51026999449e6a0c9d0515838ac626a16b304d985fcc12161f4b05658232c1b960d3514b89a7248f4a0b5d0540820f41c420a21057183024138609b10bc48ac345a361ea8bd86d243416f20c0d33288bd1ccd22204d332893f24ba1b1fe3064e822745bfe0a6d13868bb842d660cd306d598142921b610d31065c4362d7a721937f458436181a601910fa88134cca22f471bff948e47c9a1ff30605826cc3f660af304c582a2ca819620d8fe7830bc1a5a097d04868811456fe3a30aa06c88fc2d7a0c0d054e87f8ceda20c9d0b76829b41a260cd30f6985b4c2fda71b505ae85f74147a2f4731fa83a3c121a2b7f1d188a5fc1b1d63f58b6c820043d4a0a091fe382dc43de20c2104908920416727ef50557907a43e9e0b25054c96cd45c017ef5bdc88e8c415b208db067582a1c138e2e0112645ebd63d4a0a9d0ff187ffc13fe0a17071b8303c1bde1f9f0fbf93fa43ed20c0d390c98064cd2221f510269d9145e8e23952602828249f9241a90b5c87b3c16e26851044e8b7fc189e16bd05368bb844e1a2051066985acc3fe60ae338da836ac13660b5d041182bcc2fba0b791fe387bc4135e0c210bc282c9415325628af3ac300411d61787072082e641579667584bd87dec19d617eb047582a1c3db67734a93acd6343fc562758fcc8236284eb1f8515735f1d6b0ea0ceb05438271c5c02318d17d88391c47fe0a34ac3ac29ec12f65ba4a43ac5acc13660acb06e58a5c43f197fb58ff18202c14160bb306399b4d475fe6a3506b58e632b76b0b871cc05aed612fa4e18a5dac3004150e0b87067585fac11b60beb066c909e415b175b586008336415b269b504cc83464500169b5aadc85a72936b0bc32a9a5c6d69d320a9ca8dac2a743fc65ab5057187b8c15461ea3068982d7414da1efd0f6e87cd2b56b0909054e87f8c3ffe78190b7185b741b7a4619061e87e4c3d9a39b71dc0592d67afe0ad935f4907e2b16b0e6b06b585acc18e60a2b05058ce8470197f358b4e8a3646ac16f35a5ca8313a9e6b1fad28e45dcd6afd27a30ab9accae42d8a2138a39ad6c542dfd7b35ad8a87c5ab66b2cf938c85acd6b62a17fea59ac5de4ea621ee2a99ac7a94164a0e050f9c8ba943d756d358f95984d29a6b1fff289a85b7aaa6b0a9505c6594d63ffe5835060b5e4d63fc61fab1506831aa926b09b91a529c222a26b5b1506ef584d618d625370b715f8d610020909058085c042dc21ee1341a960d41a665235211a5a8d6153a1f2b3ca48ebfaa46b0c0d221a82d9a846b7ed50fb987ecc1a560c9d05b3910d43f5a7834a21ad91943ecd783586968339ab06b5b150b8b5a0d69daa1717069982164a7a9603584dc87f4416e617730fb985acc17661fb30b95839ac18d63aff0695894dce7ab47e90b7154f563ed20b673aea87d9c181a51d51b7f9fb52ebab0c01185b8b2dc9f4a3a31049a838d419b20b951673547562e6a1fad2b2c8339afdab1fd10be882e849cc94ed58bb19b3548da956d5a92a9f55419ed46d5860085a743ed25b15052085fa4103208a706c082ddca4aa54d4b66ac7da4b62a090d05bb553563d4a0ab72faa85ff48dca66390723837143f8a16eb3f4287d1c3e455f55840982554578a45b9052a829ec1cf60ceb0b758271c1c8e0ac705c98390c14a617e2beaac5da41c5a0b77053e85cb43eb20813046d8336c15b616db067585bac13d60deb04e387d1c128e1ec70bf18ca941b6e1f2305298390c2fea417928e88bd1ca1295255a12a87da4b6294255860085a742fd21fe9299c87a94e4622dbf0fac511563d4a1fff2d8a87e7c188a34d917f08e484198e1ec70675837ac150e16db0fff85b7cbb2a275525ca56e561b2a0a0d386452e563d4a1fb921ca54e563d4a0bb9362050e5671e20cd8becad3c542d395d958fff8313adb2b300d04328bf32eb2b1fff065f838b48e2a6694bccacbd1c2da209d1055987acc1b6616b304d982ecc1c160a2b06858202c12d67864b34ac7a94188a7f151a6c9b7a4c92a17f523dc833ac150e3b690bbd87dec1bd617eb0f6395c52c92b1fff28e8905e45e8e509506978a0d4b8f150958bd8832141c114095864293292fe2b34d90fff9d2e42dbd4f15843e82b72ee2b1fff338a55c563db64014b38ade994c67147158f5287ffc8c615b15860087a942d3a0cb3370a82c542e2a0c6f0b4f82e7c1cbe5e15348a82434123d4515854e87ffc3fba0e02b48ac7a941cfa0c4532dc8247ac22b2fb50ffd50456156655c906d95785610f20a8eb70ac5a7410265815047e833f4102e0c37250a829f415bd4a15a90a85cb415bd52158f528df643f060a4704a3833ac13d608eb05bd9e054882b3a31056f5e05640320adeac0ad161414fa73e506f382f5c12fe7fe4a00ad85e419b17fe59fbd95f94121a67e4a7f2d99446b6e6364abf2d7c243d4967e5adf28e8c42e5a3be6adf2c5cb43d4a0c453ed25cf962d3a081325d28250c3e8608c3048b82c5c1a6e1737050785fbc18be0a7f047f93594121a5ae50f5283034127e0c4506f185b1c13d60947072791b963d4a087911b656b963d4a7f65049f85cb413c60cc7056385b1c3d8e0ceb0b75827ac1bd608eb05ad8251c2db6177b0622831e474620ad911b69bae2fecb1ea5334899944aeca0c4506f155d963d4a16c704f58251c5e8e4c0504e78393c1b7227f8b1b2cbd1c752238951aac821949f914d6586168278c198e1ec70675837ac11d6177b2f3252596161a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51d117a394254121a082f13a39dbf293fb539905ef5c7f6138e0bc70675827ac11b61eeb04c3893c4131d76fdb8c69afa463ae2ae729288b042b5fb3215357ecadfc9ce22e0135f48271c178e0ceb04f58356c11b60987056c893c4ef6144fd854e87f8c1aba0d4305a18367410ba42ed0bb1834cc4a9216b30559836145e8e6251179651df6e8fa1edf2dbec7a94acfa1f050fc285e141aee41e9055787f3c5e8e0ab30f59836cc82f216b304d982ecc14961fcb0515830ac1016096b38d483274de7221390b628803aacfb0d773b348bd1c1b0a0ba10559836cc2d660bb3051587eac12d6447d0b5e97ef41d1d747da6e89ae02a8fb1ea5054c8cd3288fb73d50f715e1f6d0fa0da314b85a1f6153a1fe338da82f0c3dba16a3142082e32bf7b0e0d2b7c5bef63f562a6533045def63d4a173536de87c141bca17e5060687da419be085904be824b48d7a4e590f9f5b6f63ed2092d042c87a9418f20d85066f825f4181a46bd0f9f99af4bd7a41bd9d18882d49cb15ebda72c87ae45c0216cf3ae487e3acd7b621928a451af610021fff0fd689a84193a0e950515824ac626a16b305d982acc13e60aab063582a041b7a1ee3071083634181148bd8fff83614110a0c850742960f4c87a573d0f7b98bb43f7d573db99e87cdc17fe171704af822dc16fe78ecb99ec7ffcaa7a1eff060b828dc1c6e179f043f9e3b2ea7b6ba53d32554f618021ea50b4e8204cb62a17e90ff48306414ee09f70ffb8243c2f6e0db7063c839f43eb208db066d833ac2dd60abb04e3822ecf87a0b930f9297d02f87b1ea505e28fe3ad87b5b15050f530f62ec64fe8ba1ed6c543e6d543d9a529e992c87b1fff2776510f6a07a08f6bc1ed6c5412bd583d8fff85ba4101e5b150687540f610020a9d0fff832042dd21ee904f482c9c3e4e0a97043b839dc17ee080f0507824042f3a0c5d056687eb4193a0a2b0715824ac165616b304d982ecc18e617f3074587e2c2e961f4b066582b2c17560e6b06258232c1b961eab05558352c52e20d85242e824243fc644dd06098270c15c63af705d185e24144a1f710ffc513763d4a1fe30fff8344cffd2655d05d0919741b7a3f510bd282694fe921ee30b7182edc3f8608a3046985e14136e745d27c89d6d41b1a0b25054c8236c18120ceb05b88d8b2cabb09090ff187ffc1c120a0914ff826c41caa0dbd0bc487b8c2dc6172906c68234c1aea0d352764519763fc61fff072a836f42dc60ad304698334c1aca1ed105689c1641aea0d34ba2ec27143ffe0e111bf2511763fc61ee30b718270cd191485d8f52821e4196d505d8b788368c1809405db7ce85c9c192e5e9cb7cec7ffc973a0c17051b99944c03244ad1c0693fa4f3394b9db1ce82b841a4e5e9cb1cec7a9410b20c79228e9d674122e5e9cbaced9674124e5e9cb2ced66742fce5e9cbcced88741455599da4ce8399cbd39499da8ce87b9cbd39519da0ce87e9cbd39419da34e82d9cbd3b6651300c912b4701a0a2b06c2988728d3b08010484825f4853a5ced0b7087b8413c25c1ca14ede4d4621a569906c299c74701a58b53e82828ac1c560bb30b59826cc2d9617cb055585fcc3e9608cb30168223412ea0d3528da59c76100209090f5285b843dc209e1318e937b419cd631d854e87eb4193a0e2b04d98232c3d5608b5054a96fb28a3b08010484824c41a620b31042b8255c13ae1fd7069b85d5c12fa0d850604827cc1766092b04868adfc193a3a310fd68a5fc15ad621d8b5985fccd74a61e8ae0ec7a94153a0859063c825f493da5ded067387eb4193a0a2b0715824ac2d6609b305d982b2c2e5608cb06e587aac18d6297124da96fb616ba0a9d0fe8821949e6a7059041e8270c15c55ded8f5283a349bdb17d10fe882e843d720ca70b53939642fca4dc8a4f6c7dcc3f660d2b064e87eb419ce090d15bf910629ddb0c7704f796c54183d66ed860087ffc10827b35050b5abb67afe4b95046d89e1483f162edad8a835fa85db5b1505ff5f3b6b62a0afeae76c34cc89596ced8fff85da4f1da54ed84fb821fc89db5b1505bf5e3b63d4a1fff35b687f94c1da0c790607583b63ffe33b106f787e7c3efe1fff04ff8285ccedb0dff2db69edb62e5a6de8adb6d1154eb296b6d8f5287ffcd55a4fad04ff8285c1bde1f9f0fbf837fc188a4c6d060699a44dbd21fff393c85cb4d74a4c050f678313c94da7165047587bac17d60ceb04f585fac198e0bc705c39b1b294db08db0b6d833ac1bd60a8704e387b1cd8db354f1290531b63ffe0c2d07168d3649a6a0cbf222a8d53c138e0bc70675827ac11b61eeb04c39beb674626f34a7d6c7a94d66a5b153d9a85bfc1abe0a1f2cd687c142fca17850fc282ebc3e5e0ddf393c8b7a48b5a3fe9071697a628b5b6ba52a1c5e6b61c3264b4acd6c3034a35a3775393c93862a35b6ba506ef8243412aa727904a78f5fc7462297f38c687afc47ea1fad204a5aab618021ea50b4e87ffc2fd21fe9053b87fdc181e090f05879c2e4188a56d4a256c30043d4a169d0bb1824b419a27af5329687fa410320c190fb483034e432601933488813418f20d8535d293f241412602d26029743416e21eb736748220c2f6e1785299a594b618020d09221687cc411620cb10fb483034e4326691102687d5c3d4a0d8535d293f24c05a4c05245297434113a095506cb834b4d9d216ed0bcb82f342f0a0a99059285c1c4dfe0e04a216c7a9418f20d850bb494d34805a7fcd3016c3034ec89402db88697e32ff9b6ba5068487a94102679cd0fa282314181a721928a487ae4c0326691102685d3c14124fc9044182dc4ba1a6ce9065785e1415325334bce6d3b3415be0c0d390c906a4121a0955334885af49f9225f714bb53b363d4a42cd058b83034e432669110269d9349f9217852e869b3a41b5d42cd8600834243d4a085938869dd342fc21767057383034a2921eb932ec82a9c3d4e09e50bf282054783a08831fd68d6faee9b1ea53b2685f942f0a1f853f7494e64c41a6ce90b5754d361a12081304d6836b4175a) (ReplayFast.packedGroup 6 0x41d32d19988cc115a09e706eb829fc82061f5ead19c219c18ae1f6f0bf79040c14dd623397a8930cc3fce0837047f91b4a98670c01068491f4c1bc208c90f9382c5c2ece0b0d06c28bb545f9a650327e482b9c193a0d95055385eb42ffa4d30a3e9daf4c152e0a0f23695af4e1a1251d305869d74c8da61749190a83614ca064dd3bd0485b5aeba717371d18977a411d61eb906758393c139e0a4725845474e3eae09df23695074e102e0c37220a823ac19d60a47070688632cda7097d056f51b4e1a120813308983324168a1f450462821dc10de16ef0ff7831243e266c3d0bb1834cce6a668d304be839bad1a7635305d0838341cde3a3105b0823ac19d65de90fed8291c3d72088f0ba785ff44472248105818210ae6a70d6f29a9c24b480b96353ad2485d8c1c1a7c53047582fac19d617eb064d8356c11b61f3b04bd8291c2e8e0b871f2f9794c1cdd7e53a52982b72bca71ea50b4e8dac4172a0add31299738c2fca0ad9066c9294e2e32173d0bfe8210ac4a71ea50fc29e44af8a71ea50b4e839bc12fa53930f8285f943f0a0bcf2fc9833ac150e65030bb78b2c416f609eb2e8457e4e18020d5b046d825ec148e236d39c9839042e3208d904d09dc4ae72709412cc954e4e1b0a789304a082e5493260a8706758236c12f60ad9068c82f3cb3276c93165885dba93270c01394982f3cf4620d19066d85bac11761efb044387d1c2df21ef904e0829c457ea31b3073a5ca4ed926176f165887dec2fd61edb28895b24e1002403128e885ec4a12a565105405e24e18020e41204987b6c2fd61f7b05aa9dc4a81270c01066c826849226097b3b89c28d41b2a65030bb751c4eccea5d133d188ab9c150e0a35067598c4e19361f3b0ba39e44aba270cdb0b7582a6c11761f473c8987d541469791386ca8348cd227097104fc5244e19d60a872889d2e54111d611386848204cb9461ead04d6836b4175a16f7064f82efc1cfe0a4906a4913b42ec60d333e5188f943d4a169d06c28237c85460b0d33b182f942fca1f850bc2838bc3d5e77632e719fb8cb7c616fb0f7d833ac2dd60a8706bd8391c52c20a34adf1c7ed410ea17fd37fc90f8cca067608a1f1c30042d3a0b1107209a78c15ba0a87067585c6c1ab64a4905185a78e173208d5046c828d42e322bff06bd5fb8e3fc60c9506ca85cfca3a24ea30fe185ec4181216f10fb88a5c47e42084d06098272c2d663e10ae71c30042d3a08eb05f58dbac19d617eb0bfe8356c11b6097b052382e1c15ba0a430b9e82cf411b230df051a5dd8e74627cf11b7559d8e11be7d631d18823ac19d665030b7d85cfc1b2a67a2a1b1c5ff43f697d63860087a94e8c65c63293183904acc6087506e082c4415b208db066d9bfe419d616eb067282c6c17f60a87068d9ee8aacc716fb0f7d833ac2dd60bfb05438336c1af626b0a931c30041d020b552b51828d2b8c70d95328185cfa98c70b2304665d18e2d3a08eb057582fac19d616eb0bf58236c3d360d0705c38336415ba61c906cc822f4197a0bf1041659e8ef9e21fb4a3d1c340c15e97ba3860085a743f6a08750bfe83a0c15220add04fa83a041b8278d104685d68e18020d5b0b7d87ed410ea17fd06e085c6293470c013d188346455ce0e87072085bac154254b8a751c2b2cf00a16caab51c30042d3a097b0fbd833ac2fd608eb054387b6c49c20e40a151d2e743fbd7ca38bb19a922b9470801054e9c48c1c2a0915068a87a7c173a783d0bb1834cc1c3e097d155287a945ea24d2305f285f942eca0ae50fc29f48c1d1a4523068f82c34fc065323a7d28cfac642a7f82be91c5c7cbbb20d2d2a525348eaa46297f0b8f5548e8a4647fd068f5148e3ffe35a0bc91c7f8c15c60b8d05698a102e24754232b119788c9a6a17631bba5788e12fa66232c1e85d8c4d49562384969f3b2cc475a230bb19aed46ee95a23ad8a82ffc9a6a41490586834fc9f5a0da50fd2829941cca3f4729325508e89fa77c30519834cc1b4a1fa5053283994f9da583d269a884e412fa090d17a39ec22ef871ea52f619f3b4b07a5b15269a825f4b3860b0d190a9f80c74627dc3b57e82f942fca1765057287e149f4a4de914bf9fe0ab3876ced069f5a70e138e0bc70675827ac11b6098729ca5fb0e3e0a48bcaf61c2004153a17632ba182fa41bee0d771fa89530c2eee601938a888134a07a08f7290c8b804178e09eb0f7591062a9870b0d190a9f80c746248c31658823da91871ea507468e3fcd5fa0be50bf285d9415ca1f8527d29fe0aae870a9d0ff19490c2efa1f7d04ce87e7419be77bd04be820fc161a32152081836143d4a169d30a187cfc1b2a0a3534a1dabf41aaa17e51fe68ca5ac2871ea5272187f0c125e1f85357e5390e3ffe5a43055985acc19561fab28645690e3ffe2f4731288eb5ca1915243a12185cd497394243bbc087a94a2067903220187c1417ca17e5057287e142f0a70432dbe82d7ae087550305868c854cd05404387469fe0e1802169d194b8291c1c8e3c97067585bac13b60e3b05fd82a1c2f0e09c7051382a6c3f360b5b041d87d1c184e095518f4828d4172a0e41056e85c8c17320d033544823645a5a09cd0b8c8276415ea09b50fec59a0eca064083055987acc1b666d950b59826cc17660c61053982dcc14560c2b0405825ac113a0c9d379c98834ea0617ad338187ae44b0a5734a041cbd1c5daa4c6527e487ae4193a17ad3381cb2c41b1e08cf194b825542ffa0e47051a85bac172a0a9b0fcd8d47c1ae2393cba81de8242d5d5503a4fe9940e806251d13dfe5e40e3d4a0ba12f0185f94c80641e8a881c25f4b0060b5ea081ce8c4fc0720b53d9c5780e18021ea5320193de416be51e90672827945c0208b30f5c83a3c178e1f4f0bfe827ac5fda1eeb0b6083904c30a38f4b201cd64474614403a9fe9400cb007097d1f2f91df47e6a0986a801d1ff48efa2e0104e382f1c19d609eb046d87bac130e5890a3fec2c34b5f97bfd97a38a8d4626a76d1155483272a7fb0b5f04be83614e3fa2e0124fe83a348062)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadd3f8dc35548f455f1b860087a94123608db0b7d8281c2e8e087505488370413820ad9046687e141645431b9d18823843ec208eb06758246c2df61fb5043a85ff41521591b8f5287c44db9235770f7d820542dd6261cbf0dd1dacc9d61f570baf83a3c18021ea50bfe9e4c4192208911a8f9906c56fe67eb072082e842e4241e91c2f822cc743a2f0eb20dc5af43f7a3e5f18d582a1c130e365f06c1833ac13d6385f0fed8209c1b360bdb05e3937aacfd70c01068487a9482d6582b15bf8e3fc49e20e41056485f9416a2385f194b537aee3520e8f0484834243d4a17fd3c988e134cf020c9105b68af7c3f8a1f4f04ec82b243f9e1753111c82ca4447e16c3050c85e243dc60ac50fd58f37c98524b34be75c20345daa2fcd33a89c2ac9f92447cb275c7a9412fa321520b59f80cced6576b38b58e3fcd5fa0be50bf285d9415ca1f853fc155dae52fe16d6b3b5d374c8205476b8600834241bc20be10ff082b9c2ece0d9504be9a5ac1bfa6d6b8b4e960ac4aba0add06aa87bd417f644a50bfd5a5ae41be0c74a4b5d6c543d7d716b86ca939aaa2d732152f35828d282d708db13c293e92bcd71ea534a185a729cd76acb22558e602acd75ca31fda825f456fe4a6b060682f7a94d77f990f5285f9411662e0104e382f1c19d609eb046d8291c130e24f1370089574783d686b863b87ebc15de17ef3bd582dba80d70b4f0f5c8f06448aa466505255deae14de097d14bf59eae13723c19155b8fcdc54ca0a4aa5d5d6c54116d73ab8b4e82374d66963ab87389318a875717fd17955f6ae7ac2169caed5c7a942f0a0daea6d5d49d416b975ab854e87ffc16ba20d506de5e6ae1cd60d6b0b59831cc2de60a0b30f4586ae3d4a56ab040b831e41b0a532b04be85d9aad577cab19d88361415be097d10c68251c13d60b7b32818b2c4117d7cab86c2992ac3eae4cab8f52831e412fa532ab255ccec4fb9544abb45582a1af15709550696830d2d1570ceb06968a112e1571fab32a8831aac1570c010b4e9612ca65616e90bf487fa414ee09770f7b827dce6560e0d2e0582362e657405d0fbb54cae1802169d309582854162a1715073b831bc153e169f2c9590174163d592b87068247c146a097b260582deac2570d09391587d2411920d270f938259c13ce4eb307068c8542ece6503165882b9ae4570d0923e5824c416921749054b8355c1bae4acb0fab99f2c161a32153be5560ae150e09870675827ac148e0bc717008ca5aff971ea5059282a64a5723560bbe5d940c596216d6b3e5dd67419ad47cba9e58215c10ee086f047792b2c8da553cbaee5822b413ae7dcb842c9844abb9778cb32e587d7c1c3e55cb842c9712acb971ea5042c9112cb8960a2f0fc282e3c121a79acb0e5c2004153a1735202e98064409a715105f4910f2cd971fe305718313415462840b565cc85459614acb84dc9bef4926a0ab306d9821cc2d660bb30639828ac12d608ab129b911f2f19709090f5287f8c10b2444b2e25832b42d5a1ed7057b82224676e0a2b0715824ac1a5616b304d982ecc3f660ab307398372c13e60aab063587dcc9c9617df0faf9c52c167e65d90bf29d92c5c0265d8b8a5c2a743ffe1fc324da87b8c15c6083d06de5392e2e6a724abb25c271c178e0ceb04f58236c3dd60987127882e3ae497080117a3828241c120db134185712e10025ca30f809912c2e6a708ab225d017411ad444b872b8227cc225584b8400824243d4a0d01058085c0415c216e10f7083624124e17270fd38399c3dce72f3301a99a2c3f0a1ea5042c82d9ccd160b0d3f0182f942fca176505728c8549f4a4de9065388db4148e0ceb05439010cad15418b8b7982e2c3f560c090fbc85fe415c5568bbe048339acd17548b236982d9c12fa0b0d3f1a8b804138e0bc70675827ac11b61eeb04c3893c4194d548b8537825f48ff9448b85d09602af1170bc734e1827ac130e3e5eb845c200412121fff0498834c416620c89054483a2410ae09d70beb87f5c146e0d370500838042e12650b05d087a942eae097d05869f80caa1732153ee15942e1b0a1ff10b7987bcc13e60bf30b59826cc17660c7304b9839ac1ce617730495829ac113a447d0b5e85d5c161a4103190a9f02ce7022cb1056b5f02e12222d6cae05c236c4f0a4908a605c33ac13d609c704a38b8041c1a3cbeac05c7a943fc61fff33f98250c14260e13070b8345c166e0cff0f7f831e48da567f38fff933cc2d7a17590496973cc3ffe55f304ff8285c1c6e1f7f36f48e8c4600257e8aaf9c25f42ece080104849ebcc2dc21ee106c482f9c2fa20b730bb987dcc2d660bb30fd9839ac18d60d2b39995ebce3eae09df0faf99b4c8da572f384008242416020d8923d95f3ce3ffe5cf384f7825f414dd4cf38f5287ffcb5664eb321b9943cc18ae09ef0bf7831e4eae550f3a7b982a5c1aae0dd7041b94d4c19ad4f7384968bd44f6e65573047f9adcaf6e71ea5063c926cad6e71fff0507829fc13fe4b9d049f50dce148a08770437823bc2dde7352bab9c24b4aae71ea50fff9fecc2f4e1fb70bd787dbc19de0aef04f7825bc14de7ec31d18823ac3dd624550675827ac3d720a4705e387c3c169e2e011ebf87f5480e61fad064e828ac125616b305d982acc13e65fd1284a8373c1b8a0e1913da8c2b280e765d905b75fece1002090917a89eecc16020d8905f391ece80ba1f66bdd9dfacc746208eb0f7582fac19d609eb0bf58291c178e0b8724d9966cc16fa0bf706df92e74187d59b3a3698c404582149b38fff8203c3f7e177f37ce828fafd671f5f056f9844cdbd14eb38f938219c12ce09e70ff394d4c11cd5ab3a559824b4be654ab3868487a9410261fff066482914168a1f45046287e9c18ce0a57043b821bc11de16ef0f77837bc103e0c490f89831e4d1a55f338f5287ffca6660ae1049387b9c2fce0c17048b831e482060b66b999c361488f953338fff904cc142e0e370407827bc2f3e1fbf0bbf87ffc9fd26de91d18823acca060ceb065f984ce12f65b94a099c7a9418f2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae50fc29fe0c1b2a5e6b3f335859e1c3e56c71d185f99e1c3e097d190a828d29ccf0c010b4e9b29c162a17150f8a8359c16ae169f048f98a9cfd4e097d3f0494a9c1a121ea507469769c151e17fd11b68af8c148e0e4706a38324419d616eb06f58266c13b60bfb0f7d8221c18f60ac904ec87ed4183a370f0b7a998e41b520c6905ac83052bb4f0d0904098220c4ff20a4706758266c17f609c70f7a82bd43ea2081d0564882ac7d7d7ea78f52822cc5c0209c70675825ec2df61f0704be820d4a54e0e8d27048eaaaa54f0d2d0f8f58a9e12fa317f1bc29782462fd6ca786c29929a994f56c704be8e8c4b5f964a7a1cd83a34a98e0ba13d639ec9c2ece1f572393960ac83d22e0104e3833ac148e23811b0a8e8728e4f16bd3e235ec9e18020d092b639f49c17c21fe10b4e825f4c08d7d27860083424153a169d1d1885cc41162085904be9f11c6ad6582b22138228c107a1f633ad58277415ba0d0306aa9189cd04e0b96a313c7a9410261f8538038291c1c8e0ceb0b7585e1c11761f47055e835641bf216f904a98348a884f169d38da9609e441275aab413d42542f6275690b7987bcc2d6609b306c585e2c1cf208f8bbe3c7f8c4fae79ab1aeb8344c3de6086d04d985c741b9616cd05c650f1e15660db30bd985acc17661fb304e5825ac3d96787cbce3c24243fc6228f0f69922e42f1151c7840087f8c15c616a30689821b4171a30f10fc655b1e17d67e030bf596ed2f58f0d090409826b4175a0de705eb8237c2d3a3a31057582fac2dd617eb213d5531ebc8e08df30d582b3410b217670fab9b91c2d7a416b15bf960aca28e1fcf0fe198d1c2d660ab30f528bd1c83d2356b3ab485f94d36a0aaeb1a3c2a742de609cb0fd582b8c107a75ab0f6e942542f622f47042685ecc52e21fb30f655451e3d4a1f853d185051e3f56466512ef5791e12fa4446b723c2a74f88e2f4706e882acc1b660873113f85acc17660c730fd5825ac11564daabe23cd5ac7ad616e30f718b9ac13861fc3169f5111e18020d090b4e99a1c17c21fe104649811eb0563b310b4e82b74dad60d0306fe87bd457523a1ca3c3c2a74eb560b5d0b9587cac2d660bb30fd5825ac88b97d8784008bd1c15022e6b05d882f0c1c123ef70b79958e452e16987bda49fed476b2356b151a85bcc2d66172b0735894dca4ea3d6b173559a1e18020d090f52935ec2e6208b10ba4826042f02084907248c85482d6582b388385f942eca0ae50fc285a7415ba09970bfe88db4148e0e47067585bac17f61787041d8eda41a060d553e83828d42d6a0bb53f8d820e4139a0959055e5f41e1026329706818291c1c8e0ceb0b758271c144e1f470b9197b246dd171078b4e8336415b267fb36209fcd415ba0cbd0b9e822f4e00e0a4706a3833ac1bd60b1b06dd82fec138e0a2704ad831ec5c020cd10468837d45ebe1ea504098247415d222bf1a205c01e3d4a08430521827945c0209c7067587cec2e8e2bf504fc59fee2d3a49fb056e832f43d32173d051a836d4176a084305238391c19d616eb04ed82d6c1076088704ec85c646e1e1fd8a4fdc7a94c1f656fb06758291c76c208b304aa828d43d6a28aaab7dc5a7413b609c705138b80458220e470b7582d6c10760add0f5285a7410260cbd0f4c822f42e320a3504ec85ff4136a1fd911ac82d94c68160fb8b4e9f5ec19d60b1b05fd8271c5c0221eb072385bac16b60add0b8c832f43d32173d2c8d823443de97d7b8b4e8356c148e7e52a6bdc34241026767b05d68c85482d67e032c1587a949cf66afd05f285f942eca0ae526f49fe0a9cf7687b0f525d9ee1a12169d040983344b8f60aeb05f59f80c2dd617eb04d6909ee2ff60b87204d571ee1a121ea5040998aec3d5a321520b5960ac90f6687b8fc28d35a90f70c010f5285a74102649bb0bfe9abb42fca0ae526f4998ec46da49a506758391c13b609c70b75820ec6d620bb505ca87b5415ba1fd9041c8390413b20b031436979d411da33e4a4ddc7a942d3a46bb0bf28b80419b209c7067582b741ab60cbd341d828d28d77663b06758271c7d620e470b7582d6cb07562bb8f529a76c17ca17e50bb282b943f0a178537fc984ec150e0e8704c3833ac2dd609eb064d85e6c1ab6097b05238316c3eb60d9b05e388db41c860a430bc7830041a1208132ae894124120617d3249d82e542f6a0e410b8c835c4949208d906948c6fa927775a3051a87d54c4e9613baaed8c8549bd2663b06758271ce47626851f58598ee1ab60a4711b6887acd076739b1ccd5c8ee1036080704838271c151a3eb107238f25c2dd60b5b0fa38309cbfb6583b9b589a0ee1802169d05ca82b741c82171905cc82362bfb70c01068485a74102617fd2e7887ed417820c910f6a8390415920add0b91827c41732175306d082e4c12c654d0aaedc3424102609ad15c091a6c148d69db86848204cf1b647b12b6d893c4d5da08db04d6833acacc65e5aab6dc30041a120813054383a1c130e0ceb0b75827ac11b617fb05e38336415b22e01048c826b41c820b55287c5e36e90b6595b05438261c19d609eb048d8356c11b6097b052382f1c19b20ad929cd830041a120b95072085c64c3926d5b0721829d45c020a4905485b56e1a12081324d1826b4711e6be90be98290ab2b75e5b06758356c11b60ad93b9a85c64172a75a2af2dc30041a12169d040982fec94b60b95056e83904b8b661c8a52dc34242d3a0813043a82b7498b65c5ba0b5826b4fe354c5b860085a7419b20ad93ed5832f4117a0dc12f3a5216e2d3a16fb0f7d827ec19d616eb04f582a1c19b60d7b072385d6c15b277350b8c82b74172a739bbd4d828d2a7370a3515739d68a87370d090f528204cfc361ead04d6836b4175a0de705eb829241a9217130b9f8237c1b2a097d218d9e26ccd3674630bf287e14b9c5669bb14d91a6e19d6709abd4dc7a942d3a0cbd059e8d5842fca0a42b14dc7a94193608db04bd85bec140e1747051a9d01484ea63aabc4ddc26c19d616fb21b197c6ae137169d05fd82a1c8137) (ReplayFast.packedGroup 6 0x482f052e82df42efa1f7d05f387f9c106e17f70b778367c177e177f04ce87e74ef7a083f042c831e4e24617f539e78337a905f1fff303b85fd4ab9e0ae1049385c9c3f4e0e670f7385f9c182e1ea5063c830343ece0b6739e7d329cad8e097d05f285f942eca0ae50fc28e8c4a64555cf868487a9410261fff223b9a61cbc9e0b450fa28319c14ae0a77063787bbc1bde0c490f89839bc18f2097d33a79633ce99e1735216787e14f99d42cfa6679f33e179e658f35fb9b91a999f66752a675d33e181a0d6eaa67cdac418020b9538a798c4ab19f1ea505d087d8474627c470475954dcd7ee0ceb05e785d1c3f0a0d2320a759d3e3d4a16c305e187f0c179e1f853ea787d8474623d1520a75f53e2d3a667530169b91c1ade75ab0bee82554146a0b95056e8be14829d714f8675823ac8e260e40a0a7c326c3e766912af27c30041a121ea50b4e87ffcf71e17e90ff4830641d2e09f70ffb8303c1b020b77063c825f4809e16c30fe1836dc3f0a1f59066d85bac153608bb06fc87be418520970a027c7a94c05a6e4732c79afdc3eee0db72e0587e143eb17b8f8f5287ffc83ee0a17071b87e7c10fe1f7f0b6f918c4181a1fff051f9163ccb1f553737235163e3d4a169d0fff9b91c2d7a09553ffb8a5c4851e0bc30fe19d6ac1a5e17dd0fc294a3c15ba0a8706758236c15b20e19062754a3e2d3a30e51d1850a3e153a169d0fff92fdcd7ee0d2f3d8782e847462356b047582fac15c60ceb0bf5820f411b60b873ad587b74d8ae0add04d78366490220c4ebd87d99d4146a0c9505ca9943c5e8e0c61055985acc13963af705c6821341a3a5c0eb287c3004153a169d0fff8d5ac15c608a3041e9d6acd8ae09af3ada8236c19d608eb040d8201c120e0a87072082a3415ba0df104cc979d4105a0cf506d05703e5e8e16d10bd085fc415661eb306d98aa042d6609b305d987eac1a16096b3c9187aa2ffef0acb0b6587b2c2d660bb30fd985bcc101617b317a38a8d2d7ef6677054e52fde12121ea50fff85e143f0a09af069785ec4a62e2f4704e882acc1b6616b305d985bcc1c16080b06049c8e47a0d41f78600834243d4a169d0409975dc2eba08fd067e82bf42dfa0e93040b830dc16260adf063c825f4431a0a4707238251c19d616eb04f5823ac13360bfb05ad820ec3df60887056d980b474620c3f1d5582554172a1ef5057a8390452be0c1d055082b246ac20ae50fc28823c2e315d778f52955dc18f20c0d3ddb555de67627977060699adaf2ef0c0d3db387f7c19ae0b5f04be82a7456fe3a313723954dca8ee082f0fe1999de2f62531717a382acc2f6616b30fd98272c3f561ecb05718a5c4107a084d0f6e9d6aaa8ef1ea50fc29dbf288ef1ea50fff825dc10de099f0bcf831e4cb6d60778fff99edc14ce097704cf85e7c5ea24cab070f59ede10b273b732815eede18020c41040b9b29c11cd73b78f5287ffc2e4e0e670bf38305c18f2448b3055825f416cd65b786069839c1a3d79b7854e828ac125616b305d985cac18d66618a0dbc5a74e36a0add0451835543d320a83055e59ade18de0b1f07069839ab56f169d040987ffc3eba08dd04a187d0c11860ac3064982a4c122e0b170b9b8283c18be08ff04ff9acd42ec61ea5042c831e4de6e097d04ef5bcde13be5b3705d099fcc2fea0c0d248b824fab66f7337049f83034c39573378b9a82c34ca066e470406954dca0ae5c371ab594b9aaa6f41473cca82a74626a27d73cd58d75c2de616b30bf98242c2ed646370571820f4154647870f6e9df1a8c6f0a9d0ff182f0c13861f633ad58344c3fba79c70f768274ab86f0a9d2c4b85cbca0ae31351ab588eac95ae0bc304e187d8ceb561fdd051e9bb5ce7ae16b30bf982b2c1cd6211b14b885c74561a5949064a90eac1c9d73d7840087f8c2de60e0905048a8d41762098d05b887fcc1502171d118d826cc12420cf10ff68262c1b5e1ed33fe590d5c139d6ed78559836cc2d660bb30b798202c1c1229ff04c685c7295af0909054e87f8c15c6083d3ad587b74d8ae0daf3eab82acc3d660db30b59826cc176616f3068585c2c131617ab0405825ac1c120a0905d1826c416e279c7046985e24ff9617710b948273c193243578f5c834e2faaf7d8722ab85bcc3de616b304d98372cf4ad4557840082824546a0b71049082c843fe60c0b3fe5826cc3f6609cf04c5826ac15161eb90b6c8d5faf4af17f3048582b2c1cd62a3514b892b44171a0d910bb88b03ad8af43c73ec3833c4141216f30f7985acc13660acb07358372cf0f9505797a385b4418c20ab30f59836cc2f6608730b59826cc17661fb3063982d2c13960a2b065587eac1a1617ab0fb58202c12d61ecb04558a5c4932e0ae3254b9e1f4a38d4997848482a743fc61fff05e18270c3ec60dbd04ca8344c3fba79c704e985fb41a3a20710bc452a5e12120a9d0ff182b8c75ee083d05d185e24505a0ad3066987b743d5217f104265625e153a17b10fe194c5c5e8e0ab30bd9821cc2d661fb306398272c3f561ecb045582b8c52e2083d042687b7450595317854e8d5aca12a0ae30b7987bcc107a16b304d98b9ac15960dcb0f6e8a5c410994917854e82e8413be097d1d18823ac15d61eeb067585bac13d608db0fed87cec12f60a47049d85aec17b65ce71ab59f11ca5ce53e72bf385cbca12a17b10fe19d5a42de61ef334c682b8c2d6609b304368362c2f16267f073c8277411f157e7a77387a94110627f90672827944b2a0d590f7c54f9e3d4a27d73cd58d75c2de61ef30b59826cc1b161f8b06e599b9c2e5e0a7927738220c4ff2547d0672836bc4b2a1f19282e53b9e13b20e4f0bfe92d42cdcf0a9d0bd887f0c15c666cb041e87b745cd552e78f5287e14bb5675690b975739ef41216beb673c7a94123258e7056c8279415b63c5911b65639e2ffa0919044882b6463e20838b073ded9c3e4e0a97073b85bdc9ecf0d772b638e8c47ea2550b0f525ed9e9cce0a1504b38355c193e6167070f95b1c3d4a097d190a905acd5fa38ff05f285f942eca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173532ff674063d4a68ff063c824b4d1fe176306999572c2feac50137df85d5b8a0365ff046b61406153a1fe3347f85d8c1a66de01052e85df43efa09130b77826743f3a77bd041f83654161a56c71d18939abbc0368ff0bb1834cd4c02086f044f8217c3ed22aa53ee585fd488eda601b47f85d8c1a669c010477831fc3ed2092d6100a4804174237b5042c825f4aae59201b47f85d8c1a66545ee100c3654161a56c704be8e8c4a2d59c01f20087fbd68020e3f0fb483034fb95b40186ca82c3412fa48c8f200daffc2e6a0d950586834b4d1fe176304be90524effef0013dff8e8c3e00309351e4b825ec3ef60ceb0bf5823ac150e1edb0f528ae042fca5112bbffda3fc2ec60d330fb49399af7ff08eb0675984cad7ff090d0fb49a7fc10b257bf347f85d8c1a6665ff06b7959ac12fa41bcb2ffda3fc2ec60d33060690172d3ff092d347f527fe102608ad06c987b9c13ae16f704fb87dbc193e169f05df85efc1cfe097f0fb49a3fc125a0d852bf28237cd1fe17630699953fc3fbe0c0d2151553feaf7e68ff0bb1834cc161a439ab47fc7ffc2ed2643d3376960f4955e54ed042c87ffccefe557f25d5838daceff1ea50fff95efc14ee1ff706078243c161e0cf7385c839f418f20c45276a87cb416ed557f8f5287ffcaf7e693f3a3f87bfc13fe0a3706f785e7c3f3e1fbf0bbf832fc1bfe0c450fff9b1fcb6da354f04e382f1c19d609eb046d87bac130e7d9537d6934d2d8ff1fff0f9685b7ae8ff57bf2d8a9ceace87a62ed361e9e0f492d633b106af9c48c2fea2de906ef9befe12fa4fbfa08183654a2d557bf8746838b43ffe6e3f0519834cc1b4a1fa505328399412ca66ed2c1e92abcc87a51bf064b825dc3dee09f70bfb8303c1c1e27bf3556546fe3ffe693f2f5f9f3b42efd5ebfad9f902fce756743d2d8a98bb489da4bab21769e0f482f20d5f136c91d0456626aaf073585acc9a6a54490400982fc161a34a52d9c830c42d7a0e59151b8d4dac17f543d069f502fe3ffe1eff04ff828dc1c6e0def0bcf87e7c3f7e087f33b656cfe3ffe17f53a9f87bfc13fe0a37071b837bc2f3e1f9f043f9c4faea7f73ab2d8a913b497566c3d06af904fad27f1fff239a87dfae27f1fff209f87efcced9413fad8a8b7a4dfbe0ddeb71fc24243fc61fff326f82e24148a0e4504a2835142f4e08670fcb8315c3f6e0c770bd787ebc3ede0cef0577827bc17de17ef0f849537c2ec61f693bef85fd4181a096f05379bf7e3d4a0c7939e75df7e3d4a0d8533d59122c18f255df0fd6825bccd1617850fc2822bc1b9e1fc30bd89062c8cca31f6aaefc32746c6e0a2b0715824ac1a561eb90b59826cc17661fb305a782acc1596172b07398372c13e61f733a6f9f3cc153a169d17a397f44a12a3e3706e78a5c4976a49b519045d37e5e8e6430aa6fc7da4c87964df848487f8c3ffe705f0456832b4155a16ad0b738279c3dae0dd7057b87bdc11de089f054f826fc1b7e1fbf063f829fcb2be695f0f5287da42e3a0e2b0495826cc17660dcb06359257c3f0a0a2eacafdb97c94bd695f8fb498bb292bf0a9d054287f0c15c60b8d0f7187b74f36d6e5f85d087da4c5da17633d2f82164cfe57a5f8f5285fd4d0be37b4a52fc7da4c5da17633a2f85fd41c1a17df3f61932ac3ebd745fac2f9517e2fbe7ec30faf8ded49955585f8f529a17e18f24ca70faf5c17e3ffe69ef0f828219418ca7f1f0f7f827fc182e0a17051b838dc101e0c0f06f785e7c3f3e087f0bbf87dfca43e0a3f261e837fc3ffe08850642826bc1a5e649f2e4f8d3643d4a6de93f4f87f9480f17e9f86009d6d4ccea08db0b6d833ac1bd608eb054385e1c138e1ec71aa789cc4146a7fb905ca8b402b93f1fff0bfa905e42dbe2f473b8a5927e174234d9344f9dc54dbd1689f8fff85b7c74621eeb04f582f1ca75d7f1f8b4e9dc7c11ba0d85359a5dc7e3d4a08132c8f8364c3dce0de704eb82f5c13ee169f05df85efc1cfe44ed290f85d8c130a1fdf063c91b4c2fea60e6ac8fda07cb03e511f06c282bfaa23f521f3f0f87cdcc43d7e1f8f529887c12620d27042b8255c3fae0937046b953bc18f217f5265385d5aa43f17353f615887ef83e0d85361e5f07e1b0a66ed255785bfc1abe08b707429aabc2fea4caeac0fc3614161d681f860087a942d3a17630659960f4955e5b150bf487fa410320c97053b825dc2fee1ff7070782ddc14fa43ef05869f7ba87df48bd0fbb5f7be3d4a55ef060687ddc18f276aeaaf7d05e44f7e753d17a39b4243eed69ef8fb4820043ffe44ef0f808220412620d27064b8215c12ae09d70beb87f5c146e0937069b9d0f42ec64cef0bfa9b9943d4a0c7939e785d5a99df644b0b9a953be3d4a0c793845513be3d4a0a9d0ff187ffcb56e596f04ae835741a860b43070b8345c166e0e0f0ff78297c1cfe0cff0f7f90bb45e5a1fab0b5982accbade0c793ee5575be2fea1ea5063c8bd1ca3e20c0d071f9329c3dbd596f8f5287ffca4de16e9059387c9c152e0877073b85bdc17ee080f2b37d60f42ec60859063c9844c2fea0c0d27b385ddaa4df1fff3f1799bb4955e61af071b8303c1bde179f0fcf821fc2efe1f7f06ff9bebc2fea417917a387ffc726a633936f45bebe3d4a71af23d787f94f6da7594a3d7c7ffc2dbe1ea51a6c83114c75e53af9aa7901e2c75f09c705e3833ac13d60d5b046d825ec3dd609871d189e8c4972a683b1398828d2e35f1fff3016828fac35f56af053b825dc13ee17f7235799cbaed5f49090fac55abed87a44ed3d5751abe1c1a72aebd57d34d4121a72aeb557ccec48da54aaf8b93994d2e55f472f3c5791cd4ca6a5b1525d58357c995f1ea5063c9f72c5bd24ca7269a5e2be18021ea50b4e85fa43fd2172704bb85fdc3fee0b0f3397831e41cfa5c0b0fac59cbec05a1f76a397c7a941bca0be50bf285d9415ca432f062282c3a865f4735329a96c5497560d5f32978b7a4fb95652fbc979c9e49a69792f8f528c854b81630b71c7f87e149a6a41033fc15f8be3d4a0a9d0ff187ffc2ec6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1ea50ff187ffcd1fe0d330f5caff042f0a09af061283594ae6a16c50fb887e446cc9bfc18fffb5604de699fc1eac0a2b05ab02bcc10fffb56041a5a2cb1197f825ec1af61f7b067585bac2fd60a8704e38309c3db651470697948e45a9a0c4f0f5287f8c10261fff347f834cdab02aac125ca87b3c2fca0ae50bc287ae4135e23df0b628344c3ea616a305c982b8c3ffa0b6d1d20667063fc61fff347f85d8c1a66d58104068d6dc822a448b17a399d44f9d64fc90b5e83274113a6a3106f685acc1a260a730b798b2c412da097b0fbd9c92c19d617eb0697823ac150e1edb28a36ab07ab0282c14560ce8c411d60beb067585fac12f60b872bf496e530583d5816e60af306895657e8ee60da2ac3d4a169d0fff9a3fc1a66d581047582a1c2f0e5b950fbd85fac3db62a0128a385e141a5e09af16a68e53c836e5826f860c34243d4a68ff0bb1834cdab0249ff063cb3d043e9208172a7f93acc181a08e6e7a0d5efdab02e741052b87bbd0a02176ef3a0fed05ba020adf782082d7bf683097d6e8085a74102657bf49a0823f415fa0c37045fafe04109d9341eac0953fd3081a3418fff829dc13eeeb8106076f5062d3a08130fff95efc11ba1f4304618330c15860c93054982c5c2e6e09ff0b5f8cec4d1fe0d336ac0b7404127e09df06ca82c34922e097d072783005ab0217fd49209b39d2c82e6411ab08236c3db60ceb0bf5823ac3ef6304107206590616f22f2af320c3005ab029a410720823ac19d6097b165866906180209a1051a835ec2dd60a9b0703834b451f19241860087a95ab0217e511b68291c1c8e0947067585bac13d608eb0ff587bec1c0e0b7b24b2828d416aa626507208393411220919041066106af7ed58105af8335dfd020bdef820d5efcd1fe17630699b5604fc3654ff0bfa87d5ca845bf818600b5604187e0b0d06ca88634148e0e4704a3833ac2dd609eb047587bec16f63a31063a828d4112230aaf5c0c30043d4a169d2bdf9a3fc2fd21fe90ffb8243c19ee092d16df87a956b020b770586825f41b2a5c0b0fac85f948c71b581b2ff87ddbab03169d0fff8285419ba0e6704ab839dc3f5e0a9f06cf82e7c3f3e0a5f072f87da43d4a5e15347f85d8c1a66092d6e8099adbfd0309090ff1bd2041c8a09450bd387e5c3f6e17af067782fbd4d021f69634069a061b0a68fee340da7fc3d4a68ff0699b320418f2097d5940825bd25020c0d20356ca06af7e4103343564a063d4a57bf347f85d8c1a6665d904b785f945c020c0d22459e22b990368ff069999eabe9031ea5054ea12041cba0be70beb8b1dd0a0184818f52b22042dce1ed7057bb780410f20b8ee440c7a94153aa08106ae8385c126e29f76f00682061002fb014f80a1c0411021769758067c0610021ea5347f85d8c2e022d950bb4831e412fac701058693efb8e0365ff0fb361c066762de00fd80c2c9c112e17692b3787a93d60309090fff95efc12620c8906938325c10ae095704eb87f5c146e0d374e8082b5bba03) (ReplayFast.packedGroup 3 0x917067382d9dbe43d5817a4067c877a82a3410fffadc842dbe08597e906dc86102649ff7d908264c102e33b1042cb9d03f6430859068487a95ab020c79699087d242ece54ff6e808239ba64357bf6ac0b9d0414ae176f7200839bbfa431ea50fff95efde1820a17071b837bc10fe1f7f065fb7404147e0d95231882835ab0299c14fe082e845e8e0ab30f59836cc10e616b304d982ecc18e60a4b0fd58342c109609ab0fb5825ac1156bcc10f5282a743fc61fff347f85d8c1a66d581069682554f15632ff04bd87dec19d617eb048382a1c2f0e08c70f6d9451c1a5ed8210f679b104836e178505ae826bc2fba09a31ca782b8c8a2a0a3d06e18344c3ea60e2504e982d8c140a16ed05b887f33b043))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17ef05b7b5605fd020a6ed350c7ffdb5421eff0fdf85dfd7141daa1abdf927fd45420b7d0ff3820dc2fee16ef047f87cfdbe420cded150d5efd19420943068b82cdc1c1e1fef067f82afdbe421edec650d5efd714209e706eb87bdc11de0dbf053f82cfdbe421f5edc50da3fc2ed20d850fff95efdd6029f2105708249c2e4e1fa70f7385f9c182e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x80f0507823ddbe420d76dcd0c7ffcaf7e81a104b38355c12ee17af04378327c133e179f062f85c7dbe420e1ec0d0c7ffcaf7ea6a105228219c18ae0c770fb782bbc13de) (ReplayFast.packedGroup 0 0x68ff049687ffcaf7eb9a10b7487c9c152e1fb7043b85bdc17ee))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| neg 84 ||| neg 103 ||| neg 107 ||| pos 114 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| neg 84 ||| neg 103 ||| neg 107 ||| pos 114) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| neg 84 ||| neg 103 ||| neg 107 ||| pos 114)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b76 : f 76 = false) (b84 : f 84 = true) (b103 : f 103 = true) (b107 : f 107 = true) (b114 : f 114 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 44, 65, 72, 97, 152, 169, 207, 215, 228] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| neg 84 ||| neg 103 ||| neg 107 ||| pos 114).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 97 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 207 ||| 2 ^ 215 ||| 2 ^ 228).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h228 : (2 ^ 228 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h44, h65, h72, h97, h152, h169, h207, h215, h228]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 228/2=114 by decide, show 228%2=0 by decide] at ek; simp [b114] at ek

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
theorem Packed32Bank.L0Proof : Packed32Bank.R0.H1 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b114 : CertH5.Sinz.extAssign p w 114 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, false, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b32 b36 b48 b76 b84 b103 b107 b114


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xacc02cd0e66833301334319b0466006687d341e980e9b86d302d34069a1d4c0d4d02a6c3298129a014d0f260726f03260d26829340498389a0c4d811302134009a1f8c0f8dc0f18371a0b8d01c60ec6c1b180b1a198d04c600c6f87a303a340d1a1a8c0a8d0146c3918191a048d0c460446e008c1f0d078681c306c34161b01860e86834340a18321bc1218021a1e0d07060306868360a0c020d0e068303010370406000687fd41fe80feb0dfa05fa80fd43be81bebf02fa0cfa827d403e83dea0ef581bd06bd415ea02f41cf5c19e83ffa18f507fe047a803d607fc1f750dfe83dd01dd786dd02dd406ea1d740bfd06bac0ae832ea097500ba0f3ae03fc0e75033a869d077f60dfc0a75013a871d031d7c0bf800ea19fd0fda07da86ed60bb403b50eda836d016d70cda04da806d43d681d6a06b586ad02ad4056a09fc1cb5e01fc1efd077e81bf06bf415fb017e0e7e833f409f831fb823f003f43efa0f7c077d86df02df406fa0cb404b5fc3168116a00b50ebe0f9a83cd607341b35059a80cd074d7069a029a864d41268026a1e35838d018d4346a0a340235e1c340c35021a820d000d41fab0dea01ea877541af80afb83750175433aa09d401d587b503b540daa1ad40ad5f016a0e6a8335409a831aa08d5803507d541eaa07541b55c16a806aa1d5506aa02aa86556095401550f2a8395065f78195025f414aa017c1e7d073ec04a838aa0c55022a042ae00541f9507ca81e506e560b9403950eca836501657e1994099500ca87a503a540d2b0d4a054a80a543928192b812506254112a00941f15078ac0e28362a03150e8a028af0c8a048a819f434f8022a1e15838501854342a0a140a7dc04f8042a1c150e3e063ec1828082a0815000a0ff2f83f901f9437ca0be403e50ef2c0bc833ca09e500f20f72e0ee406e50d7282b9011f602e4087d0e7283390139786390239401ca1f640f6503b2c36c816ca03650eb2003ee1fbc0d6502b2865903ef6096407bd00b2879903997f81990699414ca02641c650632c377808ca00650fd207d2e07a41ba505d280e9076941b4b02d20cd2826941778077bc03481d4a06a50ede0d5282a9602a40dbd0e52816f032970cde0c52822940148137b0f92079281c943648164be03241d250f12806f01894344b05120e128309408483d7b8209000943f8a0fc40ebd03e2c0d78178a03c50ee206e2f0d5e055e817143388057a01c587b101b14397a1ac40ac5c1978398a0cc50262025ec3188118a00c50fa207a2fc0e88317a1b4505a2045e80d1600bc1d4506a287cf015170ca2079e8251402883c8a0e45819101cf4348a1b3c0245e0b3c1c45022280cf02114008b0e9e0fc283e140f08370b82e100e141a7a1d840d85814f064f40b0a093c0985f00c20f4283a140d08350a013d82a100a143c7a1c840c85c1c78110a00850f82031ec1e08347a0705051e011ef0d820582870f406083a0a0c3d834101414320a043c0105c10783c0a003d07020d02c3fb81fba07dd01020deefe1c040c050402800107fe41ff303fc0dfc82fe407f03bf382f7037e40bf219f809f901eec03f03df20ef9037c0d7cf0eee057c80be439f019f204f9863e023e401f21f780f79c1bb80ef21b7905bc01bcc3af01af205790cbc04bcf805e079e41cf2067805dd0d3cc14f033ba09dd00ee013ce1c780c79023c821e001e43f7307dc0ddc80ee43b703dbbc1db81b7206dd0d6e056e80b7605b819b904dc806e07ae7075c035c8737439700973066e0c5c822e401703e73f026e0c6e823741e700e721b3982ce00ce401ba1f5c1d39c1a701eba075d0dae05ae814e619380939009c838e018e780d707574147202381c39061cc0870107200390fec07ece0d5c055d0cae81f606f660bd803d90eec837601767c33b03db20ed9036c0d6c82b6602d8095d00ae879707367066c026c8636411b001b30fac07ac81d6436b016b3c1cb806b21d5906ac02ac86566095801590f2c839601967032e0d2e8297404b814b30e2c0e2e8317418b008b3fe085800590fcc83e601e64373305cc022e80e643b3010bb8017036643f3a0598199904ccc03301f3a1e99074c03cef034c0d4c82a64053039321b9d832601264173a1f18039dc163006321d190ece068cc0a30323209190f0c070cf81860686414320d9c021902cec3830333a099d060c040ce00181fe900ce87a703fa41d3b034e03f486fa417d007d3c35383bd20de902f40cf482a7609e8029d00f4872707ba70774037486ba4193805d30e740674813a431d011d3f00740fb483da40ed036d20b6980da075a4093a189c089dc1ad0013a05690cb404b4805a61e680e690334869a029a7809a071a43e3a0c6804690434c00d03f520fa903d40dd4e0ba803a90ed4836a016a619a809a900d487aa03aa7c0d50155202a90e540654812a618a808a9005487ca03c770794039486ca4165006521d2981c7034a4363a05280b1de192809290094878a018a4345305140114870a41850085380c707474105200281fc983f201f24179203c81dc9fc1b90339209c900e40f6483b2606c81ac9056480b207327066402648632401903e920f49834706d241692051c191de091c05490ca48252005243c9307240d248092438901893811202124023a00481f898787038740c3a0f880789f0dc40d0e82e240710143a1d89836201624043a1c1c0c1dc13100312041d040e0f4483a2606880a89000e80a2072278322012243112088800890f84c1e100e120b0901840e84e0d081fed028483fb06426090801090f04838201827e1a080a09010481fb07024181302040404800243fe01fe381fc06fc417e203f01df106f8c0be033e209f100f80f78f0778037886bc415e039e218f1823c003c43ee20f700771c36e016e203710eb806b8c0ae037da197104b800b8f879c02fb41ce206701a7101f6c14e004e21c7106380238e0870007107d881ec077b61bb00bb101d8876c037b7816c017b403621eb00eb10358c156033da02b10e580658e04b009ed0c58822c002c601ec1eed077687cc03cc7f81bb01cc436621aec0aed0176c39d819da04ed0c760198e08ec1d310698814c064c4126300760098878c41c600c63c3ed81eda076d0db605b680db61a300a310118870c030c70eb60418835b43fa00fa30de805e8815b407a03ba3e0dd005d10ce8865b025b43da30768036886b4415a002db80b40734419a204d018d10f36c11a001a21f510ca804a8f073603368054434d814da026d871b031b40ca2046c086dc00d83f5a0fad03d60dd6c17583f2203ad0ed603c8fc1b580b5a19ad04d60ec8836460590199104c883a401a470d48054880a44392019220491862402244035a00901f11e07100b1101888744034440a230c880488804443c201c23818406844142202101c11810407ab41d5a00101fe1f07f003f086f8417c00d5a03e187780378433c209e001e1c3dc01dc206e10d700570c05c039c20ce102700c70f0470007087d841ec00ec21aad82ab00ab416c21cac1d61c1ac00ac2196104b000b0c3cc01cc20cad0d300530fe04ac02610e3083180118410c300300fd083e840f4017438768036840b4219a018ad04d0c03403d420ea103500d50f05500150872841940094208ad802b06284114200a01f21c1e403e5a0f2d03960390c3640164203210e900690f824806cb43c420e2006210d10c1440165a1c2101960610e1d2c04210410834b000843f8307e003e086f0417800783c3b801b8205c102960c968670609c0092d00e0804b07b0707600f1681b043580158301600e608330409803183f04600716803043e801e82062d868b028b4045a1c2c0c2dc0a803282094100a00f208390606401a4105208090071078310010b40882082c08410020c3f001f02002d03c00dc0e0b800d8102c0866007f3609801e81074081a006a07c150005020fcd03e60de6872060bcc03cd0640812007c07078003808773436001603018006e6874040b981a03c0a00320219cd04800080878060e0006010d0082800080704e60600807343d981d9b0200036686b3410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179d0f5185e542a99312984fa87752425309f51f14cc0a42fd92e298efa8d3c26c531d730ed9832aa74530801047582bac196609b30f3987acc2c6209310b288d722605338f10eea480a6180225e104fa8c8244f931f7b057d8206c1a3617c705e38ca825b9309611ae4c2d842b0125c9855187f4a73930c010670823843e8121c986a5821927d9328c9064787c542d9a2ef11f048cb262b2a16d49164c79cc2ae60cb304d9857cc2de63a909464c5a943c5a0a8f0b66856546de20c010bf68d0242daa0c210fa085e742d4215fd0f4182dd4629338890ba3485262e1209e30496834b450920c491e44857cc3aa60cb30679855ac16120a0d0b314a1262e1209e30454829b41a1237898b0989e265b420cf29dc4c20042e12172b0455832ac196609b30ed9822cc2be616f30eb983424161208a90624821c4139222709944c2c543c1922898bae85e727913170918848278a69130a1b0b1d492262aea3889840d8201a511309f51a04882262b2a1dd49f84c5e542f392f098b2e829f26e130b11049849c263b4609fd0fe94ac26158a17929984c200417da17e50ffa4b4262d9a0bd5060085b3444112909844a87d026213092d0696893827c131f7b067d8206c3c3617c7046389bc264130bd51104ced8478130c950fa04b02619660cf29a04c33ec3c3608c711204a0267fe23bf10647480262be215809ff8c78b4151e15950b668775277e30c010aca827543e2a0895054787d041a5a17210ec28cc043ce20b089f78c786c19f52ef18b528dbc62e720a0e9378c260c5c821e829578c565413a932f18b5282da43d2208b09678c5b3469e31f1505ea493c62fda38f18eca85e7251e309e30619828cc2c253f718f39875cc19661db30475832ac59221dec91b8c7c242d4a15e305b683514168a1e4905a485da43dc93e718400824c43c620cc10f908560254e31e7306798a44244e315810f90828c258e3080105f6826143c7220b11458832cc116631b10b7987bcc13661db30ab987c2c3c620931042c8316411420ac117184c6c61002170905f682c241a1223910454855cc189209b3043885c2c10b20ce906508560251631e73067988e424163080105f6857cc17e60cb304d9879cc19e60d0b0f59878c412620b0906848216418b20aa10ee08b8c619d215809b18c200417da0c9d0eb38555c14be0b5f068087c04143a09691f888df4260630c0115408338411c228009be8c97442bda172b0455832ac196609b30ed9857cc5f2125d19228857cc3be60cb30b59821cc3ce60cf305058342c3c96172b0b39823cc1a561ded0b8785c24130a1e390584834243c6209310ee4822a47aa2086d117087c427aa30b5112a88ab843e21255184f1859b417e21f530f0c8219417320bb90ff4499466b221ded0455832ac13661db30b79875cc4721245196c8877b411560cab04d9876cc5f2316f30eb988e442e1d3b918f0482c24150a0bf091c8c26143c72291096c8c5c3c6b2309850f1c8ea447bc23191955085bca43230c010fa087fac10362691864d82b82752317090584834243b923c918454831225923170904f1831b410da0c490f968584a412315f511204fc4613c60c33051982e942f4a16131988c23ac2dd60cb30bd9879cc19e617f31488c2c2454220d089088c7fac1636081b0b8d85d1c188e22409508c5c243c6209310b9482724189134118b9e85e72482335a10b064e04610da22e09408c27d4448130118fa98219240230cb304d9857cc6fc3157304558ef863bda2be19ef0857b267c30b1b1a80897827bc317090f188bb84126125e18ff58586c10361e1b04e38209c65412ee1855482f24189126e1840d8271c2dc52ae18fd685eb445c3170904f185cb4165a24e186248584c2fe617b30b7548386112216c89fb0c2cb42c252f6184fa85a7a6ec31e9313b0c754c2c253b618bf68775410aa179c91b0c32cc10553d618eea87a0c6ac317dd0bce49586103617469cb0c75b43fa529618ba38231c10361e1b05c38771c538126618ff582c6c1036171b04e38311c7d412c618696824b448c30c4905368584a50c317090b34879a418913fa184f187b2c11d608751dd0c21b42c252ba18f16877b4126a31410f954b686196608ea9ad0c7f2c2d661f2a9cd0c5acc3f9529a184d9822aa6343081b0be34868613861e529f50c9c842fd92ea18b9c8793a6d4338a11d908ca82754309311550c26cc2ae532a18bf68578c3dc616e304e18928655820c929c50c5fb42f8e0827040d8786c138e1f871390c97042dc53b218af182e1c103609c717104f4864a4215e29690c21946a4316250624494862e8e08c7040d8786c2f8e1dc71710c7b8c2dc609c316e04e8862bc60b870fc38206c3c36174704e38209c19061ee30b718270c73813fc184e387b8a5f8315e30ba38231c10361e1b05c385f1c3b8e3ec096e0c2a8c192535c18f51828f24b831ea30bce4e7063da60c9294e0c5fb4638316e310e0c2f742f393ec18f7189b046d830c53064949b062fda16e31560c328c2f3932c18ead88b063c361f871e204b3062f5a16129a60c7c242d4a15e305fe87ff419261e7d04c185d1c198e081b068d8256c14f61d7b0b6482a942f8a1ee49ca0c25b418d1294184968584a628316b30b654850619661e729f20c57f42f392e418bf68578c3cfa38809d20c2ea42d912a418f96877b2648317510b64489063d063c418afe8b1062f3a17ec9a20c2ff41925244185fe8e1063cfa0c929420c300453021e1b0b0d87e1c6b020ac70b8d8216c3e6208b10fa8832443e8135818bf6896063d0639818efe85e7253031f090bcd8756c3e6208b1066885a442d913a81851c8c202550317ed0f9e85e72450317ed0af18260c3d06097d1c40c5e7413fa0c929840c20943c320cd89f80c20042e121fff048f8557c14fe25009980c20042e12170f0b47894026a03171b0623494062b020c490f598c40613660bf29080c5a942bc6093305998324a4c031f090b528578c3b8a0bc5063285b2419260cd10bfe820e250031f41062385c6c1635) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f15864985e7470b208269d8ac5e742f2a16d4998ac9ee42b692315840d87faa7a2b1ffd1e824b456124e1d8d128ac786c3e0d39158b5285ff4114a0c830f728331c1a361d7a930ac7bd417693a158f3e8e0e2542b0aad06944c85610360b871f044f0562cb20bd8960ac7dec10360b870be3884047c11301590b487d1a402b0a1b0f134ff9612fa0c9297f2cfc242ba937e58528831224fcb16230b094ef963fd61f4095f2c206c148e0a3c91f2c206c16753de5869c85ce4109d35e5840d82eea4bcb17091012829441a160c491f72c32cc2be52ee58f39855cc196609b313e285c2c5c4922e58b84822cc3d660cb304d9879cc18961e4b0b9582fcc3c620c490554832a413da0865059685b127acb080105f6824c43ce609730ab9832cc2d6609b304598332c2d5616cb0b3585c2c16d61fd51f528be94153a1e3d042c87c642b021de913d24be9617da1e5d1e6c49e9610020bed04f185fa42b820a9d0f1e821643dba0a630f6185a4c165a1f349f52c2fb4424a36a597628d8924d4b3b5914124ea96180216a50fff82e5c3f4e084f05a78333c159e1ecf0fa78593c13ea15950ffe834e44bf22a8105c38311c75f2081b0b8d827443ef60b1b1e0487b52424b09311eac831625c4b093d062c4d896127a0a9c9312c2b34101d3a25856682dfa544b0acd066f4c896180209210690823e2584b15e30f7185b8c2b862dc09412cb724100130258b5c82de2404b080104b082e646f8b08a10f1849f161002170905f6822cc2be616ab0ac083124153a0961052887c6466b121c58be28794a7d8b17fd06494bb164d8a0bec9b62c3334197d26c5862c8337417312ac585758a3c2658b0c0104fa856544bf22f8504be8f91442021e030be387f1c104e0c27040d8286c3c360d1b0fbd8301c2c3615fb0b6a820d4528b0c210eba885162d421f409f22c5fb42bc63445064985f1c104e081b0f0d85d1c3f0e31e89a22c2ff43d061747040d85bec100e083512824be16180217ed1d428260c2e8e08c7040d8786c3fd616fb040382e1c19f608350b6a830843e8216a11f20875d2750b17ed108085f1c104e081b0f0d85d1c3f0e3e4105414a2162bc6160304be8941419252f05840085c2412621e31068882c442aa225009e82c30042d4209a1041c494163cda09749c82c30042d4a15e30ffe82ff43cb20c93065682f14673231690eac85f0414312c058f5085532680b3ba91202c7c54659138058b5285ccc42023ba90be387c5410361f7b19644efe6197a2a811dd48c7e4170d3df98fbd856543da935f997dc87d024bf327a91b7c8eae253f3081b05c34c7e63e2a1595040d87dec3da936f98fbd89be6634221009d7cc5e1c3f0e0a1b0f0d8301c13f634f9841a875d249f309e30ef6857b45922377905368fd8442f137798b848278c18921f2d0be482f242c2616310ba987d4c16a20ad90ecc8b76242f31709044482aa43e221630933cc2e94662228f0953cc20042e12172b0655832cc3b6608b30af9875cc2b020c490488824c25f730b910ada4dee6176a27b984c18eee617f60a1b0fa34cee63f2a16d491dcca2a411553db9864982ff42d0535b98400822cc11d615811478834443bda362904984dae6634209c6935cc2c443f913ab9944489ea4170e081b0fbd4f2e612621e3106888826249730cb304758a3c2517308b30ac04c2e63ffa2fe8905cc75cc45921db30655857b24e73097d0f294ece63d5209250b094cce63c720a0e919cc7c242d4a09a90bd487b924a731ded1c9cca6842e15293990a082a2a627317ed0af18270c71012e398f8485a94145209290f724a8e62bc61ee30b718a70413861ed30fc38e0e6192628398f0d8209a60730cab0ef6480e62e1209e30f59826cc17e60aeb06248584c118a0a2516ecc22cc3d660cb304d98792c15d63c5890ecc55f43ab13ed98f4d8276c14760851172c4eb667de208c6956cc30043fb20ba105ec4f3663aba0b34966cc2c64173134d98b108756249b3174704638206c3c360b871facc771c7d412f598b9c8333a6eb30cb30f2549d662b023b598659822ca56b317390fd34cd663c620b991eacc55cc1366170a9aacc794c1925255984758e8a419660d110f39882643c612e59850c855626cb30d0b0b85832cc136608eb06a58f16651e20864962cc7ffc3b1e0cbd04474e1663c361f86942cc568c2b6d30599c4c8771a40b3081b06434fe662d660af297ccc222c151627e893ccc20042ac217610ac04ce665b3216a491ccc7864104a0bf896ccc25f4178a175892ccc7d841a1231910f184c6662bda0c6d144c4fa662bc60b870fc38e88410361e1b04e38209c2dc61ee305518db024933093d14b44e2663c3608c6944cc77b4702215ec904cc20042e1209510b288560411661eb30659826cc3ce60bf3100c824c24a33080105f6879cc12e61573065985acc136608b3066585aac2d96170b0ac087f54153a0d110bf482cd43f3a0c58900cc2c4418913fe98bc5830125fd309f50f414dfa612a60c9293f4c296419b13be9865187f4a57d3174704638206c3c3617c70ee38ca824bd3095b040d8271c7d4131e99f2087a0a43d31f090af1820b4185a1e4c9374c5a942e720ae50fb287e9c76d23d689674c30043e2a2e29047d8286c13360bfb0b83826d43d1a0a210fc84eda613ea0acd0bbf8f6a47c513d698b278e5a25ad30d1b05e34d5a62b8e2569850d826ea72d33f291fd44a5a63c7a0a9c98b4c2f0c3ca52169850d8f9a63c4e1e529734c20042e560cab0659876cc11661d730b18878c41a2209610ac04e1a62e1209e305228591410c93fa992d48eea47b5227a984fa8822277530acd066682efa675317ed1f84877527b530afb068d82f1c7d4125a990148baa2735317c705938231c6d5121a985668faa615ea08be9754c2b34139d36a98bf68aaa47c8208829554c5fb42bc61e7d0bce8324c3cda27089254c31b4189138a98b568794a515309b30b794c2a62bd20b989054c586417313f29860087c242fda1db10bd882b343e6e3ea104e38206c190e) (ReplayFast.packedGroup 6 0x2bdd1b9e4bcf62da21e589b9ec5b7c3d3e16771a9e4acf6180217ed0ff2830542b692d3d944a879626a7b09ef041f85fb4507a081b0ba38577c420208270f0d87e1c547b223d0bce4c8f63b661f0a911ec7bd42bfa0a82961ec5e445429343d8bac88404707b31a1051d4a0f62f8e15df1080480f63ab21dd90f724bf76103617470f7a8260a77bb23dd0f184af762afa16de99eec20ec3cb123dd8f39875cc19661db30af9832ac7ee215ec98eec7d1c69121d589f6ec32b417862d1518b449b76583a17ec9d6ec32b462d12add8f2c8756265bb157d0efa8260a79bb15e30ba38231c198e081b0f0d8346c2f8e1dc70f6d875ec2dc6237116e04ad763bea335d8f8a855f46f713d5d85f68278c2f061ff492aec7b347d31395d84888312252bb080105848b97419820a30972ec5c2416120d09043885ca41891325d8b84827243e213c5d8ab9822ac57c1345d9a4487d1a48bb08010b8482c241a123ead0f908b1525f3b1ded11ce857b24f3b0bed04f18760c1706166291cec34b4125a34cc96cec77243ae1359d9f728a8424b3b08b30f59832cc13660bf315384fa763e1216a50af1831943e4a08a50b648324c155a21a0964eca2742f39349d840c87d62493b09d1054c820e2513b0b870fc38206c3c3617470413884042d053b1d8b52822ec17761f05044282e141571351d840c82e443eb1391d84e887d02523b0c010f8482e442f221f410b64827443b520b750630820e2443b17ed1e0ece6342e8d2c1d85c385e72683b08b30f598e076196609b305f98efb2403b2c7111c888ee42bd937ed84c8855f43eb13bed867985cac67db2c2d0ef648fb62cb22ad89ef6c5f6c167616590fec497b63e1216a50eb482da42d9121ed8f2c85d627ddb087106244bbb62d4a1d9b0fcd8206c1a3617c70ebd8f6b279db08650ae482c2269db08210aac493b62fda0abd0bce8a7e4128d20ed84388fdb613e2158097b6c32cc6edb0cf3058449db611760bbb055c8341266db0c010f8485a942f8216910b7085b2413421f25130087b927cdb0d0b0f85832cc3b6608b31536c57cc3de63eac9136c796416b13c6d8b52858641a3217190be7859bc2b460d2506824feb6118a172d0b8887f224f5b16c9064982a8c2ada1fd291d6cccb410013dad908087b925b5b156b0fb5832cc2f6608b30af9827cc7d5b0b09126a834226d5b0bf1068449ab62d4a15e30be382c9c42020c9305fe879b42e4a1fd29c56c5a94138a1771047c482b62bc621011edc4bcb610020cf305058342c1612332d8fcc87b043fd13d2d8400823ac15d616eb0659826cc2f660cf305058342c3d6617f30584834243f321ec1126a87fa2585b3a910af64d0b62ad63ecd05b54e0b63cc609631816c308c405b0d430b094ff364202224097e6c5fb42bc61dbd05de82a0a579b1feb0b0d82c6c10361e1b0b8d85d1c104e0c4711404c736165a3ba090e6c55cc12613ecd8659826cc11561ded0af68ab362e5a0b2d1a6648b3613c61fff0aa985bf2699b170904f1857cc11d624609866c5c2412621e31058882aa41891274d8459832cc2ad52b4d845987acc469b0cb304d9879cc2e560bf31df04e5361002170904408778417c21601064487c5c14621d8504b9855cc2d6609b30bb985bcc7329384d8af18314c2f85304d8b848278c2d5609ab0659826cc2e560bf3057588e363bda15ed0b9682cb448c1258d8566830fa731b29f90bce4a6363bd237c50ac0486363ffe0d0b05d582e6410b20be9069e4aa3618021fc1061087632791b2dc10fb14b2363cda1fd29a46c7f4c3c0a15989c46c786c2d0d288d857a858fa611b0af506474823647ca17469f86c58cc2f4a0c9f05ff85bfc4cf12b0d84008bad412620d110ac0822cc3d660cb304d982fcc5161210d8bf685f1c104e081b0f0d85d1c3f0e25809906c586c441b283910804f036134a15a50bd28903651e22dd9047585bac196617b306798dfd62fe629f493fac78b43bda2bf58b958f7d4115523f5866682a3a7beb0cb304d9822cc4beb15f30b798a7d61002170905848342414e21e71106a49bd62aa238949d7acadd418660a3304d285694174a28f1047585bac196617b30f39833cc2fe6093119ca82c4463a92b758ef685cac6cea2e690659829446b712575846187fa272eb0b870fc38206c3c3609c704138b0926ceb17090b95832ac15560cb30ed985ecc2be61d730ba5824c416220c4906878261470d12fb5840085c243bc21fe10ed382b9c126209730ab985acc13661f4b0b6585c2c166a3eb5961a82fb25d6b1d73105c876cc60713ab58b16834a2556b09f519644cad62d4a1785064c8b2d62dc635c1105a8271a716b0b190ac04a2d6130a1e850f07482d610360a469f9ac342c17562ec5069e83162766b0ca1042c4acd62ada17fd12e448cd6153a0d3d169ac5aac19660baa929ac231418e208650b0487ee42df20cb8971ac2bcc2d661d8a931ac31242c2616c5191ac249410c92235842e827e414f12c35912a85c52686b0c791aea8cf5415860b2d04f687ed412692fd5863889ae26fab0be919ea82e6415f20cb899eac2fb417d2087916eac217418b135d585f685c543aba095d043c4c7561002170904f18584c5bb208eb0b7585604196617b30f3985fcc6fca1e30926ac20042e1216710638883562b020af106244bd5617da36a5062c49d5610023b558ac0832847b293355852b823bc70d21e4b06a582d2c196609b30ed9822cc2de61d731b2ac2c247ce20d089d2ac2b34117d2a55856687c5a64ab16b90ebc489563aba0c5d062c4b156146209c90eb8491561a4a1f25102a4a156159a1f8e982ac2b343f5d20558b6485ae42ee20b789bcac79442b012795840082fb419d23c9499cac20043c0223909ecac2fb410b20b99052e87fa2732b1d7105844a6563f821f4098cac2e8c2f3921958af18594c18a6168c9b4ac2d0c198a17929d4ac78e42d1d2a958f1c822da652b1e310f288bc12792b080105f6823a4173208b69c4ac794454f128958ffe87bd4150520958b9d8286c3f8d))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3315137c877ea7dd70c01127587d6410321f410ff58586c10361e1b0ba3820ec741524eb860085fb42bc60a3b0b1d878ec10360a1b0f0d87fac2f8e1f470add87d0465ba1f71040c88404108608f898b5c30043c8231ab1bd58ea1465ba1f471a4485a942e8e081b04ad85f6c100e0b870be382c9c4202330b0f328de2a6f5716a506728299465ba2bcd0ba387d1c10360a1b0bed82e1c2c762a4a98d5c5a942fda15e304218590c56560ce505328cb742e8e1f4704638206c14361e1b0bed82cec2c760cfb1795c5d64172a1e591e8a827525657222b15158206c2fb6362b05bc8e82c2c760d3b050d85c6c11f61ffb17e54d8ae2b763a0b0f0d878ea54571ebb101582de244571f4704638286c3c3609bb05fd833ec5f960b789015c7dec3bf62fcb9b4583234176927cb860087c24172217910fa08c72c2d92095b040d87dec5d1529cb916582c22639716cd0fca85fc46d16154d102c87dea75971fb105844ab2e3d7635e50b8248b2e19e61ef30659876cc2d561f0b17aa4a32e2d4a3353154585b943cca32dd15e685d1c3e8e08c7040d8286c3c36095b0bed8201c170e17c70593858ec19f6304b05578c92c54972bb312b14c92e18021f0905c885e443e8216c91c25c56a43b523f8a9825c7c546316378a9fc5cf104172a0b749bc5c7c242fda15e30bac8ad743cb20cad05568324c2d921ffd1e6185e7263170c0105c887d045d1716cd1b45c30045c5215a10b6a4aa2e1802220b055787c546a1632dd15e685d1c118e081b0f0d85f1c19f6330b05c887d042d9a33b89985c578c56ba2d8306568324a6a1721010be38209c10361e1b0fbd85d1c3f0e0a830b668a82a74172d3d0bac4a82e2fda320b9ab085b52441733b310f987c54750a0c010af18cb74579a17470fa38231c10360a1b0f0d85f1c3c4e0cfb1d6e8b8a42daa0c930ad08b60c17221f4090f9c30042d4a3a85196e8af342e8e1f4704638331c10360a1b0f0d8346c12b617db045d8781c190e0b870be38296c3eb6163b04dd8561c3c4e0cfb0ebd820343dca36731d698bf4c112a1fc105ea4d9ce3e1222730b648d0cc16e224329139c30043e1216a50bf688ce410d21f250f2c85d641722179d0fa08215412993bb386598ffa257673db30bf64cece5ea63a851ad94f6ce2eb239810f2c4d6ce18021f090b5285fb465ba2bcd0ba387d1c118e0cc7040d8286c3c360d1b044d8256c117608070f038321c170e17c7052d87d6c2c7609bb05fd8561c3c4e0cfb0ebd820343dca27d30f2a87d54112a179d0fa08bf4c486634330b64821a446721fa905a6830f414c134338bc8834a2486715e3047885e443eb22d8304bc8d5625fa728d304788eb4a4fa72af10600855546ba628d31d698b74e3f8208f09ae9c30043e12261505c885e443e8216c91e2087b4410d20b749d69c7c242d4a15e305b68a34c2d9209ad05928294c604928d38af185e443d5a2d8306494bd4e3e1216a50af18ea146c8632dc99a9c7c242bc61fcd051682afc3e2a39538f5a877ec17f6081b050d82e1c3e8e3c4105414e94e10361e1b0be38231c78a72101196e4b14e4a2a17fa9a29c7c242bc617450ab38255c3f6e16ef0f0f8227c2fde1def0f8a877d47b2523939880826aa7b2717ed1f49828ec2c76081b050d82e1c3e8e2a3c9f49c30042eb20b91124982a0c2e8e08c7040d8786c3fd60cfb15894924e180217ed0afe85e74170e0c47040d85c6c3ef60b1b1589c7d04172a16cd0b6a4f44e2d4a2e6306428239419ca0a650ab28963457ba09ef19094d84e2fda15e305fe857f45e29321385f68339c2d3e1eef04738277c3eae1fdf053b8777c3d3e167705ef820fc2bbe1edf046b822bc2dbe088f0ab487d843c7222a318f1c30043e1215e30fba8260c579a17470fa38206c1436095b066d85f6c100e17c70b1d8789c75ba0c9305fe8958c172217910fa085b243ada1ed106348218416e92563860085d643eb220a30f2c8206472392e63905e827bc19ce32629d31c5d6468ba09829931c5a944e0616770f4f8235c2dbe157d103187b14115d20638b5282f7c61860a690f328963417da169f0f778239c13be1f570fef829dc3bbe088f041f8577c3dbe08af0ac2878e43ec236231151cbad46146093d0f1e82a742d56381d04d54c28e4162201c9051c30042fda0c830ba387d1c10360a1b0ff585f6c16760b870b1d85d643eb21e59040c820e42f3a0a990fa04d88e2fda15e30fba8260c579a17470fa38331c10360a1b068d85f6c1676080705c385f1c164e163b05fd8789c3db63add064982ff42f3a0c010f8482db4798617690514830a4176a17590fac834843cb2249d0fa04f30e3e1217ed0ad4876a416ea083d0fe94c30e159a1f090b528578c3dde08e704ef87d5c111e083f0aef87b7c115e15850f1c855a43ec237830fba8260c6c8717470fa38331c10360a1b068d8256c2f8e1e270ebd8eb743dca0c9306528b60c2f2216c89bc1cbad412621e1116c18578c6106318306494b60e722a2cbd050d87f6c2c7621ec98c1c5fb475ba16270f138349c10360a1b068d85f6c170e1f47049d85e74190617590efe8796261072fdd0be34820e2d921771161e4bc0e194a3add064949c0e180216a50bf68d80c68060ae90f74825dc136e157d04c882fd43d8a09831a2e855626c070c010bf687f94182a159f0abe8264417ea33149a01c5a945cfa0b6505ef8d7f42afa1f3f0f1f82b5c4bda095b0ead8206c3c3617470fc3882426bfb0c011bbe85e0414820ad704c882fd4130617470fa38231c158e081b050d8786c2e3617db0b1d85a6c10b617590b70879642da20b309bbec5b7c3e1215e304c882fd4130617470fa38206c1436095b05fd897b43f9a0a2d0eda4b9f618021f090b5285b7c2afa099105fa8260c2e8e1f47066382b1c10360a1b068d85c6c3fd6095b0bed858ec3af6085b045885cc42d423abd0f62877143f2e1eaf0ad785b243e820cd10410889b2757b16a505ef85d643dca15d90f2c4b2f62d4a15e304bd87d1c3dca0bd30641482f617be) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92b0695832cc2d660cf30559877cc53e9318f85f68f7dc196608b30af985aac53ea0a9d0f798c8f45d893c8f85fe8220a591f0c190ebc4d23e593a17ec9247c200417da08e90674876dc16ee0cf70efb8203c2aee1f99068585c2c3e160cb304d9876cc11561ef30bb582c2412c60a7106a182834699a1eec9507c56044e9a09629107cffdc2e113c0f853882c22581f17090af982a2c1892162504a887b62401f09f314fa4ffde2be635211bfbc278c11d61deb04698584a67ef0cf1068448fde2d66080a9efbc7ffc7e692df793ab87c226bef1ffd0bec497de11560cab04d9876cc2e161d7305cc8bb1418620951044c4abde11660bb3065985ecc1a1615ab11d3493de5d8a0a9c9c7bc22cc156630f7865985acc19e608f31b564ddde180217810fc08ea1413061f47050d82fec636e0c010b528578c750a09830ba387d1c118e0cc7040d8286c3c360d1b045d82e1c2f8e09bb0ac3833ec3af638d704ea85f043f8226150abc823e42d72378705298b8e46b6f17250649496de130a1d850fc74a6de4bda1f3098dbc30043e1216a5067282994170a1f8504c185d1c3e8e08c7040d8286c3c361feb0eed85f6c167608bb040382e1c148e15db04dd82fec2b0e1ec70b4d833ec2cb220370ad882ec42f020a410b2485654746d26379dd087bb2746f09d50b6a82b84506e0bb5069888f5c3d3238378ffe87f62506f3787060c87de2406f0c010b5c8a75c3f2a09d50b6a826842d4223d78bf685e742bfa0a3d062682dd273af0bfd196b4a75e18021f41116b89b5c3b2237871fab49b5e2bc62615052985f0a65af1e6d05ba48b5e180217ed1c6b87de43f8220d69c6bc30042fda0821106bcf1ec2f393f57860082ed42f822af093abc23c42c521e29130a4cd5e180216a50bf685ce43d8a3657057487ba411ee1ef70ffb8ae6c3ab136578f848578c550e2b87122b87f34145a0c5f0ebf8e54a48af0c010bf688d9c6d2e0815060a8237c10822deb04c885e446b2e081b0be3884046bf535978b5282db43bf609870ba387ad465ba0b3304d64da5e18021f091c0b856c417620b370bc085924682e20971b8d826442b2a3dfa904bc5a9416f23d17040d85d1c2d8e32dd0b9982ccc2f853d178bf682e1c2f8e179d10808cb747c121f4704638286c3c360bfb0ac385a6c6f0e0bb50eca8264443f534178f5d88e6c13753817860085a942fda15e310738cb742e660ce51dd48ea142b0608430b2182fdc2ebe0cff0bff8ef1c4dce1ebb12e38206c17223be49373c300449ce1d79040c87d0411e21feb040d8316a49cf17ed0af18210c2c860b789073c30042e8e1f47040d8286c3fd6163b1a8e87d0246cf0c010b52829043c821d811ed38239419ca0a65196e85d1c3e8e08c7040d8286c3c36095b066d85f6c1676163b067d8819c2f222f2a9033c7c242d920c0105ca827543d4216a11ca04ce9e552a279491d3c78e45ea93da78b528db1c65ba0a830b99825942dca0b331153884042f8e081b0fbd82e54676616d49153c5fb42bc6158304218590c17ee175f067f876fc2ffe08cd1de3855a45a4e17fb17e38786c2b760b789693c30043e120b6d101387aec137615bb040d8286c3c36095b066d823ec3b0e16c904d687ad4172a1ed10b3a827543d420c689013c5e3c2b0a2dc697e3c5fec3c36165b04784ef1e2f2225c70ec285e3c12d22dc78f1c87d84638d25c78f5d8d8ac103617da98e3c2de43af21fb10af48a72a6d8f1f090bf68578c2e8e1f4704638331c10360a1b0f0d8346c3fd6095b045d8201c170e17c7052d826ec17f61587067d875ec7c8e08430b2182de411e217910f1482ed27c8f0c010b5288404608e1e6505ca827542d423c478f848f10441460b750bc8876a42d9130478b5287b945fa60b951ae94de1e2bc60b6d0529826b2570f17ed0af182db42f7a1fbd0b898244c5f9a1f47050d858ec17f615870bac87ad42f2209ac9543c30043e1217ed0af1830345c0e1e9d05de85ef43f7a1713061b8bf342e8e1f47040d8286c3fd6095b0403858ec2eb20b910bc887d042d920b950f68875d25c0f0c010bf68f96c13220b910bc88c56c7df60815046f87904400e1f7b1d29833ea400f09d513488206c2f8e2101196e8231c3c36169b05704f7ee2d4a0ce51afdccb74118e1e1b0b4d833ec43f70ae104ea4fbee18021f090b5285fb42bc623bb04728339414ca32dd0ba387d1c118e081b050d8786c3fd6095b066d82e1c148e17c70f1385a6c19f63add1f3d8310c14860b370fa08c72c2d913e7b860085fb42bc60c930bce8b1ec14820ae11e3dc765413a92c7b860087c243e8216c906008578c13fa085504ea87a842d4209a106348274c147923bb8b5285fb42bc6303b0ac18210c18860a430b2182cdc17ee175f067f855a4567617330bff82b343b0a3b3b040d87aec16f21d790fd8857a42f1e1e390fb08a72a76771feb13e54acee180232dd0ba387d1c118e178f040d8286c3c361e3904c287d843fd609bb067d8771c3e820b790ebc8238c6d161fb10af485ffc2e9a29ca981dc30043e1215e31aad85d1c3e8e0cc7040d8286c1a361feb04ad8776c100e0b87052385f1c3c4e1edb0ebd8840475ba0c93166d87d042d92384b17a94b36e18021f090bf682db414820d490bce827f42ed216a50af187b94722a15d30b9287a643b2a0a3c9aadccb741506210111608209a62b70c5f0ebf8cd4a7cb71f090b528578c68b61fcd05eb8317c3afe335d06728a32a68b70c010f848b7ac703615b105d882cdc2f020a411b8d8966c57370a3b0b1d88e6e10360a1b0be387d1c78a5259b9b4d8206c3d76174705bc82a0c178636129b4dc5fb42fb60b870be38aecc2f3a210105418ad747c121f47050d87654137616d5044682de26e3716a50bf68239419ca32dd0ba387d1c118e0ac7040d8286c3c36171b0bed82e1c2c76169b067d8216c2eb21e590bce8765413aa0ae10b6885cc270370c010b528c5ac7dd60ce5196e85d1c3e8e081b050d87fac2c76349d0fa04b7ae180217ed060a8237c567a) (ReplayFast.packedGroup 6 0x16eb065985ecc19e617f3255087e147d5a1f96a550c578c16da47010f418260c547209c70ae38206c14360b870be385c1c2b0e26f1189c826342ca615aca850c2fb413c655c1044e8760c17061f83048b87c7c2afe0c1d048e82ffc2b9a4621067982bcc196616b30459857cc2f161d8b289091c043d062a3904e38206c170e17c7114085b3aa24316a50bc287e142ede0baf0ffc8935418f176218684831c42de20c48a310c2e3c10021709068482c249f8250210459832cc10e61e7305058f7dc3d827dc105d7831c4189217291538830c415ea325ca810c5a947d5a0baf0fc291c04bb821e82a7e0c20043ffe15f305f9832cc13660d0b05d58f7dc3d660d3d0f608ecd42b017dc18f5c87fa2bb8316a51f5682ebc3f0a4ac0aae0c7c2451e2365916ec823ac2dd60cb30bd9879cc16e60cf30bf99b3042bc20cc905648269c112e15cd396096b068e021e832560d0b04547172c18b5287e147d5a0a66a160c271c10360b8711205b306100217092fa08778417c20c30a260c5d1c10361feb1ce4923062e8e08c7040d8786c81830b87067d92602be8316a53a2091d042eee177f0fc29c2028e835541040796d06100217090b528fab41a120b090fd782e143ede09f10b788fbb42b0155418b5285e143f0a15cd13ca9fc0442225a4104008300484821f151f048da2c3e8208c10ac08fab41a1209f1049756906170e081b0ba387a0c130677012120cfab41a120b09065782bd4542174418b84952041112568123c082e1c1036174704e387a0c130677810ae68a8e43dc60bb720405de06153e6780abc0c7e543e816781bb809c6028f030c012f4082a7c101e61810b669e604118e1e1b067d9c6043e2a368b1f5682c243e8208c10eb85e606d3021e82acc0c7bc41a116981a8c09c6029303320906005c6067d523f0ca8c0cf824be0161818ff58206c2e8e2240af40c5734448208c70f0d8fd62ad0317770bbf8573449b21e8322408a704178e0d1b057d97c043c7e508106768c7545cba1e30aa40c5c24ae020c48a240c2e1c103609c70f718770ce1033ead0f57542063d1e0af51d7a502063b867f019f5682cbabe0317ed0f8a8c82a9e03097d1b095dc063cfa3612ab80c9e54d60167018f0c82b628e032fc115f48a58451396b01840085c241a120b090438827242b021f2106185b40613c6094b0eb59540662fe0864b280c20042e12156b0fb5832cc2f6608b30af9827cc18920b0906849b80610e22008a700c2fb413c60d0b0f85832cc3b6616ab047585dac2c2609630f318250c3c460a9cae00c33d477b96c0184f18584c11d60cb30535855ac3d860962ac00c5fb42bc62dff06498f4bc2ffa17870fc387a0c14361e1b0eee82f6c2e76083b11f6856625bff08270f0d87e1c5502210c94ffc5ff45a5e081b0ba387a0c550217870fc38286c3c36173b041d8596449fd34ff8b9087d0249ff17fd05ec4e3fe160e20590aa64c3fe2bfa0a3c907fc30042fda1feb0b7d8201c170e1f41041a85e7411a216550afe875d24aff0bed0b958fb3c1155317f85a98798a42ff1e7d0f294f9fe10020bed04f18b67c557e1f1d0ec185e0c122e1e37060e824744f3a252f0ab5875ac16d60c59042c832cc2d6609b30459857cc18e6160b0fe5855cc1a9608ab13b78fdbc1a5a1e2d0ac087c4411420c30955fc20042e120bed1c9f87a04156209b10f008c8fc3ad6176b0b59876cc2c161f4b0fe587c2c18b22a3f0686824343aba253f8f1682c52727f08010b848f0fc3bc20be10b008c8fc16d609b31f274a8fe2e862574991fc258c2e86281e9e1fc2fb4513e2fdf06598342c2ad608590f3187b7462dd2fdf84f1822cc2be615cb0b55823ac52be25df04b188e7c405925df840082fb43ad60b6b0bb585acc13661db3063987f2c2ae608ab0f8587bb418b2085915af856043e3208a11bd782a742e861d5d05868c97418612b5f84008278c3d8215c10f0682c343fea0d4316604a57e1002170905f68278c1a5a092d06248584c124a239f0eb582dac2ed616b304d9876cc14960d4b0f858219418b208590b6282fa43bd22dcf054e48e7e3cc60c2318b74b67e13c61df713ca8342c1616170b0f85832cc2d6609b30ed9823ac14960d4b045585dac3cc6096306a18230c69dd289f840085c2417da09e30af285f9416be0d01050e8a07c2ad61d6b05b585dac196616b304d9876cc2be608eb0b0587f2c1a961f0b062c87fa411860d0d0b06877241772092d1fd74a07e13c61e6304b18350c118621ef0ff4831641a160b0b0b85832cc2d6609b304758292c1a9608ab1a77487be13c60a0b0b058782c196616b304d9823ac12961f2b0b258d3be2c260b530ea9821943dda0d2d0b624fdbe10021ec10ae0834324edf08010b8487bb4121a160d04e087fa42ae20bb9062485aa410c9316f8b8482fb413c609631dd785d0c1a8608c3069682a742d5609ab0659826cc18961e4b05f982bac4c693faf86248c8d42c2537af8f168b33c775f0bed04f18798c12c6174306a182a742d5609ab0659826cc2e560aeb13b087bb26d5f09e3068587c2c19661db3047585dac2c260c230f31492be152217510fa04a2be17fa1fd29857c256c4ac21d5b05ad8786c2e361f8705138f4ba665f0a27137848cbe15ea1dec9e97caa044de12d2f8bed82cec7829252f85f68342c3e160cb30ed985aac2ed6279d054e498be10020bed06798342c5e5a20cf068482c2418b20a9d065087b042b5615810bd982eca6f9f0d0b0f85832cc3b6608b30af987bcc53e92dcf8f8c856026b9f0bed060f82c7c70d21e4b06a58fb3e196609b30b5585c2c16d60a9d1ba782162459f174304b18b33e2ad61f6b065985ecc116615f310074833e17da156b17968dd3e3dba1e6293a7c2fb4609e0cb30679855ac4f3a0a9d04d5856ac136617b312274c53e17da1fff119a4f93e2ae60c309727c5c2415661eb30b59826cc2d160bf30624825442c4a09d89227c2fcc176629f49427c8e4c1891304f85f6822cc2be616ab14fa82a7413e6279d0bd987daa471f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4b0659826cc2d56170b05b5992245ea96789868482c2419421ec10ac05ae262e9a6c890b5282b343e9a0ccd064f87bbc17de173332c4877d4e7c165898b5282fb42f0a1f850437834bc85c25a61068582c2c196616b30bc585aac3cd61d8b0b3594a243fda0be90b9187ee414121ff8a944c2fb4153a0ac30b8c9422418f16c898b52932262e720a4eba44dfc242bdd5489924c82fb2c9130bed1ae78557412c558898f668f4847d322090b844d6b8417d95089850482fe2c113639128288e722fe130af504c282e34b612174d0f7785a94149e7b098b9c8cb12b61316a505f687bbcdae24d7133f89a824c0e21e73065982a2c2f1616ab054e878f419ba1f5d046e8327c15b217f904e69d7842b9e086f069c8568c2dc6560984e38771c8c13081b0f0d82e1cf8a16a09840082fb4901215810688824c43ce615730659826cc3ee616ab0b7985c2c153a2ec50f608ee4290130bed055982ecc2d6617b30fc5856ac153a0cdd046e85fe471ed67f1840082fb414ba1f9d042e824f418ba0c9f04e69d784e6e276f10498834442b0208b30559856cc196616b30ed982dcc19e60d0b0ac585f2c11e60bcb19ea8cc24bd6176f18400830042d4a17ed0f39825cc2ae60cb30b59826cc11661f730b6585bcc2e161581052782e6411820d110b9c858643e6a1e2d05f78fa6467c20d090bce8fa843e820bf1042a87a8c138e1e19040d8573c148e1dfd051e5cdc6100260710ab9826cc2e16687105cc5b5c610663354a6b8d71c4ece209310688981c410020bed0ac0822cc17660cb30bd98342c2b560859054e85c6471ed767185f6879cc2ae60cb304d987dcc2d5616f30b8582a7410b217190f8c8dab2b8e3080123d89c1c42b0260710ab9826cc2e1608593438c228419422598b838c5fa41a222124b038c5a943c620a4f0628859442e7215cf0ffe827d4b56147b1840082fb411660ab30ad9832cc2d661db30f3982dcc19e60d0b0ac585f2c11e60bcb0498878c410b20c5919ea8cc241a2208a10aae87574bd634eb10f16858329d631d711dc85dac6b2a247010f4188a046d722a38ad58c5fb461721747040d85bec100e0b87041a8e3c43ae96cb198579e4c43b36085b040d85c6c170e17c7056389bc29163155106245c2c612321580a858c2734177e080f05ff89032be631709045987acc196609b3067982fccc6617b31840082c241a121e7110045ccc618026d310f8458cc616120d090f78829c418916d3192f6822c43e6208d10568883843e817931860087c244bda32f1045887cc4495e16c8a098c7fac2c36081b0f0d85d1c104e26f0ab18c5d1ce9a166318af48f7da8c6308010b8494d44f86250310558876242fae1e3734285f0c62e1216a50bc487f9c122e1ee70f8b8a3c43f0a08eb0633920c6196609711bb6540c62e1209e32be8879143b6e0c1f058f92f84193d57d1ae2885a9417da6dd1040e878742dfe16bf0bc287e143ade098f30e8826badba316a505f6943442f0a1f85322893b44183a091d0adf82e3c175e61d184b88f9b416126e611dac833ca9da32dd91478823ac2dd60cb30bd9833cc2fe64ae114fa82abaa5a317ed0af1879f42f3a1fc306498328c3ec574d18f419dc04130564d1860085fb42e8e08c7040d8786c3fd66750a868c2ffc5bb228f1047585bac196617b3067985fccb681675185c3833ec17aa1dd5044a85e7410aa1f40a9a8d1544177e0c9f0f8b85cdc101e0bff0b7f89032aaa31e8312208260a8aa36791292896546fb2215e2b4a8c260c2e8e08c714b08206c3c36289d0be38771cd5214e519cae85602eca316a5196e855f43d8a1f471a4485d62d4a31e2d057a8c3342dd952519f508771c3c367c5184638a042b8a30cf70efb8d9644f297451971a831e2a8a33e6d373059146125e176f04b7825c4d0a328f113c482c22e0a353910bf6541462fda1feb058d8206c2e36174704e38311c63821e82b3c8c31143cce165705db8587c3e3e240d0bf754e4643821e82b1c8c578ce3227d9185c387e1c10361e1b0ba38271c104e45918f418260c3dc616e306298e702e32317ed3b488771c178e1e1b068d8231c15f63d60bb48c5b8c53827a911d6c87a0af52317ed264887752d52317ed0af187b8ce92216e2b148c5fb43ef609c70eea85b8c9923083d0bce5d2462b8624a0aa48c5fb4c92309a30bce512462d4a1fff06069c44413fe1617051b827dc123e155f0fbf877fc51e22dd90ae6823ac2dd60cb30bd9833cc2fe677a13e8887e147d5a1daebe88c7ffc54e23ead057a876bc167e1dc30f8a87b8c178e0d1b057d8cb22e22370110eb38555c11de0aef0fcf8297c16be0cdf14788573411d616eb065985ecc19e617f30b8787d842e1216a5320885e143f0a0a6f2f3085cbac82347011b1887a0c13060af53b808267ae023170904f19fd84188a1e450b338295c3b6e1fef060f82c7c193e15cd20709cf8497c375e106875cf868e021e83151c8271c10360b870be388a04149d75e18b5282fb42f0a1f850437834bc85c24ae1067982bcc3de60cb30b59876cc2f1616ab0ec587c2c67aa5a61054e96b8611ba0cdd0bfc52b8610020b090684859c47ed942e185f6822cc15660bb3065985acc2f660d0b0ac587e2c2b5633d5054e85c6410b208dd0bfc503863ec20d0ebfb0c2fb498c2171d0ff38305c2fae08370b0f821fc103a1e1d0b7f85734fac247a12e308233afac317090b5285984131e5ac10bc287e143ade09af1f369b98411661eb30659826cc19e60bf32f30dd88416116e618fff969841a7a0bab0bd5832cc3b662a6cad30c200410b20c59058c949863bd21580b130c5fb4627221c10fb1571863d064f0104c15318610021709283082ac42d621e371478823ac19660cf3048454186db42166133d087c5c101e0bff16ec9de8610021e612ed059e862b9a3ab8a3d0c5d1c462a48c0add0c30043b361f7b0f9882f543baa0c950bd087d02bb431d610ac05b68618021f090b52942842b6217b10fa482324194e1697069b859243e6e28f116ec8573411d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x176510808e0f43ab160b9840082fb413c62abf249c895fcb3520c59042c8346412320a9d0b55856ac196617b30ff9829ac2ad60bb304b1856043bd21ec1056087b0c13261e930fe494ba292730801391c82fb2a27316a50ffe9a0e42d0617470fa38206c14360b3b0b1d82f6418ca1d58ad1cc200417da6c39391cdfea418b208590aae85fa412322a0eb61cc2fb44afe59a9042c83464153a16ab28b4900e2d07316a504b288404412a0bd8b01cc5aac80730cb313175ff663d266868afecc30041a0a0b050fd082662afb3096d0aba59f66195a0b9ea3ecc286c17f61eb4adecc5c24161229f527945cf662e1209e30b0987a4cbc321eecaeecc278c2ad60b6b26ac96564196609b30f1285894125608eb0455859b4eeb21612a0ecc2ff459197ed9aaa88578abdb3086516ec8792c1a9656d98659826cc2be616f31f5656b663af64969068d85cf4198e74d0b16cc2084183142d985f68278c3fda0c230b099b00411d60aeb0b75832cc136617b3067987acc6fe950d98f8485a9418ca0b252facc794c3d5a16c8a7acc2d0c86b177598f9687bb2aeb316a50f3e9e8628eb308253d2c5ed662d4a15c50ae182de296b31f6b31ac85ecc13e56359acc09940286b31f433eacc584c18460a9cb6acc5fc472814d5985b59656413661e6910e4515663ffa16d11ef6565662e12156b05b5832cc136615f306a58a1845a415e598b528b8e443894e598600876443d5a0d29049089852f4b3086516ec8352c51524ae0b92cc30043e121f8706238786c2e361d5b058d9c162e8b30c010f848209c144e1e1b0b8d8586c16b670598fa087b442d9160598b2682dd280b321013bcc97e66184e1e59068d830eaef3316a50bb28d0f2cf330c010f8485fb42bc615d104e885b243e8217910fac834842f3a15b52d14879d44e120c92b2ccc5b44706d4599860087c242d4a15e30ee282f142d920c932db4875b4e9d21fa11a4653a6613c60d0b0f85832cc3b6608eb0bb58258c3cc6162304918584c1286252ebe4cc5a94afd215e2b64cc7c242d4a15e30f92822942d92095b05ad8206c2e36174705138ff942d054099868c82a72fe331edd054e57c662d321f04b78cc7c242bc6095b0be39ec64a6d216c8bd8cc578c2f8e0b27064985a8c515d53199f7285caac63317093a8c8278afa3317090af98302c3d520c48ba8cc5eb43f5a24e0b28cc256ce4d2081b0b9e958c2d2331e4304b1524663e1216a50632827143fa61d6d0b64578661152166cb70cc200411660a8b0ac0824642db1461992bf966a2f43315c51d6e568661476163b040d8286c170e1f471620857f42d055c1985fe82dd2d833157d04c8856d43bf60bfb0ffd8206c1436171b04ad85f6c17360d3b12f692fa2ffd31d7d1d6e57fa619e60d0b27f4c2164c5520c58abf4c34cc3c660c92a3f4c5a943dca0b790b0285ae297d316a504c887b142eb22f3d0b985f7a62e121f29065485aa4e8d21eecaaf4c20042e1209e30f94831243b9208710f76856043ea615f10b365fba619e60d0b0ab591ba416120c590bdc8258a8dd30b7306798e652b5d317ed0af1879f45e2972e98b50875d2a5d317090b55826ac196609b30f2582fcc5a4174e98eb68efa2a9d31e7d0ae187ab43ca578e98abe85e442eb2348f0ffe87962a1d336131a47583a6154608e2a074c27843b021ee0afb4c5fb42f3a348f05c38d84c103615c30f5d875e2b6d315e3066d85f1c18d253698eb68324ac6d3221d162085a0c170e3613040d8570c3d760b78b2b4c5fb42bc6179d1a478e8543f0d49698f3d8206c4db951698b55826ac2b560cb304d985ecc19e60bf305d98fab2ccd322410f4182e1c6582081b0ecd9ccc2e4d31d5b0f0d87e1c5881426985c982192f8d3170905848fab453ea2d9cba34c5c2413c61f6d0696824b476720c48b434c5c2413c61613045682d4c2f920864bfd4c5c2413c60d0b058585c2c3e160cb30b59826cc3b6608eb0b158352c1156176b04b18798c128616130ea982d4c3dda08650be4822b2f353374f054e566a62e1209e3068585c2c3e16252f0659826cc3b6636af04958352c2ed61de304b193804b55309930f49821943dda16a90b3658aa6cf120800a154c76b42bd97ca98b59831cc3e216ca99c9c857b299532795068585c2c196609b30af9823ac11566bc8a454c5ce42d9d70a98b5982bcc1a1160a9ad94829c43f963f9905845bca6e8a20b08a794c772411597729a71482002ae531e71058483434f65339a1057956ca61a5a0a71048652ca610021e730679878c43e420d08be94c22cc3d660cb304d985cac15d61ded3214857b2f25326e11d8e564a63dc6098d0ae38286c2e0d51298bf68578c177a17bd17e68c52412e94e298f39833cc12620cc10584518a62d4a7a298b9c8233ab4531e7d0f5682ed29453082533805c8a62e1209310f188244491617c298b848278c51e2238ca614c26ac609a542984d98ab12c853170916308278af05328f10ef68a3c4592215ecb814c5c2411661eb30659826cc2e560bf30ef6857b42e5a24a8b3e4c5c2413c60bcd0be685bb2d79328f125e4cf1743bd973c98f39892e447b963c99328857b28793170904f182124188a0a450b2287914128a0967052b8795c3b6e08ef0ff78307c143e0b1f0b8f82a2413120be30bf19d224130a7ac8a364c23643cb17ac98b5295d24e1920c9f0b9993224d99162c9848c859443c622939066c5b3263dde1df53fa4963242e9a0ccd120282fbab19375e13464c273471425f48b864c58cca91208651bac85aaafe9332150fbd57d26139a59511f508c1647a5d57498b529ae24e0920c9f0b999d7843dde1df524a49f522c6930b1b1a80904c2fa936c892aa485aac19661e4b31245552617da17ed054e85d74149e3c1d196e525262d4a7e490659822cc99125a48bf24c5a941a16158b19ea8293c1a5e17390abe82734d2a15a49ae24831642e1609b306a59892610ca449104e691542b89308010b5282fa42fd20d2f0ac08293c3d8a17210abe8839c65b970498b19821943c96) (ReplayFast.packedGroup 6 0xa8b0f458572c11d61d8b0fa587f2c2ae60d4b0ffa8553cba2a6d1505c38206c2e8e16c704e38260c12fa0c930fe1983a2ba2b1f7531e45b456180217090f8485a94902a68150fa38331c14360d1b0b1d85dec17f61d7b0f729a944979216df0abe9b054118a0cc506248d33416521eed0b64858b4185226150fac834842d296c158b84821946faa7de918c7831243bd20d2d19445a0564502154ea40ac20043e1216a505f68578c3e8a0b6504328df54153a318f0ef48553c14b21581114087714178a1f190ba38331c2d920c93042c8206c1a360aa30ab687d743bb608bb05dd82c9c3af65c250fe958796fdca56e52ca85fb967d421dc70f0d8231c7f9a56e58fba87d84199a097115fa8fc443bda15ed0584824b41a5a2c091a66573963d9a3d211f4c8fa84138e081b059392392f1cb1e6d064956396a30a68e58f7a85b7a91cb17ed0af18553c2f3a1ea33252825f478820c82a7b2c7b142a9d77658b1e8b1642e7a486504c282e1c2f0e1f8704238206c14361e1b068d87a6c13b60a3b0f5d879ec138e162705ed85eec2e4e1d5b041d8209c2d765665045791994ecca0a3921325d996894a4264ab32d94943cb24fa4a332c2ae4f8ca17cf37d2820942cdd72658600820842f821f58a132c5f3cf8cb63250aa7571966cb22dd92d305319619267465855190762a8cb1e730eb9832cc3b6608eb05a58f16290cb34110bf65c1962d4a15e30b928568c192609c306715be962b465fd8a7d2c7c242d4a15e30ee18338c154615a3064985ae4aeb215c53dac875e43dca08290fb8897b410a23399060c596963ee215e90b6487d0418b22125059485c841a160cb335125fa96144a0c2533525ba96176617190bd9856ac153966a58b848342c2e160cb304d9857cc125615730455831243c62093105e49a89413da1e510b365929683b20c92a252c20045bb23659062c821643bd270b0a852c2ff4e9d2179ca052c786410b17f2586568270c42fd6f25901e85a929e4b1f090b528578cc64a0c65045287c94192616c904e1825f4715163258f8485a942bc61ee50ee282f142d922b350649594962d4a15e30ee1944943dca6e250ae28fb12a24b1f090b528319448a97e25991287dc43b196e258f8485a942bc61ee504e2857144f597a25a07483002b44b34ff0ac05a896100217090459857cc9ca1622584f1877b4639a15ecae12c5a942bc60aa304fe82f4c2ffa1ee50be787b1414724a29055c97f642cdd602585e89fd14ff8b1f090af1855a43c721f612962877343f9a0a2d0ef38575c2eee1fef0fcf821fc3e9e15df22e2878fc2afa32dd0f8a91f643e8d45c5a4e28206c49b278c50f41527162e8e09c70f4185b8c3efa6ec528c29ab12dd8b1e7306598222c15160a590ad1855bc94526ac58ffe820ba958b0c010be08d3b2a58b5ac132628206c170e224106638346c3db61d7b11b8593162db61e7b11b85e3162fda0c8705c385e7417ba17dd10f45831617aa0c952bfc5fd163d1e4f44afa2c55f413223a62a7a2c2c3cb58177458ffe87a0aae8b0cb3156659d16633270293da2c5cacadb208aab5a2d95142d494b4584d28569451e22dd9047585bac196617b306799d5162fe63eacaaa2c568c1a0965458f9c982228a8b1f090af187f34185a1eaf0ee1964a2a28b16a50b9c9dac2828b09e312fb830c43dda09730eb985acc3b66162b05a5909a411596a458400875c42b02177305789c2a2848b35690ebc5f1163c3208253c225b11610020b09107683422a88b170906798792c79d9784584009de1419660b7306798342c3c960b0905cc8219417721ec10eb85de162e1215f30f4585e2c189216f111cc822e47cda475904dc82e62870b39c920825f616eb0a0cab0ed9875cca3097585b4c282bd44ab27c28a2c2c77b42bda0b2d14245a6162be60cb30f399461615ea3cb8b0c2d621419e60af3065985acc2b9608eb0b0587f2c13d67c851eae85834121a1e15048a825c43fd2318ebe42c5c2413c617ad0fd68584c18922b090538858d4161958858b8482c241a120a711e485421619567c28b042cafd4465d40858ae69fc162d4a15e304fa85b543ef608fb067d82bec10360a1b0f0d8346c2f8e170705a38231c178e79050fb285ce43dc609c3064985df4791d79058af18260c3d0621951a205c41615ea5204a882c26ac16d64204a082d2814dc0a500539985b81612b61d5b05ad8206c3c36171b0ba387e1c144e3fcca502c586c441a2110a902cd0b4609a4205aa448258af80b3e7f2e02c78f4127a274ea602c586c441a2bccaa02c766c2f36081b0f0d87fac818168058fff83364c7f216d8a802c766c10b6081b0b8d87fac2f8e0ac71080999a2aff30c010eea884a4172a2800adfcc5b344bf16bf9860085fb43fca081504ea58fe63c4a0afca1fcc55a49bf25489057a8c1329bf33e7f227c9dde2abf30c59042c85fa4e16179f9b77c855ac2ed61f6b0659876cc2f6608b30f85827cc9fd16ef98b5282fb412c61e630f21855743e860823062c88b2c136e4e990584834242b6e1fb1067882e1455961778aa7cc7ff4d0724b78a27cc200417da0af538388d0b4569a3d650ac08258c1622155d1772897943c61777985f6895fcb3520859057a8d0b4609a79a8a5bcdbee42da235f7059d85cec3e76081b050d85c6c2e8e1efb0b038c2e4106a1d550eba5a5e612ee1e390ab495ae483726bb936dc85adc2afa51390f5b82fb4504a096105b0822cc15661eb305d9832cc2d6609b30bd9821cc3ce6172b0ab5859cc2d160bf3064582bac2b561e63052c82a7415ba24f90f6e87f442db16fb98b688d7dc1676173b040d8286c3b36155b14db5aee6a91215ab0bd982ecc504963b985f68278c2d5608eb3eac5b6e6504a4db984f1822cc3d660cb304d98792c1456172b0ab582bac12c67eb90f31506e68d7216a4bf5cc250c2e86161334348754c3dd956b98b529eae48d7317390b5b5eae62d6e157d289c87adc147268b90ab485a94c172163d2a448260c3e8e0a1b0b1d875643d8a516904db5a2e62d4a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb304d9823ac11562a410b0956db62e9a0ccd2b3687b7ae6db080105f6857cc3be60bf3065985acc13660cf306858562c3f161eb304c5919346faa314f1efb8337411ba1de90ac0827c42c121db90402559b610021f090af187b2418e216c938369b6b4170e1787040d8286c2c4e1727159a98cb4192608eb05499fc941966203931d685b7ae0db080104f18578c2e8e1f47040d8286c164e1e27159a8324c15267f250b09880e42dbe08eb065998eb619e61ff30b048feb47ed96dad85f685fb413c615e32e56832cc2d5608eb0b0982a4c3e5a0c93055185ff42ada0c830fe9821f4164e081b04e387d8c3c86179d0bc985d742bd60a9d04d982fa417161678ae56c5fb419e616090efc88a24431964ad840085c242ab61d5b050d8786c2e4e1f873fe68312418e2632d047582bac196609b306798562c3c961eb304c5858244a6a09f1293058cb613c615e30b0982a4c98c96d2d8fba85c24979a1ea504d282894184a08250be79dd142e8e1f47040d8286c170e0b270f139ff3418920c713cea87b7c199a238f15fa8f2247cda0b090f76833cc15e616f30b36832cc2d6609b3047a8302c3d1615cb04758762c3e961fcb06a587fd4d8297fcd8bf6857cc17e60cb304d98342c2b16098b23268df544512314ea5e6c5fb4e39a17cf3ba285d1c3e8e081b050d82e1c148e0b270f139e7543dbe0ccd1f369dfd48c9971cd8b848278c3c32684d3da695d3411da0aed256682e641a163659065982314198a778ca566c200417da0be90ef48c53c11ba1f5d206682314198a0bb904dc8883ce1120cb30fc5833cc2d66160905598fdb2819b080116ec821942b021e4b04f88eecaae9b4b453c2282314bdb17b4d8666825c4968a0b092f6c833cc118a0cb33bc25f5362c7a48650bb182e1c2f0e081b050d8589c2e4e464d06858f9b419660ccd047587b7c51e279d53f52971942a9e08c506629c9328c9b0bed062c82164b4c20be937525c93613c615e3068585c2c196609b304758d3341156161304f68254c2c5a273906495a1362e1209e3041287864b8ca08590462833141a160cb33bc6c57cc11160a8b0bc5823ac18920a590b0985bc415b21553060250e36130a7d8d8b52878e4a36a1fc5063287994a9ea486520c68256c4bd2081b0f6685d1c956a1edea0c6d5834851a157b0ebd8786c1a361dc706638fa843d9a72b50f6f5aa363d9a16ad1f5094a363ca620150ae350a362fda179d0bae97434c6aa1edf0f668fa84138e15c7040d8286c148e0b270f138200417da730d0be7963943ce615730659826cc116616ab0b8582a74a61a55f8b986d3c942a9d530dac72855cc1366170b2bfa57436ea1a1edf0f6698092ea1b0ccd15fa8df3cb72a3fcd0ad285d1c683a1ded0af68206c125a0d2d1a668291c196657f52ff4558363eea52b50ba387d1c118e0cc705638206c14361e1b068d85c6c3fd6089b0bed82cec14b61f5b0b1d85dec17f6169b0ee3875ec10b63ea10ba687b343dbe37cf29fa8553aefeb179d2bfac2fb42eba1ea30afe83154629e0a3d052e882a2a7eb0c010f8494bd4f44a0af50b6f855f4ddea1e590eac85d642bd2179105c882e642d921f410b0c88ce43f520a5505305bbd63e1216a50af187c94114a16c9064987ab49cb234330b4a8b7daa5eb6cf50f2c857645082336d0b985b3d6be8a73312562883faa9eb0b870bc387e1c10360a1b0f0d828ec3cf6174704e38589c2cf60c070b938756c107609fb223a87dd4d2ea1f090af19654413061e8305e98324c3cfa0c53041a8238c2b460a4d0626855d43ffa1fa905525a5d62c7a173d0f8485a9415ea16df3e3a8342c1966088b05458553c14b2157d3c748d23c2d921f7d0ffe82c942f9e4a290b375f1d618b215e90aa7931d62afa348f0eac9bc943cb14475b1da858f4a0ea1edf06668afd485a950758f669c1942cde154f279285f3c3c320859068585c2c196609b317cc855cc2ca209513512824c2c76b255d0f6f8578cc6aa0ccd15fa8260c3d063f1105e98324c3bda1e7d0f1685b7ae36b3e991f50546d6c56a095b0ead8206c3c3617470fc3921944bd21ecd0f6f825a4130a1f61255ad4ad4e56b63551fe654ad63eea3fccb15ad9d542c7a173d243282e1c2f0e1f8704238311c10360a1b0f0d8346c2e361e9b04ed828ec3d761e7b04e38589c17b6173b0bdd8301c2e4e083b04fd85aec163615690fb09c7543dbe1ecd0b5282614ca6a1ee50fa29dd92ca6b0c010f8485a942bc60b6512f69e754d46a4fa50ee18596419c60aa30ad18324c2d72097d3dac875e4bcb265a4b51ac22bcb7aa0d030b8187c242bc61ef53a3285b7c106a0c9305498270cbcb20ce30b648568c16521da90ad4859bc407217752d30829542e16159904d9820e42ae651850be756f562a9e0c010af19d194192609c33f92825f4bcb2348f0ffe879642eb234d91f6c517565d6a30a2bceac578c15ea16df24eadfc9498c971d58b5282fb4199a098515fa8df3c18b208590af48586481aa0b65216a97354115e0ab928b482fa478da0a9ca16acfc4458e215ecae6ac7c242bc61f75057a85b7ce8ca0c932d74953a4bed216c90b5c826a4c1ab15a30f82503562d4a1ee50fa293d94115e46653b3255d563ffa0bd8b3aad73943dbe15692b4a87d84130a75550fba98d56199a2bf52dca856943bda1e2d34725d556180215e33aca941547f9a17470fa38231c198e081b050d8786c1a3608bb05938296c13761e270ee3875ec15ea16df222a8aaa4e8ca0c932a748570c11c615a30f5185ae4c6d21d790f10823c288ab16a50bf68578c16ca15c51c409b892a0ab080106668afd4b72a15a50ef6857b4683a239d06599dca496521580adcac278c9b2a1ded0af6824b4473a284906598f2243c963010a6cac2694481975958af182e1c72ea081b0ba685d1c13061e8315fa93a547e221ded0f1682ff4708216dea74ac2bd4e9a216deab4ac578c115e168530f285d3412e21f6128b48df3c968a2bf50584833cc15e616f3065985acc136608b30af98302c1116) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f15044a9750cfa86404321a1c33343dad7d4386668279aba870c010f8485a942fda74d13464897e42e8e1f470463829942aca17850fc28206c14361e1b0eed82cec170e0a470aed858ec2d36179d050c857f46b8209a10f4c82b846fda6599050891562988716a52f8185b543eca7f48a221c5a94680a1f7b067d9fd2410361e1b0b329420a808716a50b32875943eca1739133096e0c90fa4f02a3c1c599c87920d0eadc1c30042fda26e92f818225412aa1f410bce826842bfa1ea3165a5d60e180217ed0af1993448d0652d1127885b54112a1f410bce85a84134215fd0eba828f4116a1d6306518d5628d071f15155a5ea0e180217ed0aca85b54112a21910bce826842bfa35c0ae41d11f4b0fa40fd2d81826cc960564838b9c87d3a89073f1134ae951f2b1071f7b067d8206c3c36508385c38e6a2c1071f152f815020e3ef629f913e457c0e2b2a77030b6a53c0e199a0b4ebb81c7dec53f23da8b381d1244a1624630bd81c76543ae95b0385f98df82d6071d852a3e52c0e2b0a735cb981c7c242fda15e32b0183514168a17450fdb85bbc3e3e089f04f7877d4d2fa17ef0f8a856542d9a16d50fbd833ec10361e1b05c38231c63d156038f7a85fb42bc6540304218310c107e740304638786c3b8e547d0ec28321411c617feba01ccb743d9d5403860085fb4b7fa0ae90f74823dc2fee167727fe9f1f43aee16cd0f8a85654abf94ffd8498878442d6e67fd8abe82d6468ba32dcadfec30042fda71fd0ff28205418be1f5f0f4f9e7f4f8fa0b9f0b66957f62daa65fd8fbd94cf419f579fd8498878445bd649fd8abe8253ae3fb1f090af19cbf4befa1fcd0516855fc9cfa547d0ec29f1f4190a09850bbf82afc2b9a7f44b97ec577ce9a217470fa38206c14360bbb0be3826ecf1fa0ce727be943f2f1fb0c010f84856c43b620bb135be543f6111e098538ae503f62ad6201105b557df6eefa6f7d92db951f29efb797d05c75ddf6b2fa68c8abbec5b344809677d8460828628efb170b05b59cd72b6fb54891f3f5adf62d4a15e32a3e832143b0a1e85054287cdc3f2e0c573dac8324c2e4a16a305825e5f6130a547cacbec3214a8f9697dbe3e878c418a2617ca8bec9bd4ab79617dad3e949f43bde3cb90ee75b9f62b9a6024a73ec24c43c22467d333ec55f43e9d467d84c18eee43b695a7d8498878442c9e157d1d31549f63ffa1fd9104687a0af8fb1e730eb9832cc3b660cab17ce551f65d6a3654b23ec206c4ed9447d8b5588d341355587d8685880442e15487d8af182e1c2f0e1f87040d8286c3c3616270b938209c93a957bd8afa9ccc2cf7b0bf53c9851ef62bc61ecd171056ef6174a3c0d055f82e942f4a28f125a2823ac19661ecd06798eb2c8a8955bd8ef6857b410da41bcbcdec7acc62027d28b4dec25c4b97949bd8407822dc2c66248eb0dec9584de3141bd86368f222fd7b0bed0b8e8263c3ade0c2f1be7828e4814946bd96e983002f57b62d9060056af62bc60b870fc38206c3c36174704138e10413055cbd85849b2f619e616f30659826cc11d608ab14788be72b17b5f3d1e075a2f62be617f3065985ecc2e5616eb1478857b2be7b1709067982bcc196616b30af98572c3f960c490ffa96ca2967b1ded1a0e9ed12a67b081b0f0d85f1c118e7ed8ae9ec571c4ad208f8a69ec57b4ae8a0cf2aa9ec342c2e16453d8659826cc2be608eb04559f0a2e27b08b30f59832cc1366172b05f982bacf8514e3d8b5285f147151563d8b528571462d1463d840085c241a16170b0f85832cc13661db30af9822ac3de667c93c1e910f416120ab11d48510f6b07a15ecbc1ec77b4b07b67c90b1985cdc7e19703d85e185df2a07b0bed0f318598c4f3a085d0f615bf76195a1e7d130a5df7652ba245d0ac059f763ce61d730659876cc2be608eb28425cf76134a15a505d285e9451e22dd9047585bac196617b30679917762fe679dd86849f674161169dd8542877c41a1171dd8bb8834a2a3bb17090498878c4652a44dd0654831242be61df3065985acc2e560d2b0ef6827b43e9a166ca96ec5c243ce61d732a32832cc3b6615f30655831242d5209eca26ec20042e12086516ec8792c1a960cb304d9857cc2de60c490b94829442c120cc10ac059d762d4a715d3daec5ce42a9d5b5d84988dc241a2231d4b9aec2fb4a9122f5528828798c10b26d5d8aae9fc629abb3d130aa75d57610025489274c8316410b21ec11c5a5a57619e620110b795c57613c6559d061f896342c66341d36ce832cc3ee615f30b55823aca9123e7f2c2e82bcc2de609f30b59826cc2f66162b06a5822ac3ed61ded3e148798cffb20962ac2ec20041a120b093ece9be742b021ec12dce93a645ea96f9d840085c2415e20ca10624821643b922538adcec20042e120a010f6082fc45eaa08a936545f6761002499d0b845b676bfd23bed11c995222ab3b16a50431946742cde178534cec2e34fb19499dacc09b8041891519d840085c242d4a09e30af182e34871a0a650ab287e14115e74ed2bf685694118a0cc50aa79d474196608b30af9823ac3bd634cd06248584c2de209530649825f4ee3a08ab04d985bcc2e1616090b3882ee459b21580bb8ec27b42bda162d0ba6833343dbe09c30f298789c14361f470ae38320c3ec61f7d04118234aea3b080105f6833cc1a16158b0b9591934ac3a160904f885bc4407215810ef482e64446a3df6bb0ec217414f1561d84008278c2bc609710b3882ee42b721edf05cc87b3416321581055987acc683a20390b59826cc14121f8b057587fe42c26082304a9829b4192609ed04e1825f42c5a528d0fb155fb610025c651b2c8b764d3da0cb306798562c3c9652ed0432859c451e21581067582c642d660b9910c687e2c3b727088b4f6c20042f1608eb147897b6410ca094b06a585acc13661d8b0b7994bb42ce20a090ac082c6417321db905fc54bb61002160904f8856043bd20b9904fc87ee2e9db170904f187a94134a0a250612820942f9e64ad39b68312418e25b6d05848efb42de6) (ReplayFast.packedGroup 6 0x17270ead827ec104e16c9108082e342b2a096d20799a3cc15260ac51b098324c16ea0ca520ec8574410460bcf2eec8798ad1e715e327b985cbcd80257591bf4503ce133e08350aba8314484e54f7384f1831c4118a0b09067985bcc13e60cb304d985ecc11d60d4b0fb5954042c255d738b4f827d46c620af504cf995ce3e2a4573960a9e5ce2d9a32c8acb9c8404bf3268b8a4b9d2d8c2d497173b8d19f4ccc3660b290b4f9decc13ea56732a31919caace7163d1f3f85c3a8ce71f090b529b8142d925c73213995ecc3b8a1e4ea139c2bd4cfba1e30ae39c5c242e520ca9055483424d4c60af30b79827cc2d6609b30bd98292c1a961f6b043299ecc12c608c30b625dece2aa25c00abd9d98cc133d67b38b8487ffc2e520ca90554825441a126a63067982bcc2de60cb30b59826cc18d60a4b0fe58352c3dfa08651bfb8318c1a1a09710b62586ce2e120c492e19857cc3be617f3065985acc2f661e7306798792c2e560bab0ab5859cc1a5616eb06849a2cc2c7a6b632a1985a7c13ea08652a3187d14c16568b384f18258c3cc60d4313f2582ce3ffe6b633599858f42d3e0b3d04fa9258c16a21e31057a94ccc133d6b3384b18798c2c4673d8a999d258c16a266330b4f5f4ce2e125e330624857cc3be60cb30b5985f2c2e560c2b30998852479120a230fc6584ce2c1a1eed06a198c62bc671ef12cc087eb419e623610426598ce2e1209e305c691f4ca8665c33049287ca42d520d0935318de22b86717090624857cc61ee1df2aa19c5c24184a0a2506248f2242be61df30bf9832cc2d6617b3067985f2c2e560d2b0b7583424e7b2160ca3e9c5c242b2a4a05370298f4c18926f530af958f4e3e120b290b649234ce9a217470fa38331c10360a1b068d85f1c164e1f5b0ebd9db4c15e616f30b59826cc18e6157329a95db4e2d4a0b09068487ec412e216f10b97829bc170a7cd33a6985e443c9d7cd38b528578c5c721ead1adb5d34e2d4a0d2937298799417fa1e6d0bd187f4a91a716a50b72884042f8e081b0bad95d4cdea70cb30439879cca6a557538af998d4c3e560cab0b59876cc18e61d7329a9c7c4418616353a2a9830c43c224d533e5482bca9aa70b092c4287ec4756a1eeca2a9c25cc2ae654650b59826cc149616f305849621412e26a630b625b94e2d4a7a530b72884041a5256930be35e94e180217ed0af19d344b57a17470fa38206c14360a470be382fec19265a29044a85e743e8215fd3429c7e8c2d320a3cb829c5a5cf80a1f36b029c20042e120bed33498f9fc3c7a093d13a7833a412023c95068582c2c2e161f0b2c3e832cc2d6609b30ed982bd42be60c0b0ae5823ac14961f4b045587bcc162a3309058496214e3466a6304b883124fbd216c51b2c55a4e1036175ab349c5c24101e2bf51be788e3cd6c6159537029384c8a260c493589833cc15e616f334ae832cc2d6609b3057a8572c18e6157319849bc4c12a21e2f0ffe9804ade27080105f6830c43e2216c1056095ca45baa318eb589c5c2416120d0914fa9621412e21f2904598b7643dda0cb304968312c2d8945138400857cc17e60cb304d9833cc14161eb30584834243ce209711daa5384e2e120bed04f18222414e20d2d2c5e82c243dda0cf3057985bcc2cda1f53065985acc13661de30ae5859ac1a96330904329c68c118a095d0b615404e112a3776b009c7c24116615f306058572c11d645a322418a7d466126a511f5482bcc2de616b304d9831cc3f960d4b3bb187a0c2e8e1f47040d8286c100e17c70f139078c3d9216c904b68574416e941e3840085c2413c60c493ef4821943e8a62e30f7682aa450920c3104c987c442d82160cb171c200413c615e30b16824b42c2609530649879f43ca61e432071829442b0257291fb79838e1a2a318ea071c200418624da30ac085b04ae517763908085f1c10361747144a855f4139d6b63867a956f296c7596304b285d9419ca16e510808bbb4104e0a270f0d85c6c2c360b5b1ce499ef2b2c7634928619b2c292c717090624857cc3be60cb30b59833cc14160d0b047982c241a120bf104b8878647b296a6384968350c48221eeca931d2814870962638b84857cc3d16178b0624822e42de22398aa31c5a9418720ae50b32834e42e72156912db9148cc745606385f68278c11661eb305d9832cc136617b30ab582bac2b56548904b18798c2e860d433eac58e8eaf860ab70ba79268c141d6da38ba182a729b470af114248342458127d18a2d1c79cc2ae60cb304d9897d293471e4f3f515c68e14e20d2d05849eca43c197ea38fb09cc8c186a50a33951858cc153e177f0b7f82ffcca463c0d05df5ca8e3e9e09cf05f685ed4119e44a30f8f83074123a652313a7856fa894768a30b668593ccb8568a385a78213cb80a60b8a851c20042e120ab10b2b8575c2fae1e370b9b82c24ca461633067985b5c196616ab2dbe5cc8efa461737066b858cceb857d238ea782bd47e1a695d15a6951f2aa477d8504275948e2d9a5a22a291c20042e120c8105408778417c21fe7048b87c5c3b4e16330fb0830c43ce615730659826cc2d56477cad11d888c3c9e7822a511c33d43aa273c90f185888e10020bed0674876dc116e1f611e4a918f415ea65c30f3b5e08e9f8617370b7f82ffc193e1f8f0f1787d84fb0a65c3045f5bf0e4b3a4482a7e1c58cc8f8657c3868787d84879147c3b9e18265c3ec265c33ae18335ae78765c329e1c753c15ea75c30fb08263c171e713d3bd05d70e15ea1d972ce15970e3e2a15952c4185b52b3872b4d34ae9ac0a938716a50ba69b30cad8676c3376182b94cd856ec3b1618e0148e8576c3856682a7aad870acd0bbf59b0e85860acd054f85dfce58632c504e75cb0e2d4a52c38b9c8273ac58732c5175450b0e159a0a9f0bbf91d0ad9870acd0f9b5330e159a0896ba61c5a94fe921f6520415130e2d4a1f850ee1980943dc61d652e9e5430e2d4a1f3931a48e722fe877743060057d0e72ea3ea10ee1974f2ee871dd505ea87e5452114743a221856549886))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ddb046c87ff4cf3208390b0c9c0eca9127f9b042c87b7c9aba0d0b0f858c78c19661db30af9823ac2ed6563b0b6485e44587a1f590f1082862ac770c010b8485fb42bc60b290624823146cb2543b064996da43ada1fa1050287f4c187a1598aa1dc278c15260cad0b099992c16a61e4305315c0ee18021f090b5587aac196616b30f398342c2ce60b990af487d64f7b71e110bc882e44186216c90fa082ca42e420b50beedc30043e121e590bac85e44172216c90fa087b44dab159db92c69386cf80a3d12b8edc5c243e1216a50fe28319414ca1e650aa7855f4b0b66d5b3a6885d1c3e8e081b050d85f6c2f8e1f5b0aed858ec2ef60bfb0f139dd6c3cb217590bc885b2416527f1b06858d964196615f30b5583124a91208c53fcd8c30aeeb716a50af187ff4114a6c99064985e44b4524e5914698794c3eb2169505e182862dab716a50af1858f4ff361edf222d9916c2e8e1f47040d8286c2fb61f5b0aed858ec17f61e27292d879643ffa08a5364c8324c2f222c3d2d1482a349c79525b8f8485a942bc6175910ec85e44172216c9178182862c8b7605b0bf65116e2fda705b0be35616e2fda095b37029c16e10361747302dc5a0c2bba24ecbfcdc23347cfd5f9b861f994642a9e157d2d0c92a6c1a161f0b0659876cc116615f30f799666cbb36799b3ec65766e2f8e0827040d8786c2e8e1f87243297182f3371f4d3cee5666e2d4a0a650ab285e143f0a166f04578f9b4199a1f4d0f6f921f490ca74d10ba38206c2f8e6d2d33ae52a6e2d4a6b1b0ba387d1c10360a1b0ff582cec170e17c7059382fecf63608e50532855942f0a1f850b37822bccf566deabf8dc5a94164a1f250b3785f3c3cb21e19185488762f6374d1b218d822bad63716a52e3085a0cca360bc51b0950c6e2f8e7d8d0fa69b72c9c354d1b8b5287b148236651b8b1e9219418b21f87144e857a43c361ffd19ee88762823774d10ba38206c2f8e699ca70dc7ae47cda5169320d830fcb5b2154f0b52855f4a5d6166f220d95fac3ffa0d250f7285a0c3b8a0bc530de5906ea912692aa20dc5a942f9e63eb0b1e95224e9a20c3f0ba39686410366deb063287714178a6f18abf5c5a943cca0b6538f585f3cc7d6163d3a6896864dbd563eb85f68316410b20be9204c5b7ae2e8e1f47040d8286c2fb615db0f2c887642eb20b91050c5c7ae3ffa16830ba387d1c10360a1b0ff58256c167608070be3858ec523a1f590af488e9cd33a0c3ea975c20042d4a464d0b1e95224dc0a4a053a689dd2c187e17470fa396b64b432081b050d8776c167608070be382c9c14b61f5b0aed85dec17f61e273ec69a77419e60cb30459946ac2f9e1ffd2cb58799416ca291d0fac857a417320b1933be85602b2d716a528b5831947d3a6ef4a8b5c7c242d4a1ee50ee285b242ba24599041c5d9ae2d4a08e5053285594de5661ab0f1c9232cb5566e05250295224187e1f850bc2822bc2cde3e6d24d59d3442e8e1f47040d8286c16760b870be382c9c2c760bfb38ae8553c2afa71ab33d5c200418021f090ffe99e641072161905cc857a43bd21f590bc882e442d921f41059485c843f4215812db482a4c407149abb31585b7ae35717cf28d5c2094e39961ab8b1e878e4b5557eab8b84855ac3ed60cb30bd9822cc2be609f3369583422b55708010b5282fb4e1560c3f3495822bc170a166f274c8316410b2534b058c85c642ad60a9d065985fa4517170ab8b5287e142f0a08af0b378f9b48c996f2b8b8485a942d5609ab0ad5945a4196609b30bd9822bc19e60bf305d982e141a12166f3695c5bc4d88a0c48ba95c33d48ba9552b85f68316410b2155d301c94d2ad2570bed04f18b6b4a2d21e6304b187d0c16860a9d0f6e8308c7a5a1612b315c2bd4e27a67dd259e9ef2c9a7a4ae0b915c2fb4118609710b3182c2412460d23067982bcc4e9e0cb30b59831742b961fcb1eae83432e0570cf319fb540ae13c60af5389e99f74685a7bcb0af6877b48b0a1e630ea988b82f79708010f95822ac77122bf50b59826ccd17a17730b799df72db9708330b19826942b4a17a514788f034e7ba4b45061f8b76411d61edf045790e343d9a1dc3065985f1cbfd2081b0b1e8ff02f597534b042c56b2e17da09e325ac8258c3cc61e23051182a7412861613047582bac2dd60cb304d985ecc19e61eb322ee5232e3eea7f4b389e827d414ee4482bfa5d3d2c3cee1df5053b53d2e569a4482bba5cad34d2ba7302b3a5c5aac13560cb304d985cac17e60aeb3c1454d2e17da096336ae8798afa97080105f6827942bca1de505f285f94193a176705ab831dc15de179f0fcf8297c2cbe0b5f0baf834043e020a1d068e9e92acc971e7d180a8220af49716a531858337c2e66658b1478823ac2dd60cb30bd9833cc2fe60b09068487ec4b0961f751f885612e2e1216a50b4f832f4fb160c490b9485bc414de09cd0bc28568cd68a77030b718271c84e6081b04cf87fac170e0a473d419fd0afb1771a306388767c2e5e15cd30c59130acb172f610b4f92a2c197a0bd127458267c83161e4eb0c5d98c42e1d418b8b5285ce465ba7f49324553a2e165a0af50ef68bad4d2ba172b05848d6741a114a8b8b5285a7c197a7b0b0ecf9022c133e508b17509fd24a91774d13245c5d1c10360b87052385654139a7a830eea5422e2d4a1f3924b95022e3c5a5f0abf85c7ce4a4c55f0b8fff82bd457421ded053e87cac2d66086abd85c5734e616099f057a8d8c2e6171f153a619e5cac61716a50431858cce2e61d9f1750975cc2c7a2f610b4f8aa043e7a170f05c385e1c3f0e0c47040d8286c3c36171b051d87dec2e8e159b060385c9c3ab6083b04fd8209c163621010b8487c242d4a17b522f99fba4196615f3062482ca42d9216cd0aca9dfcc2f8a4ff304cf82bd45d6a695d11c853fcef1d21e4ebbf9c30042d4a15e328748d84c192639d71282820d4196a157d0f6a8e7242d421dd104529076453fe17a32c00517ce3d921f090b528578c55020b870bc387e1c10360a1b0f0d8589c180e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7b047d833ec582a081b050d8786c170e17c70aed826ec2e0e0b470abd88a043dca703d05e9823e4192616533f1283062f72f1fe70beb8263c2dfe0acd3acb54e5e122e1e372e9382ffafb2f1667068787d84a5cd4d978f1c9148aeb2f1f613a8b5565e2d4a083304b29609ccfce721712db855a4b42e1fff2c8b9c05c13fe1617051b827dc123e155f053f87dfc3bfe5097368b87ffc3baa1f7b047d8206c14360c870b838763cea2e64978fff878e415ea4267059f834243e2a6316a84bc7ffcba2e69173a8b82bd4167e1f150f6a87dec11f61e39040d8286c84ce0c870b8383424c62f798706789261c8acd5d178fff9b45e3eea1d8f3a8bc78e4b385551784049861aca2f09e30ef68dd842bd959178fb09c45ad22f1fff208b8763ae22f4e17370b9845e3e064117848182c0c3e7a348eb70bc7ffc3b1d4e178fff8763c420217c7040d87dec62515a17b80b87ffc159a1dfeb90bc5fb4f9321dc30be38209c10361e1b0f5d8271c15761f8705bc85ae42b460ae3240bc22f42f397017908085f1c104e081b0f0d87dec3f0e2a8104fa8b422afcf0acd0b9b59f9e180217ed0b30855a4c9ce21010be387f1c104e0c27040d8286c3c360d1b0f5d87dec2f760c07054382aec3f0e15fb15409cb9c3e2a0c950baa820d42f3a1f410f5085a84c30e16b905bc85c342a9a0bdd0eba5cb9e13ea16d4a973c343c3c7243c8a173d18f42e5608ab0659826cc2d560b6b25815939e2bc61fff04ff8585c146e09f7048f8557c14fe1f7f0ec7826143c726e2733d382f0c3b861dff05669749c3eea0af5059f94a9c159e42670684833c48ace0ad30b699a19ca2ce1578a2b3c578c16da0c930f9985f1c103608a6a8b3c5fb42bc60cd324c38321c150e1e87040d8286c2e361f7b065d85e1c3f7616d50b5c85e743bba1f04a133c33cc3de609f31165832cc3b6617b30b5587c2c3ed654893d655a19e3e121ebb0add8206c3c36095b04038321c11b60b7524c38b0f4748167a78f848578c3ffe47273e4c877fc159a5d270fba833d415ea0b3f056794a9c11f21ebb04dd856ec3b76081b050d8786c2e36095b066d8776c167608fb046d8221c2daa2c3d3cc3858f42d920c932d1c82b4c8ef60a2ea953c2004180217090af48208445962af70fa083424161217210ac08330410e260a73aae9429e2de2284eb053c5c24b8661729045487ca4186241450f39832cc12154727860085f1c10361ebb047c82de410421f410f5082684da4d5d2785669670ada4f0b6d0be387f1c104e081b050d8786c160e08a70bdd82a1c1576798724c385ae4c1aa1f32b713c30043ffe1f15064a82354167e1f41057a85c84561a0acd0eff9f2643b8617c704138206c3c361ebb04e382aec16f26a8705715609e2fda15e30fff87fac1836161b048d82c6c10360a1b0f0d8346c2e361ebb0fbd82c1c2f760c0705438756c13f608270b5d8311c42027c9904ff8585c146e09f7048f8557c14fe1f7f0eff825a43b0a0acd32639261c19261f933cc3823e416f21f150af485ae4167e179d0fd187c142c320c9905178763c14720af52a9e930a4a9121798b263c578c3ffe0cf1362394d1c3c860bc3064985b4c19a61e4d0b86857542c7a09630ec7855ac3ed60cb30bd9822cc13e62799068454d1e3e1217ed0af187ffc16f216b9067c87fc42d925a473cc387634d70e1ed50aea8324c155a172b0fba858f412a60b3f06598d0b43cc6179d0f3585d7411455a478fff87c54167e0af526149c4f43b1e548913cc940aad88f1f090fff859841a120cf30b79827cc196609b30bd9857cc2d5608eb045587daceb0e0b790b5c87fc42d926b870f8a82cfc15ea7c28b5c3c578cf30e1d8d0649858b4155a0ad30ef6820d43eea2504bac3c7ffc3c8609632a448763af30f15e30fc98214c3b1949878af185b4c19a61d4cb0c3c7e8cbe31418785e1832b43b195e878b8685532dd0f1fff0bef53a1e3cda1e4cbb43c30042bb6163b2343c5d643ab21621050c5aa1e2b4616b8a543c78c4e4523794a943c256c3ab60b5b040d8786c2e3617470fc38ccbaa90f0d0b058585c2cfd4a0cb30b59826cc6cb2162b045582314198a08ad1a66827b29e0f1e9f046b820fc2bbe4dfb0b6f85a9487f60c3f0b999641c18660a3304d285694a8ca0af52dae5d41e2d4a17850fc2859bcafda08aeac83c5a94fff6766b0bc287e143e9a166f045785fb415ea42072326858f4ceba1fc704138286c3c3616470fc39dfd2a40f1ffd0af48ab72840f08010b848342c2e167ea50659826cc6cb208b30af9855cc118a0c490498878c4c00f0a512003c34442b017ffba5fd85d343e9a7d8d0be38209c10361e1b04e387e1c90ca3ea0a5fdc2bd4569a695d33ee8d95287f708630b1982bd44b1a59c2a6fdc5a94186a1ef522bd820cc12ca17650b7285ccc42020c3f0be387f1c104e0a27040d8286c3c36171b0bad85d1c15b60bdb0b9d8586c16b6154f060087c242afa74fb0b1e8a2549af574fbbfcd87b7cfaf617cf0ffe9bdec512968fbbfd49186291f75acb25ac9a4ac2d56096306598342caa556f7b8f8489634d25608af104191dee2fda15d104b6820e418d26d590eee87fc42b31437bb93287d02faf70c010f84823649af740590bc882e44d4f616c8a2bdc5a94bf3608630b199c76c87761f4505b28553c2afa1ec50ee282f14115e727b0be38206c2e8e36130b415a9ee3e82745936ac5c9ee3e1209e30af187ffc192620ad04a982ff42e8e081b04ad8201c164e16c90eb687f4ca77617cf39dd95224127a16ab04d594ba4196609b30fd587bac15d6167d0b0987cb46d2973bb92c6982e2a77715d1302c96da28777154f0abe9616ce976163d222d9fe6cc8b617470fa38206c14361feb066d85f6c16760b870593858ec17f672bb12c6968e49c3617cf045787ff441ce249d12765caee2d4a17ed04729f76c3ffa6799041c8777449d974bb860087c242d4a4a053a6885d1c3e8e081b050d8336c3bb617db059d82e1c2f8e0b270fad8576c2c760bfb33ae9676c11ca) (ReplayFast.packedGroup 6 0x9cd060089ea42b2a16d5061087a52a9df097111c78afd43c5a0b090f76833cc196615f330c28330c2c2634cd0bd69384a9edf16a50ae6945142aca436f06008b0542afa2e290f8a8da2cb432437aa1b7c3004fbae5d9b2e30983142e8e08c7040d8786c2df6080705c38771c106a62610aca9e5cc3aea0c9510a25b9be13ea4e6f8bda93c1aecdf0c0f056f87cdc112e0c3f04fa830042fda49c31f369dcdc7d520af5067a8c2bc582a63493a6885d1c3e8e081b050d82e1c2f8e15db0b1d972bc139e157d2bbe82efc57ea09710584833cc15e616f3065985acc13660a730af98302c3d161d8b0435827ac2ae661af36f582364855e1f592cd7c5e7414321d95044a8208413a961af8b8485a9413c615e30fff87d14178a5ed906499f7a46faa09533557c31242cfa3c890b098330c561142af86009ef6c3e115caf847582bac2dd60cb304d985ecc19e61eb33aa2562be2fea5262b457c2b349e6d48af92f6822c43e6260af860087c2419221691192087d029e5f31390fb18271c178e081b068d87fac15f64b2f8bfa8e7246751532f840085c242d4a44cf22a785a04156216b10f58878042e0216890b04833cc15e616f30f798265c196616b304d9876cc3c720a730bc58232c2d560c6b0475877ac2c161d8b0fa585b2c2cd61573045587c2c7d6a09310f188765ca05e0b5104fa88e64c04a1785042b540be17da09e3311287544e79e09ed043687ed42c2609350b498764c18fa0c790ff4893dae79f16a504f18578c2c5a0b2d051a878d42eda161304a999b3c192617c7040d8271ce51e71b50bcb85e14686a08570f529f23c3ff2099511668fe82cd9f16a504e1825f4178a1e530f138286c3e8e15c706419ca3c3ec61f7d0bcb8208c6fee1ea51a1a5133e100217090af08778417c21fe10b00828c43b4e09730ab9878e42d6609b317da87d2c2d96170b043e8fad41a6a162d0b52827d42b2a602504c1855943e8e3e45050d8270c7cd1454fa0c79a53c658a0ab6b4a7d5824e49d494f8b9682c44b11d514f840085c24619a0c4904f6829444eb2172abb27c278c3bc60b2d06629a93c6e1251dcb527c25cc47ee624eb927d713c658a3338b127c2cb4198a2fd5296e5713e18021f090b5285fb413ea6e053eeb92814b7f232c50aca9e5ccc04a0c950472829947c8a1f4105498270c2d421f63041187a8c2f3a17870fc38ebe414361e1b0fbe87ff415b60c0704fd9b564106a16c90aba87b243b5a718f24c7d4614109d718f8f39832cc441e084ea0c7c300417020c412dfc82b84193646090b4d59a3e7a42255d14085ea3ee16e713d2a3e878e4174d728f8b528770c3f0a1ee2a147c598475717c8f84f1827b4165a1613047e82c8c144a08d2a247c5d9cf11f32c50f275623e17da1fff0b9a8bc241a69508f8b31821743cc5408f846985acc17d55f0f857a9c4f2de1f770f0bdf99cdaee1f49572b87d783c174e285518468769c132e0c8f05c787e3c986e713d33ee9c2dc2c7a09f53bd09f75c940a0a0f3de59e0f4b8c215ed22c28a0242e8e1dad14fc8fb22bc1f71f7260795f9cec1f1f61216b5583e17da09e305118788cb41f161304a182a72941f5acb0b55826ac2b560cb304d985ecc19e677f6a607c78e43ec251f70fba8faa443520af5067a8753c2dce173f33fb5803e91f6548904d5856ac136617b33bfbc2fcc1766799ab3fbc30042d9a15953cfb971844bf27dd725029e5cc2e8e221d064a8206c2bfa1f410b7d8201c2d4234f8bcfbc58f4b4721fcf0ffe99adae3ef2a5526cb547de2d4a77370ba68e95499861e3929cb933dc5d520bc504fa85654658a2a810bc387e1c14361e1b0603827ec104e08353fdb533de3e124777182a985dc2ee21f7104fa8565493862a810bc387e1ce4b20a1b0f0d8301c3ab609fb0b64820d4afb147778f5c9fcdc55020b870bc387e1c5d52081b050d8786c13b60a3b0603820ec13f60827041a8300413ea159514428a2743ffa40b6b0bbc5a9460aa4fb705c2827d42b2a49c30b1e8aa04170e17870fc38211c10360a1b0f0d8346c3d7616270603827ec104e16bb041a85ae4ff6e0a9305e187de42bd22125062c82c44e49a2ea8bfdbc578c19263613128253edec66e09f50aca9270c55021f3d05c385e1c3f0e081b050d8786c3d360a3b0f5d85d1c2c4e0c07041d827ec104e0835175487c24510a50e92b1e85a0c17860a290ffe823e43cb20819042885d62cd6f2a810f9e82e1c2f0e1f8706238ebe4513a221d040d8286c3c36171b0ae8825f43ef6159b060385c9c13f60827058d9dfcae16f0cf3229e85bcac16f51570b87502de3cb24686bf9bc27d4cd855f3785f693d6413c54f37a8b49906aee6f1e39229191f5ace6f15e70f3f85a3c752a0b7f14468e894d2ae67c8b19bc2004180258370b1e8aa04188e67d70b8d857a416366637152a95f9c435228551d2a878e43ec221250588834445d5222e5040c96892cc6f62371f548c2342f6a1f61057a878e42e7e7b56b11bd30dc3ec2394d231e878e418b14c378ed38265c191e0b8f0fc79c4f494ad5837860085fb4c7ae09f505ca87654940a1f41064a9f75c17aa08210bce99f5ef7ae16a4a3ebda574b2ad7bd785c387e1c108e081b0f0d8346ceaad63d7b6eb827d4e4ad7dd78fbd8a7e468116dd784fa9eb5c2d4a15e305c387e1c108e081b0f0d8346c13b61ebb0f3d85d1c104e16bb0f7287a0c1306565705e98ff94f5797ad7b26b879ec3af6081b068d85f1c198e3fcca16bc20042e120ab10f1b85cdc16121e3921335935e180217ed3e288786c157615bb067d8791c2daa0c950bce8864413423e450afe82f0c8fd20a3ca3abcb0542da97b578b52858f4550268fb05c387e1c108e0c59040d8786c1a3615e93aabc7aec3cf608270b5d9595c3dc9595795a69bdf2d2af1f6121735255e127e7157857a9ee5aa2af1d670aab8a894fcaf1f610f1c9f52adcaf1f610f1c82e62ecaf095938ee5595e2d4a15e3047c855e4178635b70b5c5295eef42502ab92bc5a942bc647a10eea87a0c1306))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e418bf687fac1636081b0b8d87dec188e38f10b6a659062d4ac3810572859943eca0d390b9cba90413ea154ef520c553c2d6ef24104a7ac903e4830cbd04e76c9063d9e0ccf04e7a8104a2d23e6d0b2787d3c109e5523251198fac3a9eb44105a785734cb85b44185f6825c416120cf305799b2f4196616b328d5822cc11160a8b0f45831ac3b160a59065c9907c3bd2761d18c7681062e9a164f0b848278d470217b50ea782bd4ec9e498f0f39825cc196616b30af98222c199608eb0b65821ac3faa161324a783124124a084f052c97c0c581e62c90b0a833f44a31a3818fa791d0b87031f090b528578d29020d450ba28559c12ae1fb70b778787c113e1e49068982a7c2e6609ef065e827d57d021def0b278cb742afa17470fa38231c10360a1b0f0d82e1c2bb6163b067d9ebbc3ab1be818b52830d5cd025caf3c8f910fc2fde15cd301285e14cc560c6ef340c30042d4a174d066687d342fde6025047285e1418de15957a4082bd4840e464d56408206c3ef60d470ba3877542daa098306108fb642ef9ac818bf682e1c148e77f4fa40c5fb489825f7f18f4652062d4a17ed0af1bb4042d3a1e9d04ce876f4177a17bd0fde8285c186e09130f7f85ccc17be0cbd064185d1c3e8e08c7040d8286c3c361feb040382fec3d8e0cfb0ee3827d56602db012e579e47c887e1ebf0ae6aac03b603174d066687afd56030c010aca9e5cc528a27a8d980c34fc2d4a0ccf3b4385594139a8301860087b8c3f861f151b458d7e3da0316a50bf68578d2402159d0ece8210c18860a43058985c5c166e1e130bff85ccc107e0cbd04fa827343ec609c70ae38771c178e081b050d8786c1a361feb04ad8321c168e179b046382bec1306aa016d00833343b7ee60186009e5cc4f521595064a8b0144321da018f678cb7497f61f3ed500c97b4739267bd0f98822c4c15e177cc900c7c242d4a15e332bf87f34105a0c2d051685f9c17ae08f7062f85d242efe17330aef832f413ea53ff0fa782f44139a0c013bff82afc12e20b09365e82bd43c7e32dd0abe85d1cc9a2467d040d85f04100e219105ca85a842ae977ff8b52980942f0a156f3315878fc3e2a55ff1d6c8cb72a7ff16a50ba683334157e6025047285e14c9fe51feaaffc30045c52368b10c887f042f821e8d1629826d2a3ff0c010bf68565485fe081b0fbd85d1c3baa16d50f41830842bfa21910bce85a842f0e1575050d8301a85ff0c010f2d8201c190e157504a687684181164ff8bf6913043d065f7f23bf87dec10360c870bce85f743d4621e8afbfc2e1c188e081b0b8d82c6c73925ba0a3bfc5fb42f3a4b2f0bee87a8c18361e4d050d82a1a86ff17c704138206c3c361f7b0b0d87e1c965d657f8b52909fc420217330be38209c181e0adf044b8206c3c3609db0fbd85d1c3f0e0c3f308b827d4938677371f548273c2afa7aef144a965ca84ff08010b8482fb42fda573f0b1e932fc197a1f3d060782b7c3e6e08970bce82e1c3f0e0c47040d8786c2e361d9b04ed828ec3ef616270ead820ec104e0b1b375f945a47cda0c59042c82fa43bd20a9d0f8c8560411661eb30659826cc19e60bf305848342418e20bb9062487ca4bdb16ebf8ba68333477527abf045f877d4957d7abf861a9bc3c606257bca55fc22fc3e2a15950f6a8273cf97f157d1c828d23ad97f30313c98532fe2d4a1e9f0673859dc9e0e0c3f046b921943f0e1e1b04139d4ac3e9a7d8d0532855942f0a7d4d0b3755cfe180217ed3b379837c2e820ae90b7487ba42b4e1e970fc0859042cee583f1f36972bc919617b504e685c24171a743f061a9937c3aee097111c78afd49c260b09067982bcc2de60cb30b59826cc2be615cb0639855cc18923309378985adc12a2157d289c87adae87f0977301f875dc887f1e2d3d8f92cf2b07f174d0666875dcc9be09f5301fc578c2b2a3445256f9cf7cb7be1e1b04638209c130654df064956f7e2d360cfb057089ea2e7bf15e32a7c87adc104a16b72bf687d148bbe0c9304be9977e63ba0982a2efc7c242f8e1fc706138289c10360a1b068d85c6c14761f7b0603857ec16b6155913d4820d42d220d312bec85b2295bf16a50adb8a1642f0a3d210b718260c138e081b13569537e12fa16b6b26fc5a942d6e32dd0fa38f484143615650b1d88762c1bf0c010f849997c1a8208110608828448abe7d4306739957c2d4a418f2c44823942e621d9b042d8206c2e360b870be382b1c45021fa6b2afc5fd4831d455f86739a57cb2bf1f7527a55a57e97f6495f8b738b054e9a217470fa38206c14360b870aed9ebbccffa1fa6b32fc30043e125b1f05a0856c43b6217b10bc0829042c9208d70af195e7c2e9a43433bcf827d42b2a3e4504e19fe7c10360b070ba3826342ca60982bfcfc5fb4190e0b8712e085532ef3f1df523a155e7e7cda5caf238f830d43bea2c15284f94a7c3dae097115fa82c2419e60af3065985acc2be60c0b0f458762c10d609eb05cb8cb742e8e1f4704638206c14361e1b05c385f1c2bb6163b0b4d986bcf5de37ed0570827347c51529f8b528573495422e290ab282e5c65ba1f4704638286c3c3615db0b1d85a6c15c20a191bf65427e2d4a341d04e69a32414ca1785062b92b84d97a65c30f6b51c7e97f60ad6bd8fd53bc13c55b1f860085fb48c3e1fe5040a8285410821e41388f8567c3d3e591f204282e7c3c5a6084bc8fc23d4ce89591f8ba683334fe0a0b9eb88fc30d43d3e1df504a79f87e6c0632dd04638786c2d360cfb05709afe28c3f7fef0bda9b07c9e0e7c1f0ba683334169e694f0ea75f07e9e960af50ea75b07e3dea7dd727839422ca915641f840082fb42b021651048c9b8643eba6804a80fc5a942f0a54910b715ffbe3e1216a50bf68578cdcde4c05273793dbcd5de5287160a855f465ba17470fa38206c14360b3b05c385f1c164e15db0b1d9ebbcc3de0c6505e287714192650a50b64587be180217ed36f587d643ffa179105c89b2643e82249d0bce5ebbe180259af0bf65abbefbae5c610fa38286c2ef6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e62f8c8c5fb43ffe68af4b20857fc3c2e16370afb8347c3abe167f047f877fc2fbeda210ba6833343e9a09bf4fb087dd53a22163d045e8335416aa179d05c385e1c3f0e084706238206c14361e1b068d85c6c3e3609c70bdd8756c104e16bb058d9f2641572d621068582c2c3e160cb30b59876cc159e1e8b04758762c3de6a8910b7a9081c167da891860087c242d4a09e30af187ffc16de0cb90bc28568ce0ca0ce305828790c13860cf1040487fc4192616090fa085b2412a61fb10ac88584c16420cc50af4821e3b62317ed71888da84f93217c704138206c3c361f7b0fc38bf93c62317ed04e382f1c10360d1b05c382bec5fc99d118bf68278c3ffe17b50b7a85654167e764f71d08584c12a60acf4c088271c10360b87052385f1cf932179d0bae87a8dbc22420723268c53c17d20b990b0c8786502c235c0ef08c5a9417da1fff05b785e152422ca115508828bca30a1e7306598222c2d560a59054e98facc5920c5d128c6a846180632b4e508c7ffc3f8a1e2513b683264145d92118b8487ffc1a160b0b0b85832cc2d6609b30af98332c18d61e6b0b65821ac2ae61fd50f919253c3c623cb91866831243dfa0ca91bfb660462fda15e36008a97842c361e1b04139f264192609c312e087d8b802308010b8485a9417da15e30fff85e1c3f0e0a1b0f0d85cec104e7c99064991ef413861f65053285e143ec60b6f04119081c144a464d2bf6b3b84118a314f05f48317417321619058c878644a320a2f0f18824c418a20d11041c8fc042b021f7d05549023c1565a5e18b5285fb43ffe96e11b50829942f0a0b6f2103828948c9a57ed67708c53c17d2179d05ccb46842c321e190fe3828bc14360c030b238d7039dc30bed176285c643eba08dd717065b862d4a176505729f2641a6617c70fe38206c143609db051d87dec1a8e0a870b23a6385e9c215d4f170c26e42ff2178b0fc58212c196616b304d9879cc3be617eb18668234be9c30c010bf685e7416fa1ea3393287d043d4209a10ea6829d4147998e1860085fb42c2a1755064a85e7416fa1f41050c85d742e42251904988f2e43c221f591d5267d86180216a50bf6bf28586c20ce53e4c85f1c3f8e0827040d8286c3c361f7b04e382a1c2c361f8724c085654f2e60c950bce87d043d461ea12f4382b8b86c31fff0567830042fda1fff7f308271c178e081b068d87fac2df6080705c382bec930217b50aca9e5cc2c2a1f15064a82cfc106a179d0fa082bd42eba17210b50894643aea3cb940b0c300c145dfe618b5287ffc6d420a650bc282dbd4cc2161b0f0d8209dccc2e261059f799863e2a9e40d330c5655ad42ba61061abe18374c317ed0fff82cfc3e2add413cb99521c3ef6464d040db46845839e2618bf68578c2b2af8610ff58306c1636081b050d85c6c3ef60a8706239e5cc2f3a1ea30fb18270c2e1a4e8706497e187b0c20af52103761868c9ad1a10bf68278c15ea764f4ad08208dc7421613051285e7410020c0105c385e1c3f0e081b050d8786c3ef60c0704fd9e5cc3baa0835061087d042e4216a11d7c855d43efa1dad1bfb8234c19660beb0f3985acc12620ab3200378e8610021709047582bac2dd60cb304d985ecc3ce61eb30bf9878c46e1209313003831232b4317ed04f18578c3ffe1f6304e185e741926178704a98286c2c26172712acad884145dd1a18af185d743d46314f0fb182fa413860b9906498586410061e6d1ae087f4c3c8e1e1b0f9375a86180217ed0be387f1c104e081b050d8786c3ef60a870b0d87e1c930215953cb9830843e82179d0f5087a8c2a9a170d0fb17f2862d4a17ed0fff858f4117a179d05c385e1c3f0e084706238206c14361e1b068d85c6c3bf609c70b1382f6c2f7617270ead8209c2d760b1b3e4c82ae5ac420d0b0b85832cc13660a730475855cc1a960acf6d9082cfc15ea3cb92103828bc16de0d250bc2a78830e4316a5059c8e724915ddb21861a87c542d4a15e30fffb748414ca178505b182dbca90e51ab067a828bc855eb6214090774863ffe8d212a4382dbce0ca9e20c690c278c2bc61fff067ab24843f8a7065043282dbc198a51ab0b09828bc12a6fb411f4e724862bc61fff4f1082dbca3560a2f2157b7884154681218649875f4195a0bb4ef10f38842bc59e218af18568cdf4ace2186718270c1926b62185018b233ac4316a50fff9193410b20b6f0b0c85e14e0ca5544ed10c20042d4a0bed0bf687ffca2d23e6d2e5782b3cb2bef0210b1e822f4c7d60c592326821642f3a0a2f05f4877a416de16190bc38211c153a178506928286c1a361f190bdd85aec2b020ab90459824141966702af810c5a943ffe9dc104b28339415ca7c99069985f1c3f8e0827040d8286c3c361f7b0b638271c2e76161b0fc392fec167e09cd060085fb43ffe4f4b067a8f8a449e216d50f8a82254137e1f410bce87f0d968216a104d082b8c145e0bdd041c677062d4a1fff05e893d2c15ea0cf5059fa2d04137e097115fa82c2419e60af30b79832cc2d6609b30459829cc2be60c0b0f4587ecc3b16086b04f5855cd96820a2f049ca3b0416de178506928273545818ec1840085c2595821ea5046283314189234cd0b789f4642fa20a510ac0877a4c1c60bc0e560c5c2413c61fff2f6c8df54fbd20a25355768b062fdaccc10be38209c10361e1b04e387e1cc92216e2e660c5fb4c35ebf41044abe304a03e179d04e38268c1932647cfc60c2e1c3f0e0c47040d8786c2e3609db051d85b1c138e1d5b058d828643dc642af0fac875f43f85bf418af1aed04170e081b064d828ec3ef609c70b6a82f542dc60b95057085a8ce4cafb418ebe8324b7683501f05e38346c15f624f10b6a72d07688263eac5a0c57343e2aa3410b5282994be05e34186598572b468316a50fff97c0c2f0a0b6f6ea0c7c242fda1fff28d5828bcf2e615950fbd823ec10360a1b04ad8201c170e17c7059382fedc282d1410b648574412da0b75060185e73a2830aad0bc882ed3c28317ed0af1875f41926179d05518200c5919) (ReplayFast.packedGroup 6 0x837040e87874135e1d6f3fa18f9b43c726e613eb0822cc906216bee8f8c2f443c72d351213f87e5c189e7f433a68b32c42afa1747144e8206c148e7a82fb78c5cfc127e0caf0f1ca480415da4b44e378e23c5c9e2caf10b9f824fc147e0caf06669a6f395e30bed04f1877d48e86ecf10ec187e0c175e15bf04b882c24de521e390ad29a573d9e30bed0f1ca83c4103a1e1d04d7875bc4b3a5450f278c20042e121de1063387b9c199a0971058485bcc13661e3910e6623c71ee2d0f17bb882b9ba1e3e0f17bb8824fbc1e31e396078683c63c72ef70e078fbdc4195e1e6f4900b7dc6134a15a52bf67bdc63bea474369a893d2b1ee3173f7bb8c77d4cb85b77185f68278c186aeb710ec185e0c3f060b17069b83075e7220baef5b8eb5c5dae28571057a9133d86e20a670fcb826bd0e62694ee1b8f75c4182e083719628233bbae31e394398a5203dae30be770386b5c6181a85710b578db1412e20b090b79826cc1156288d33e4615c61002170948b88778418ce1ee704b883334161216f30f1c82bd475419171ef3882abc135e1e2d06668afd4781a232eef38f39c413ce1ed7196282d3b9ce30bed0f16ba9c4103a1e1d0eb7833346f9e09710584833cc196608b30f1c9b983d4e30af55538c3334781a4b3cc538ddc0da662ec710af082a9c12ce0be7060b82c5c2dceab31057a82615a161ec71c638832c4658a1d96c638c278d20e21fe304098304c122e0d370b9fbb944130a1e390fb082bd413ea7fc50adf833343c5a2bf56928877b320e3c0717038c775c658a174ee038c26150f620ca70f2b820dc15ae1f61057ab5ec39f63081b050d85d1c3f8e3fccebd8d9a3c86861ed715fa878b59e6187b185f68278ddca27d974ed887af42b7a093f0f1c87d8415ea09f52f8196b042c2a16bf06668ae84134a15a529a8676c618021e390fb0b86c415ce89b10fba98e44a0a215952f81830843e8209a13fe2828fc199a3c0d44a8a8544195d89b1a82a828fd636309f53fe2746c63ee208192fa1786c610021709057ab1ac43bc20be10518879cc3ae60cb30ed9823ac195628f15358878b4199a1decd358d4cbc3dcdc6b1e258a1cc48a9e8951615882abb356308b704cb82e3c2e1e168f06878263d05620c8517788a2d585633975292860ac62d4a1da76a58a52c46de20c8f0efab32c62fda0bfd0afe96af42f39d4b1e598a52c6186a2ef10acba22c389630ccd389e9de850e62d8b18f16833343bda713d33ee9ef2b116380b1057ab02c5a1630bd143989ea3c831e7d42e058c59844bf180b1c79882a3c3c5a428f184688fd457eacf319e06877b31e6316a54b9882395f2a2e730cb98fb945ce63308d21479153d0e630c330519826942b4a17a52a3296d735663166113d472cc62d4a36f10acba4cc54661d3318efa9a32326630c8f0abe8283b466316a5064185d1c3e8e08c7040d8286c3c361feb040382e1c148e17c70f638789c19f61dc71f50855943f0a0c8f05d3877d4eb05e931c6e8ac0c42e9acad10fab8235c2d4af231064287e143fbe169f04738223c13dec630cf18c5fb42bc61ea305518bc531c6315e30ba38231c10361e1b0be38771c7919c6318f1c829dc3bbe1eef04ef822bc3ec2948104d285694ea0df23184f7820fc2bbe088f067387b7c3fbe169f053b8777c3dde09df047387d34130ab4310fb09f633686317c704138206c3c3609c70fc3921946d41f83185c387e1c188e081b0f0d85c6c3b361d5b058d95ef36063a0310447740c62c725184c818c2a54152209b4d018c777c3dde15df053ba2f4413de169f06738277c11ce1f570fefb2b443ec21e3904c293c1ce79209310f18855443ca26a250659833cc4b3a3654c5e8c7dd413de0ce7046b8239c3eae169f041f8277c3fbecad1057a878e42dbe09850fb097e6b1ba3083f4568858f490ca1f870f0d8209c3dde1fdf0aef87d5c11ce1ddf64e8878e4111dc9d184478333413bec1d1064285a7c14ee1f613855707462d3e09ef046b8339c14eecad14d68ac344504afad104d285694174a54653ec693c1c175a68bd59687eb46f8fa1e3128beaab4335a30cf50fb0aab46130a4f06e568ded742d498ad18b529ed75a5a1b2d1a54382003a5a309df6a6887f7c2d3e09ef0673829dc3bbe1eef047387d5c111e09850fb0878e419ea4f06ea68c7f7c199a1f5704738777dd1a2169f04f787bbcd97a90d0f468c7bbd61a2169f0447829dc4f31b0d18f59950a4f37990d184008223c19ce0a770f1cbdd44134a15a505d28a3c45bb254654da893c1beea379bd3e3e878c41262c7512b0185b7b8ea31e2d1b84834443bda531928a766d463c6216eb0f2885ecc2b0217f339146cd4658b21f8ee9a8c2e95a4a19351b1488f8a410360afb16b4b0943faa309cd5ea8c578c2daa1f7b067d82bec10361e1b068d85f1c118e0bc722c879546dcfa0abed2a8c2e34aefa669305df7e5462fda17f52fbf9130486fe90510f4172546ee0627a8c4a8c7ae500a1f1518bf68f9055601d151840d833c417761704d0a8c5fb472ea3ea10bce8271c3d4615fd15f27b9462fea6b44d728cb8a418021f151b458a6542b19d6518eea82f54172a2908d328c30042bc61feb040385f1c3e820c9305ca9706354a316a50fff857dc2e660c0ed928c77d4c691d2518619828cc134a15a5338170946170e17c735487f146902e17ecde28c32f42ceddc518b7a82cfb38a31f47050d9da1c199dcc51862c8a63410b1f4518b5287ffd00a209e50bb382d5c18ee0aef0fcf8597c2abe175f3ea585d34544a169f0b99832f4ef3ea050c828c5e743d464f2ed028c5a945d42788ec028c5a9417da09e30fffbc6442b061d8305c185e0c3f060b17069b85fdc3e3e1f5f0abf82bfc183a09ff6cc8be64417fe17330fef82735e723cd910adf8333412e20b09057985acc3b161f4b0fe5829e41a1a090d0ef4894fb9b2309f572c887c55ab21b591bf8585a93ab2316cf3d8485a93cb2316a53cb997c0c3eca7dd6fcc8c2b345b5a279cecc8c58f43fbe0cbd05ff82b345b5a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd110b9082ca47e019a698f5c87a15a4d1aa6984d2856942f4a2dd913cc95fb3a4d31e390400bb1a5bb5209a50ad282bb4a8ca2dd91b2cb3143d8d3dda963d48b16398d30b1b133085c6c188efc50ea34e8ea567521f750b5287ffd9f526e870ec782615e7521e39057a82cfd3f521dc3304187b15f8a20b87040d8271c2c4e0ce33ff4a78c3bf5315e9062c67ea63ffe1daf25a2bc6439f5316a50fff832143f0a1d8f0ed7972bc51e2c7a98f1ca01430f530b870fc38311c10361e1b0b8d8766c3ab60b1b43907cea63ffe0aced9d4c7ffc3b1e93a984c2878e4df85a3a98fff87d843b1d83a98fff826fc199a9da8eed4c7d8458b19da98b5287ffd4b520c850fc28763c3b5e1f611e06878e512a1a5a98fffb8aa5b3521d8efcd4c25c43d0a0b08ecd4c26143ffe17df60d487d843c723c0d44a89bf0c3b5e1f751cbaa4d438353163d7e2882e1c2f0e1f8704238206c14361e1b068d87aec138e0a87041385aec1a0e080d0b5287ffc3ec21e391e068df3d12a20c590ed782b3c2bd21ec50acab02a3c55316a50fff859855e52163d0bef8b165f8a21d5504c282e1c2f0e1f8704238f0346f9e081b050d8786c1a361ebb04e382a1c104e16bb0683820343c728951062c876bc159e15e90f62b02a77e5215630ad18c9537e5315e30671879342b8678e4d794c7ffc3b1e1fff04c28f0342fbe0bd10fff878e5e492895137e182cfc3b5e1f751cba830042fda5f030aca8fa84112a09c70bce8864410361ea30f508781c190e080d0aa67b4a6180216a50bf685ccd645209e50ff28205416ce1d57043b833bc2dde085f062f8797c12be1f5f046f821043c82fa295514a84a413ea1e9ed094c7c3c2d4ac6295314832143f0a1f2f0f4f827342daa0cfb0f0d8231c1306ea4924fe8567b4c53fd510f4f718a6197a1e9ec314ce234140dfa298fba87a7c197a16a56514aa8a62e72094ee514c2bd4129e7e1f0acf6c8a62d4a17ed0af1a97242d3a16bd0ede82ef42f7a1fbd0f898205c142e1fd7061b82bdc143e165f0fdf82bfc1226a8290fb2855943f0a0bdf065ea71441905a829c414832f417bd8829d8148273417bdb0298b528bd64190617470fa38231c10360a1b0f0d87fac100e0bfb0f63833ec3b8ee5c90b30a0f2417becbc90ac7834fc130a1e394398b12c512a21ebf3947856bb97931df50ac7826143c726fc30667833350602728f0f5f60f26180216a50fba82bd417be0d3f0667a0c043d8a1eb919ab8839c12aa72e8f2e4c9ea417bda5c98f848578dd2620cbd686487734105a0a2d04498779c2fce15d705eb85ddc3fde1f9f043f855fc3afef8c94f64827d5dd919ec9b24185a93dd93e5510666bdb243ec21e8efb64c30042d4a5bbd716487a3c130a1e3944a8bc9243e9e1eaf0f1f87b142afa32dd1b2b8839c2e8e09550b5089223c59316a50f47826143c728951792487d3c3d5e1e3f0f62b8d242afac8491b2b85d1c3caa081b040382e1c78820974fc64c5a94190a17850fc287a3c2ade1eaf0f1c87d85bee28950e864c5fb42bc6ac490ac18210c18860a43068b85c5c126e0b3705fb85c7c2ebe097f067fb5925869216a5057a87cfd16920c850fc285e3c2f5e1e390fb092d1512a18b4984718771c3c3608c70f67b8d262d4a1739196e70d2732921f3f04e687d8c138e15c705e38206c14360d1b0ff585c1c15f6aa490edfac344d97a77a11f8885e3c3c72797ccca4c5a94cfba713d5f2487d8c11c615cd064287e143b7e178f0bd7878b44f32aa70df24c5a943b8e1e1b04639de85a062162f0f67824e46171d6498ba687d8c138e0bc7040d8346c190e0afb0666b29243b7dea498fb0b75c354931df557287292613ea0bd173007c92615eae3a1213999f7451e2c7510498709262d4a157d0f6287d6443b246c921577b126be1e77a0d624c578c171a09cd43c4831143cce15670b2b8255c176e0aef040f8587c3e3e0d13442487d84161dc849b2688cb7310930b0f04c2878e42d4a164f0b9cb7e25ef1217f528288e72592a1df898b5285e143f0a0c6f0597b7dc5e321f7899e6e8cb743bde0af54398b62c5636217eec3c4c5a953562b709061c859943eca1739069c87ce4ee06ea890fba89ea42cc247830ecbb0624156e1fa7057a85d3c10020bed04c2b16242bca1de505f285f9416ae0a5f4a4471626172e16cf0467830043a9e15953bcf97c0ccb86089505a788644781a09a144a8a8544189dc189840085c243bc20be10bf082c043d12086706188261415ea1e730ab982b9c196609b33bcf87dcc151616f306848ea0417e1ea898fd382e5cfb2eab310ecb85e9d45120c350ba7b22234513174f04c2918a5d9121df726549de7c3cedec89840082fb5b11215e50ef282f942fca948985af834043e020a1d068e8267cef3e7a4aec44c5b3c3a9e1df523a19bf0b91130985055b918a42d9e1e4f6258a1cc4169e266144a88da84189e09c71cba8206c2df60807041a827d5e2a1b709840082fb5ea120981047485a9c134e0c970b4b876dc16ee0cf70efb85874130aad092c578aa543ec24ca91efb9de7c199a0cb30f3b855dc11d628f122a76b4263eeaf009057a879dbea13d9090eb38555c16ae08ef04c2b02c43c727d4b3bcf9123bb21308010b8485a9514e20c85053285e143f0af809065882ac42d621eb10ac48762417120aa70beb878dc3c0217010b448215d10120cd760588765c2c120cf3057985bcc3de60cb30b59826cc3b660a730bc58232c2d560c6b0475877ac2c161d8b0fa585b2c2cd61573045587c2c473228f1057a878e412621e3105a898894199a16d71f5a940bbf013c0b13ecbaddc500120be70eeb858fd10131df57804dfd2564a27f430600856548eae0c212ea16002610021709637887dd597e21de105f082c043d120c67057391d0c3c720c310f39855cccb860cb304d987b9c3ee616f304b88ee4397e30bed04f1bdbc4fe92b25123a1a37c43b061f830ff182ebd1ee215bf04b89bca43c7215a57a28637c618021f0972f8820441422495ef2f8c2fb5a3e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe3398fff832dc3b1eed290fc77f4e610c60acd05e8b1f659a72a1d9065b734e7ea72a1d90acb7d4e62d4ad939069ca8764611a160f0ab497c3ccfba77a16818764e63b0a0969471cb24e352730af56258724e7d892b13950ec82c3b6273ee3905ef82bd4be1e502b04fa85654cfba163d3de590aa4a251ee39e71ca87658471ce39d0ec82e9b1c731f090af1820b4185a0a2d0aef82bd4be1e77a12ce1858e5896270b70684820bc157e09f50aca833c43ffa16cd04a6a18a412e9c23986008278c611a178f0f878223c986e67dd1a169c4f4ef42c4b10b1e827d4940a7bcb0547877b5dfb215ed22c29bc3c2d9a5bf90b1685cb4cc5622e11080970cc3aa617c70b908598c10361f410f2182c1c5519efd984f1877b42bda458505968ab3445c20cb30ea9829aca079c7d98fffa87643b1dfbd99c168278b77b30b09068487ec419e238ff0ac672f669e6e2799045987acc17660cb304d985ecc2ad60aeb0ad5952250bb1ddd9dcec9498b3bb387a91540ad6435bb309e305f985fcc136617b3654c944158a3216eb181671766188e2a80c2ecc798cbe6e0962dcecfe0c45501d9d98f319583c12c5e9d9a84782fb353b30bf30bf9826cc2f6609ab2882b2a642dd6560ed0ecc55a5b931c1d9acb18c2bc55020b8706238206c2e361d9b058d9b2fb1db325f904fa8bf35c7d208c6cb6cfb4a43dfde6d9af878a0934db3ed29044b71b667bca16a4c36cca0949605fad9f69485ffb75b30c0f5528b77a578a29e18d56ce2b65343294d8c56cc5a941066163304d285694174a17a506078b7642cee0cbd7a6ca78642f0a1f850adbaa9a4136df4d98ae6875dc4f324d94ca6cc5a95453209650bb28339554a221010ac285f1c3f8e081b050d87aec2e7617bb4aacb7d64d2f2575521fc87adce20a1e43624c77d6617dabb590411834142b6e16230491b2565f2b2ce59054e8250cf3f2096313a689e6376b31709468ca2a65953209b305f982b2c13961e2b0af59e0a411eade990beaaf6643dda0bad0636831259f320cb30ab58598c3c860b430ebc826db2ab30a390b5b87adcd1721e03341c7e5662d5615ab065985ecc176627992ff472566a9121e3d0b5587aac2b560cb30b5985ecc19e6096b05d989e64c01e0d09045185bc510b1ce59c92ca196417da945913cc95224d15e42d93cfc82a730cb308b30f599818c196609b30f25828ac2e560bf305759e0a411ea6868c92cff164196608b331dc89e64f3f1fc5984f18342c2e56156b0f768754c2c260aeb04d987acc4f324b02ca2cc278c2d5609ab33a5832cc136608f5051585cac17e60aeb434c898db10b317092a44878f43d5609ab0ad585acc136617b304b582fcc176608a3062489e64d889cf99840082fb411661f730b5589e64a91268af0f31875ac2ed61f6b3f5585acc3b6617b30b0587c2c13e60b09068482fc419421f9911d68250c3cba2b08deccc200417da09e30fb687a4c2b2616630ab5875ac2ed61f6b065985acc3b6617b3045985aac2ee61dab0f85827cc4f3254893e3482c243d822e5d04e082d743f320a9d0b6e8277418e9de9984f18584c10da1eed434c952243cc6156b0fb5832cc2f6608b304f9aaa630d3316ab0ad5832cc2f660cf305d9aaa664f325bd8e54cc26adca318a99847582bac196609b30ab5826ad4a31a2998bda859ddd932158534bcb726615ea5f0f6e8c7b266181e0cbd04c2a52653c3215cd420c875db293316a50fc2a47a4136dc49984f189e642ec208b3055987acc17666063065985acc136617b305b9833cc14160d0b0b95855ac12d60aeb0ad5952243cc608232f9bb0c64ac1e09b70adbaec642c2608a304a1834643fd21798dd8cc5c2413c61d53368087bb43e8a17c90ebc875c43d76d151048478c663ffeed190bef70c6617daad1904f17f4663ffe99190b0b774663c7228252e417b467da520c3ed68cc248c2c465a0ec68cc5cac11560cb304d985aadca330b6b528cd52243cc5c51985f6826acdb465104dc8cc769c2b0ae918cc8cfb4a43e2de9198f1c858c43ce615730eb9832cc13661db30b55823ac16d65105065595225bc3365170f316786610c6ba19670c6b8664f32799ae70cc30042fda1569769485d0415d21ee90ad387e042cee9019750c6e8662ad2ed294d0cc27d42cedea198b5285addf832157d71a49977c3e8e1ec505e28286d1c621ec70fe17f0662bc615951a22af5443d2a0b7b0bbd8206c143617c70fa38571c19260983062987b8b083316a50fb0878e4781a48cb44a8bc9242d6e09b704bb87b142afa65dec80cc7b3580321569769470066180217ed0fb482ba413d21ea7054b85edc18ee1f770b7b85fdc2ad2bc510b528f4848d720cb70b5bb0fa4136e16850b3bb8d2412ee1e390fb0bc644968a0aed752478fa63c360cfb13d470fa62d4a1dc3394787b148489dde98b52832142f0a1f85065b856dda3d209b6daf4c5a943ffeed290b0b828dc13ee155f0eafb51a43e9aa1e9064285e143f0a1d8f05b7876bda3d3aa6948f4c78e43ec2f190d0f4f0da467c236a120418271c2b8e081b050d8256c11760bbb064382e1c2f8e1f5b04dd87ffc2fbeece90ed787a15c5d216610ec7878e5e3220aed439882cfda5d31f150b7a9e5cbc5d31fff19d487dd43b1e1e390fb0a74450e62dc50f674c7ffc3b860acf060087c242d4a1ec568d887d043f2ae7694074a43a42d720b790bb885b242fe21d4d0aa687c354ed209a16d88643a62fda08094db485a642f3980e98f8485a942fda1e655bb485b2410520b790b5c9545c2f39b7698f8485fc43b521d4cf3b4c97042fd9a7698f84a6da42d720b790bb8825b42d919b698f8485a942bc67929059285c942d920c930b569aa34ecae38ace1b4c58f53ad22c58feb4c22ec17760ab90b82675a62d4a1fff4d34876bc3f0a1dc30f1c8261418021f090b5287ffdbb5217df0567bf14598d21ec505c387e1c108e081b0f0d8346c3d7609c70b138756c2d760ce30ad1a78c42d727fe90ebc9ed64167e15e9040c85dc415ea21250fa085b241622) (ReplayFast.packedGroup 6 0xa5f8f1a2c22cc3d6615b30659826cc3b6617cb057582f2d8571ad458b118243d1a8b0a0f0b52855f43d8a223d0ba38839c10360a4734297e5161636cab90b8db1763328b91455b3c8339c111e6063067a878e4504a4f06c8a2e29142c7aea45673c82fb54c8a77a10418822cc3d660bb326dc832cc136617b30ab582bac2b569b78d322cb33c459e1e6304b189d3c1a8608c3216c7a916c0c61e3914129fe6b148b0c010f8485fb5c4f2f4450608858441592e0791c7885fb42f3ac5f90afe879f43aea3149111e7d117a88ab445d4c287a3ba88b2c15655ca2a1418020bed0bf6b7a15530a0cf5703cbf614e9a21747040d8291c171a159504ea85854112a179d0fa085d742bfa68530b908243d970a08b30f59856cc17660cb304d9876cc2f6617cb0ab582bac179615ab34598cc25f9720a9ce5c2c2004ef42158113a7879c42e860b092b94833cdc6823308fec2c30042d4a17ed04b282ccc420217c70fe38206c143617470b9d8565413aa08950bce8d84c3e82223d124e855f5fe09a985b031ab765e30989858abe8d6cbe30b279916678a7d419e60cb30b55823aca912fbd9116789d3bbd0b0c010f8485a942b620bb10acb9818d5bb2cbd913cc87e5c599e29f5067982e5c196634170f6285aac16f25489348c62a162d4a0ce5053285595de0abc850acb9818c4f321e3938296f216180217ed0bdab81e4e9a217470fa38206c143617db059d8201c2f8e0b270f1385654555209d5044a85e743e8215fd124e87965fe0a765132efb04142d6a1e790f299fedbfe0b333905079818c504a68a2f782f8415c0f23e291578830042bc608950f2a87d05f20a1e83418282e1c2f0e08472d5e8206c14360d1b0f698774c10f60a87068382114101a080905a660c162fda179d137882f743fba17c70fe38209c10360a1b0f0d821ec2f760abb042282ae410120884fc82c5fb42e8e08c7040d8786c170e0c7b0bce821142d3208090fd18ec73c20b159765ec87e5b820b0ab51e3d604163e1215e35bfc87f34105a0c2d051685f9c17ae0949055f8577c3e2a17ed0b66a8815e40a39c9181887fac1636081b0b8d87dec188e3b14f902ef015b5720bfb050d823ecabfda205c602af01459d2157d19a96f01655020b870fa78206c2afa1dfb0f5a6301618029805154082e1c188e081b0b8d87dec3bf60b1b0f6aa40c4af019805860085a9459e216cd0fbd823ecc9a25405040d8286c3fd60c8705c382fed20621f410fca887a4129a70510ed085b943e61b7f9e4fc82e9c111e0a8f0f8abcbe48ae62a810f9e9845c170e1f87040d8786c13b60a3b0b13820ec104e7cbf050768fe62d4a1e6304b18208c3c86f5f90f3e96ba42c0677f306528e583ebf320ad06569bf749c7a2a8d0fc8697e666ae1e0ee2fcc5fb5c0f236130bce876543aeae9f98403b3ec4180dc9f9f8fca4be5ccf1f1f9960ab07e419ce1e39477cbdbe49e0dc1f98bdab3be4aefa1ed70f1c87d8484ce8d795b7c73be6aefa09e6c77cc33d5ccf1f6f9c6bc8a0936df317090b52b2f641a120b09055782d3c2afa1ec5146582e1412de755d36229429b15f3ed2905df7cbe63e2ab2f9fadca29e4550192f98b1e833d545f31e3946bc8a09484cebcf9b47d93fa3b9f3170904f1829142c8a16670edbae2e569f31d850687878e470d270c9382489a943c95f8f9f69487cdb71f317ed0ecebeb6331f3157d19ab7a3e6180217ed057485ba43dd209e90ffbb51e321f3a9d977bc952242d5615ab065985ecc19e60bb3570c7bde79ef22799250773de611661eb305d9832cc136617b30ab582bac2b56d9d8c3bcc2bd419ea1f4f61bc8bbc336f3fbd9054e7ade617da1fff054e8b4d41679f379847585bac196617b3067985fccf335c3798ac2a35e4504a154f0ea787b3d8db260b90b1e9128b1af3170905f68278c11660ab30f5982eccc0c60cb30b59826cc2f661e4b0b95829ac2ad60d2b0575856aca9124db904b18798c153a560f2f9b8308cb5521ec2cf3cf8ae410c6e679673cc5e3d4cf2b0b906476d9e74cf21d8564dc8563bccf3158564dc699e63b0afa79433cf26e45de1fa79ca3cb26e5d572088f05478aa043e2a8a79e93c82e1be4f315950b6687b53a4f3081b0b668f7e3c4f30c010bf6bbae528f21f69057485ba43dd209e9054b87edc18ee1f77047bb51e755b20cb6ca3cc30042fda9fb904f287f94102a08770b778217c18be8879585c8567b10f31ef50f4f827543ef6e6b9067d781e6170e1f87040d8786c2e8e082710809d3433f73b7b90b2b82edc15de081f64dc82c3b6f7387b90ee68575c2eee1f9f64dc87a3b0f73dbb904ef85a7d2b71dbb9dadcbf6e416ee168f33e485cac11560cb304d985aac2e160b6b0fb08ea54e6b9fdb98400a76e42d02c5b8cedce7ae51b72157764dc82a3b1b7385b9755c7d6e6582a2cf0dadcc555dab737e570b87656e63eae0a7764dc8223b8b73760f04cb616e610020bed0474833a4116e1f61231e9b95b93731e395a5cb746411661eb305d9832cc136617b30b9582bac2b565489515c67ae62d9a8ed8f75cc20042e120c8105408778417c21f89748c8769bcd73081b0f0d85f1c118e21010f7a9fb63b573667d0f5a66ae761721e3ef55cde6f4d97a8ab8e55ccc83564a18ab9bbd08a7d457ea68bd10a4877b3c573ed2904e768ae7bc320962e15cff2e41a463308fe5cc2fb413c6e9d90ba1831742c4629410b06632e6a116611760ec6d2e62ad626a5207e652e62ad27156f25cc7614130ae338e25cfb4a4153d84b9f69485cdbf173e6d979246e2e63ffeef38ec5cfb4a419bd98b98fff87da413eeed290407622e6c6621708f85cc5ce4156db0b9e05c82e358e7209970ac29d83b817308010b848778417c2b918ef9cf77646062b590f79cc5edc123eed29064f63ce618021fff04a0a9b643c2d9739f69482dfbce73ed2905ff69ce7da5216fee39cc58cdfa7187398bfaa7764139dbb398ed78770d3c620ae2f59cc23dc2cfecb39f69485dfb16731dff699c82734dd0dd339c1d4830356bd1))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33a90b6a82034184221914f188b013dd2bd6950fdb831dc11ee16f7734aabc53ad2bc4b9659ca9a53cd2b1ef57d4a69a57c63209f57d4a61a563d4efd18fd4af3c55012aa7394b6cbf465da52d8b97c7c82b7c3f1ee295458a822fbc52b16a5718c94b0c3c72dc95208ba7253b92bec954e4acb055f229ec958b52858f43e7a2a8105c387e1c10361e1b051d879ec1076889505b287d84139e37cf0abe83164a40e289cc44ac5a943ec2895104e78df3c3f5e1ec56fd4931d3012b1ea7063b85bdc3dee16a5235cba3e35e2ba93904bb73c562d4a1f65538a87a9c18ee16f70f7bba3e34e2ba7394b6cbf465da52d8b97c7c82b7de62a08bf0fc7a2c563c72f8b8f98af94542c7aa3150fd7a47a566a1a3158b5282e143f1e1f6f061f87cf43c721f611be782164139e1e190abe878bc3ffa348ef28acb0543f1e0c3f0f1cbe4563ec2a550dc8ac2fb413c61fff0431b6c94163a16bd04de87f9c182e08370b7b8587c3cbe087f0fbfa52e4127e16a504c79e8a5a8cac7650b308df3c57ea2ccf0eef9ee5df28a1df5465c833d43c72f465160ab81e4dc0ae9f95bf2826bc118609717cd48598c119e0cf3057985bcc1046157d065985acc136608b30f458762c1a96f8150fa28219418f21ef9065c7e05610020c0177f29d3442e8e1f47040d8286c2c7672650fa085c8413421ea10ac0bf5a43bd21d6f053c857e41731efe58bf6884042f8e081b0ba38a8f36fcb0c010b5287ae5cbca1765108085f1c3f8e081b050d87aec2e8e16c70b23bb7943e820b9504d085a84588215fd5e628c3fc447a0b75065a831348eadede586008225471ae1fc14c7c823e4709a15951bbb79796180274d10ba387d1c198e081b050d8346c11760a470be382c9c14b609bb0f638789c3af69ae50b318208d8dcab6e50ec08225471ae1fc1047c8e1342b2ad9a4db72c30043e820b9504d08c3fc5881c6e58b528578c2b8a0c9305fe9246335cb0c010b528578c3c868ce50ae282714192646bd05fe9246413a6dce50fa085a854ca1dce58bf68225471ae177918ca85ae319cb0c010b52aa3943ccaf8e50fa08225471ae1fc1047c7e39618020b950b508233c2afa3c46d472c30043e1216a50af187b956eca16b905bc875e43c4208f10fa0829243c520b950b508d304cc960b750be98324b6ecb16a50af185c9419261e7d286c71d963bbe0c010b5285fb4f72ef9450efa833d43c721f6171928df3c57ea2ccf7a328b055c0f2fa2505c685654661209d50b0a82254e346179d0fa0857f42e42826504d7b79942eca0b33108085f1c3f8e0827040d8286c3c3609db0f5d85d1c2d8e1647055d888f42f8668530abe85ae4591dde658b529d3442e8e1f47040d8286c11760a470aed826ecd0a61d6f0b5ca29943c869e256952831943cca1d7944c28306314cb08010b3195ca410461581051e858641532bb24c132c230c12e2f9a93d9482e342b2a330904ea858541a19f465b08b8c2bdd349d4658b528239419ca0a650ab2830043bbe7b977ca2877d4615e8cb9067a878e43ec2e3251be78afd4599e8ea574d29d345c0f217470fa38231dd3f2081b050d8786c19b61e0706438291c2f8e0b270b1d8789c18f6080d56d28598c1046a3a504228233c2afa72650fa0826843d423b1cd1d2c3004555215956cd2826843d4216a111eb855335b4b1e430461826bc18021f090af18aaa42b2ad9a50b508e75cdab25f59064976696432220e728097a6962c7a2a8104b183164170e1f870461a78942bd2081b0f0d826bc8b465fe9051d820ec19660a7361248233b1d4b16a54c528230d3c4a09af05c2875bda54a163d0f9e8aa04fd7a1e630bc387ff410460a1b32b485c9c83b1d2a58400830042fda74d13eebb81e42e8e081b059d82e342b2a330904ea85854112a71a30bce87d042bfa1721124e85604185e1e7117b69898b314b0801060085fb412c616630b1e8208ce9a27dd7703c85d1c10360b3b052382e342b2a330904ea982a42c2a08952b9485e743e8215fd0b90828f4493a15810b0caec965c9e0c2eed92e94943eeacb2538fb8769b964bd52554c282c3c196e1fff66928763bc64b15cb0ee582f2c196609b30ed9833cc17e615b33bd08a7d39a4b158f177882bd5db8a0c8eea92c7ffd0a4995258b5287ce5be71a5258fffbe4950a4b60b70aaf7e497b24a1da7755c76496e3eea984cc92c5bbc2b3e1ef55d12724970ef29e78c492c5fb43ffe1d9d0ac18345c17ee175f067f857fdf5b2a9850bc77789617a2cd38cf12c22cc3d660cb304d9833cc17e60b092c42828343dd9e6258b66878e484ce15955dec7e897aca20c00dd12c200417daedc504c0823a419d209a70b4b821dc2eee1d85053ba32e5f28ac8256a12858f4116e2a8105c38206c3ef61f6124de87c55e4f1d425960a822dc552a6e570fb08342c3e160cb30ed9857cc3de62cf157e2720962cc208b7154a8ce9c1a161f0b0659876cc2be61ef30bb5a3f142c7a2c156974abf162aee88b9302963f16937a1f1532b987cf4550261170eaa82b54170e17870fc38206c14361e1b0f4d8276c14761f7b0efd82c1c2e8e16270acd8301c2e4e083b04fd8209cf97ea3f8f6e2f37143b0ad5b8e6e2c30042fdaeac50ff2830543ece1757062f821043c8217b50f4f876154d8a16610f87b2f656d8a1f2f04a78326c1536169b4c7c855f410360a1b0f0d858f42f8e0bfb0463a99143d6a67d910566db1797b20ae10f979b064129da6c5fd629afe46df29ac4fd62c58f43e1eea45517c66b16cbfa6bf8f562c7615020a0c0d4ca285985688a82c506738223c2f6a1e39278360b17b98aa98505d36f3162bfa7b02ee62fb315530a1596f662e32e54c8a163d0bf6b81e5530a2ccf15faa1315d3b2228975bc6131617da17ed046e8318dd6f20a5d062e85e742bfa1d9577a2be6a412e2722b067982bcc196616b30f458762c19720a78f7a2c783d5a8adb4504f197cc5e6f27b310b0982bcc125a16b30f7687f2c2f1a160ceda2c30051a8a090f71a2b2e142e4221910507830842afa) (ReplayFast.packedGroup 6 0xc870be3875343cda0c930ebe8fb7412ca0ce50b7299f9bb81b08010b84a2355a06a1633654ca346413660bf306a582cacabd208650ae483124d48a16f1057887b04198260a6e406c5a942fda15e3681a8218c2c669575793c87dec11f6081b050d8321c170e17c7059385c1cc92e41870649822956c421da30bce69fd6100288d5681a858ccb4725489049e878f42d561eab04d5894bc196616b304d98282c2e560d2b05f9957a44eaa5445050087b0419827c453053637d7a06a163363ec6d7d7a06a08630b19a48d50bea0c356f12617d7a3ea1f090b528578c3c72b1f506a2877bc2c9e1739519a6c7d70eeabcf4e8fac7c242d4a957506648285c2dce2b59541a6fbd619ce1fff477abbbd63f6e08f741ba857db1deb088f0fff85f7da06a16330f1ca3be43ec209ef05efa1dd49e0ddaf58bf68578d11aa084306218290c3b7ed3b50f9f820fc3e2a178f681a858cc3ec2e624de7af40d5d1ea0acd446ab40d42c66957569daa93d56ff2d8f50fba9d65b49eb88d54aba85b7c15aebe75051f763d72aeaa83504477a3d62fda15e3446ab40d43b7a1ebf056682f7c2b1e16a5446ab40d42c66cbd93acb87d851df2a1d90667856bc3eea426746bc834fc3d8a1f155a9a8d95b0eeb16a5681a830e415ca16650b9c834e43b0a0ccf681a82b35a06a16334abaa19e43eea8778c1bac30042d4a17ed681a82ba42dd21ee904f487bdc3fee0acd235cb51e32aeb17ed0fff82794173a0b670eab821dc19de085f0f2f8257c3abe1f5f046f855a42d4aaa29681a8218c2c660acd69daa64937cebd675052b823bc183e0b1f0ab4b48d5a06a16336e7c759d62d4a0bed5d3a85c743fce17d73d14a0ed374eb16a5793a8579c13ae0b7748da85ce42e9df2758b5282fb504ea089d048b878dc915291b4c13ac2005a06a87b5463aa91d43d0209690ec2aced318ebd03504b4876143b4ed03504319c7db48eb16a5681a8218d236a0c390572859942e720d390ec2855a4c16ed0350566b40d42c6653c353dab2494186a1661433c833d45de2d0350431aded42c7a7ea2dbdae2355a06a16332d1c8213b4f6b1f750efaa14d30f6bd035043185a9c192e262504b487615a06a08630b19b7e53676b93b504cb74ed6186af134c9daf48d5a06a08630b199d83b076b0bed04f1b40d410c6163348da82c741426161f4a5c824fc3e2a1df5597c995cc55021f3d308b82e1c3f0e081b0f0d8276c14761627041d8209cf97e08cec8daf40d57d6a15690ec2b40d410c660b6df5ac5c2413c6d0350b19b2ad4179a17cd0f3f855a4159a1eed0b95822ac196609b3045985aac2e160b6b681a858cd54a9cab585f68278dce6a1d8305c187c7d316a173f0ab4b92e415ea0b8f681a858cc159a279d0ab582dac3ed60cb304d985ecc116615f30455827cc4f32d0350b198cfb3316bd0350b1987c543bea156922b9858f4171e15850f1c8298c2ad6176b0fb5832cc3b6617b3045987c2c13e62825062c82165a06a0acd315479cd78a6a0c350efaaacd5a06a0969056687614161ea834d59af40d42b0a15690f848578daa6a0d450f1ca8cd711aad0350431858cced861f612133a3be51af2164f0abe8d14d6a6b163d5e7c754d711aad0350b1982b350209c53584faba4d30a6bd0350431858cd6172e67906477a4d62ad2d235709a8323de26bd0350431858cc15eab0b8f09af40d42c661585551aa87642d4a88d5681a8218c2c661def0fb0b2f6521f2570f0f1c832bc2eca0ce50b729099c2b2a16cd058487ec4ab2daa35c51a877bd2a498a35e81a858cd21f2fd38e91ac2b35a06992358af18773411261de70aeb85ddc11ee1fef0fcf8317c10fe0c7f0abf875fc2ad2d0350566876153d9215df681a8218c2c66a8350f1f82bd53571a835c46ab40d42c660c350efaa0413a06b1fff04b4ae2e51e7298b9434abace42d4a1fff446ab8ce4130aadd504ff857fc146e16370afb8347c2abe1d5f053f87dfc11fe09bf0effb8c642b9ad339041983394f9320d330be38209c10361e1b04e387e1df8a21f610f1ca25457671add58b52a235571f2a9d5054b87edc18ee1f770b7b87bdc2fee0c0f0ebb859dc2b9a46b95d6c6a7562d4a88d576aaa12e52e72f8f9739cb12e5b172a739457cbb4a415bec8d50fb0878e4139ee3190b9ca935511aac6d53b87822fc7d528730e36ac7c542afa1df57e6a85d3493862a811dfc82e1c3f0e289d040d8786c13b60a3b0b13820ec104e3904fe6ae73543d724b454b20673562d4a1faf4c7c87b1455021f3d05c3943a4103616273ff4693561066611744a887ebc13ea49c349d48faa43e2a98f8e46ae1ce4187d88d58606833343ffec5550419858cc134a15a505d285e943f4a8f394c5ca1a5571729b55054b87edc18ee1f77047b85bdc3dee15f70bfb87fdc83728ad9065b66d563ffeed5545aaa9ce43efd8b558fffaf55413fe15ff051b858dc1a3e155f0eaf859fd9aa9bd55c25cb9ce5b172b554f6aac7ffd2db208fee6aac7ffd6aaa0a7f459c6d557da52973916ec87e3c504a4d94e2aac5c2413c6e1550522859142cce0a570edb823bc183e0b1f48aa855a569f191558ab4ae2e3c2ab170904f187ffd14aa0bcd0be68579c13ae0b770fbb85e7c2f7e0a7f0f3f855a52e721eed0b95822ac196609b3045985aac2e160b6b552ac5a3c752a86d8c52aec9543b4ae4b8d92ac55a410021fff762a85a043d020a970beb828dd0972086362dc7b15617da09e30fffa2495e0aa1f1d044e87f8c122e17f7060e8247413fee73913ce855ac196608b305c78a094609df0558fffbde543ed216a705db833dc15ee09f74c5c8218dbf2b85b90fba85a9415ea1e77785cae893ef2b1fff5c8aa3ce50d2aee950b1b857dc1a3e155f0eaf859fc3efe08ff0effa8e543eeab0d13bd087ffc4feadc51374368e563ffe17df370b85a943ffe0bd166ca87e1523d21daee6cae9655f8a21f870f0d8209cf93209cd41d469656180216a504e6856554b527c99069985f1c3f8e0827040d8286c3c361f7b05438241c3f0e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16bd060b820dc2dee161f067f85afd961a1ddedc46e2355211a1583058b834dc2fee1f1f057f856fd961a1fdec846e23555e1a0be70eeb87ddc103e1fbf04bf832fd961a09ded786f40d412d21d850fffa2355676a8b0d0af08329c3d4e1e670ef38205c2c2e0d170f738239d961b95756b3a62c37b5ead30d4986afbd3a61b1fff777a64c363ffe88d54abab34343b1e1e8f05d382c3c2b1e15976b3a82a3b9a1b16a50fffa2355a06a163365eca43e56bea1e170b1b8347c2cfe08ff04df876bc2d9a8df5059f87c543c727597477c87d843eea8d7921338342416120acf0aca833c43f621ec553fa828bc1272c80d6e068208d741a081b0fbdad4d42da9ba0d8b528578d11aad0350b19a55d43fd6) (ReplayFast.packedGroup 2 0xd035056687ffd11aaae8d0fb48269c2d2e1db705db85ddc15ee09f705fb855dd961a0a76d746c7ffd11aa9a8d0bb382d5c18ee08ef057787e7c2cbe155f0baf8767d961a169ecd46c7ffd11aabc8d06228259c3cae17b70ff78287c123e171f05f7a55d57cea1eeede46c7ffd991a09ff053f87dfd5e19cc8dc46aa48d5711a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107 ||| pos 114 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107 ||| pos 114) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107 ||| pos 114)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b103 : f 103 = true) (b107 : f 107 = true) (b114 : f 114 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 44, 65, 72, 97, 152, 168, 207, 215, 228] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107 ||| pos 114).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 97 ||| 2 ^ 152 ||| 2 ^ 168 ||| 2 ^ 207 ||| 2 ^ 215 ||| 2 ^ 228).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h228 : (2 ^ 228 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h44, h65, h72, h97, h152, h168, h207, h215, h228]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 228/2=114 by decide, show 228%2=0 by decide] at ek; simp [b114] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R0.H2 := by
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
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b114 : CertH5.Sinz.extAssign p w 114 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, false, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b32 b36 b48 b76 b84 b103 b107 b114


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof Packed32Bank.L1Proof)
