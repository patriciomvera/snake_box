import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace Packed313Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,true,true),(59,false,true),(61,false,true),(59,true,false),(6,false,false),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,true,false),(59,false,true),(61,false,true),(59,true,false),(6,false,false),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R0


namespace Packed313Bank.R1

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(51,false,true),(31,true,true),(59,false,true),(61,false,true),(59,true,false),(6,false,false),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(51,false,false),(31,true,true),(59,false,true),(61,false,true),(59,true,false),(6,false,false),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed313Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R1

namespace Packed313Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 4496351235) (leaf 1275158531)))) (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 1105927))))) (.fork (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 118482109704489460334379140) (leaf 118482109776547054372307076))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)))))) (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 119691183188135269071143044))) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146))) (.fork (leaf 114908697043081) (.fork (leaf 114910844559501) (leaf 114910844559497)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615985488007) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (leaf 119307280507017) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 3959660571)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 88859811120685952352403462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 26940786663461) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128105521160329) (.fork (leaf 128152926073696271925018760) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124849165)))))) (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915460010125))) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633258023)))))) (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))) (.fork (.fork (leaf 135801968418983) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 46734412128261) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 137221566992417901101244610) (leaf 137221566992414602499211398))) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 44535120453641))))) (.fork (.fork (.fork (leaf 44535120437257) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107668906121) (leaf 137825513366366805143617672))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132727140421)) (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 51132727140365)))) (.fork (.fork (leaf 59928551661581) (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544)))))) (.fork (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400518164) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 52232641470535))) (.fork (leaf 47834326425623) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 48934106603545)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 1826911) (leaf 52232641437727))) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 140202833862863))))) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 144476007398866557538582734))) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 123709890961617)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 6913024067) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15772459235))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 1892455))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 1908841))) (.fork (leaf 57731273269289) (.fork (leaf 57731139051561) (leaf 108807751488355205487820840))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630956) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826438291503))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 132507191861423) (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507057856721) (.fork (leaf 132506789224625) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627683438675))) (.fork (leaf 2007157) (.fork (leaf 68727329300565) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)) (.fork (leaf 112434528969722038816768052) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 2023543))) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423)))))) (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 136905775554793)) (.fork (leaf 136905641238745) (.fork (leaf 136905641238713) (leaf 136905641107641)))) (.fork (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825207992) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8389615723) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833435) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980598971) (.fork (leaf 16846315755) (leaf 2072701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825007))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578693311)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4227357))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4309289) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4292945))))) (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4260199)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4407687) (leaf 4456839)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4424085) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4440477) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))) (.fork (leaf 4424101) (.fork (leaf 4473253) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456895) (leaf 4489663)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4473289) (.fork (leaf 4407755) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4506063) (.fork (leaf 4407763) (leaf 4473299)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))))) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4407799)))) (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337))) (.fork (leaf 4555257) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 1335307)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 12080021515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 1531915)) (.fork (leaf 1597451) (.fork (leaf 13422362635) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 1794059))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))))) (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))) (.fork (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1335315))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))))) (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 13087637548) (leaf 113261241024556)) (.fork (leaf 123156845821996) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 113261375242286) (.fork (leaf 123156980039726) (leaf 131953073193006)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 12080078900) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 123157382692916) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 123157516910646))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13825065019) (leaf 13825957966))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))))) (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 116561655005256) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 14227824724) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 15033172059) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))))) (.fork (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 113))))) (.fork (.fork (.fork (leaf 97) (.fork (leaf 17) (leaf 738238467))) (.fork (leaf 9329221763) (.fork (leaf 9329238147) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 37934560485379) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 39033669476355) (leaf 109412615250051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 1138699) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 25840603750407) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 114909770817673) (leaf 120900256599710839184916616)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011296305306026116) (leaf 122713866609000723063652486))) (.fork (leaf 31337759285257) (.fork (leaf 48929945329673) (leaf 119309428007061)))))) (.fork (.fork (.fork (.fork (leaf 119309428007049) (leaf 1946378251)) (.fork (leaf 6107144219) (.fork (leaf 10537361555) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 10671579275))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (.fork (leaf 1318945) (leaf 123708011454617))) (.fork (leaf 55528357404677) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 30239724199943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 100617059377319)) (.fork (leaf 127005338443943) (.fork (leaf 127005875364007) (leaf 57727112241161)))) (.fork (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 1417261) (leaf 95119232770189)) (.fork (leaf 1433647) (.fork (leaf 91277957880799342247591950) (leaf 131404458746027)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 134702322573477) (leaf 131781917177864399489368212)))))) (.fork (.fork (.fork (.fork (leaf 131781917195878797998850196) (leaf 30239992635415)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 105015642841255) (leaf 135802505322675)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 132386453874649108426571926) (leaf 106115288703145))) (.fork (leaf 67624193450011) (.fork (leaf 68723839311925) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 69823350956087) (leaf 140200686117047))) (.fork (leaf 8657575999) (.fork (leaf 8657575997) (leaf 8657575985)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1613893) (leaf 55531042086981))) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 117111478853765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 56630687948871)) (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 56630687883271)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 127007486173319) (leaf 137221566992417901034094726))) (.fork (leaf 57729796874311) (.fork (leaf 57729259986953) (leaf 57729796874309))))) (.fork (.fork (.fork (leaf 57729259970569) (.fork (leaf 57729796874249) (leaf 137826103698209809360273604))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437))) (.fork (leaf 51132458688525) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)))))) (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232238784587)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 131406606491847)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 1744981) (leaf 64327672045651))) (.fork (leaf 51132995624981) (.fork (leaf 64327135158341) (leaf 46734814781461))))) (.fork (.fork (.fork (leaf 64327135158293) (.fork (leaf 102762974708232082422267924) (leaf 134705007206549))) (.fork (leaf 65426781003847) (.fork (leaf 103367511432038939215151126) (leaf 136903762026697)))) (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 68725718491165) (.fork (leaf 69825364418639) (leaf 105785658228184424664121374))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 141302345441489)) (.fork (leaf 123709622460577) (.fork (leaf 7718346851) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 15504023779) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 61029942616163)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 135805726941411) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 108807751488355205487820872)) (.fork (leaf 108807751488355205487591464) (.fork (leaf 108807751488355205353373736) (leaf 139104396091621)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 140203907735759) (leaf 131407143362735))) (.fork (leaf 132507192107217) (.fork (leaf 132507057660081) (leaf 149916247450678124873580752))))) (.fork (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 68727329169461) (leaf 112434676557187077582389332))) (.fork (leaf 139104933028069) (.fork (leaf 136905641205941) (leaf 139104664461493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975162423) (leaf 140204444672231)) (.fork (leaf 136905775440055) (.fork (leaf 136905775554777) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 8389615707) (.fork (leaf 8523833459) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332459) (.fork (leaf 68727732084845) (leaf 68727732084797))) (.fork (leaf 70927023825015) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 4260103)) (.fork (leaf 4227341) (.fork (leaf 4260111) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4292893) (leaf 4276521))) (.fork (leaf 4309291) (.fork (leaf 4292909) (leaf 4358445))))) (.fork (.fork (.fork (leaf 4276531) (.fork (leaf 4276533) (leaf 4260151))) (.fork (leaf 4358455) (.fork (leaf 4243773) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4309323))) (.fork (leaf 4342093) (.fork (leaf 4260175) (leaf 4227409)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 4342103)) (.fork (leaf 4260191) (.fork (leaf 4309347) (leaf 4309353)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4260223) (.fork (leaf 4489613) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4473237) (leaf 4473239)) (.fork (leaf 4424093) (.fork (leaf 4489629) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456873) (leaf 4506025))) (.fork (leaf 4407723) (.fork (leaf 4489645) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4407743)) (.fork (leaf 4456897) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4424153) (leaf 4522457))) (.fork (leaf 4489695) (.fork (leaf 4440549) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4489713) (.fork (leaf 4456951) (leaf 4456953))) (.fork (leaf 4522489) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 286731) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1138755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 1794187)) (.fork (leaf 1138795) (.fork (leaf 1138803) (leaf 286739)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 14228283476) (leaf 11543085091))) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12214255651)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 1990819) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 95669054717996) (leaf 100067101294636)))))) (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 109962706092076)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 98967723868206) (leaf 11677425710))) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080144436) (.fork (leaf 12080341044) (leaf 12080472116))) (.fork (leaf 116560447045686) (.fork (leaf 12214689846) (leaf 14227767355)))) (.fork (.fork (leaf 1925307) (.fork (leaf 1990851) (leaf 113263120072776))) (.fork (leaf 14698479688) (.fork (leaf 14698578004) (leaf 64))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 10, 34] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 35] (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 35] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩⟩, ⟨(m.upC 7 1 [5, 3, 39] (by decide)), ⟨(m.upC 7 1 [5, 23, 39] (by decide)), (m.upC 7 1 [3, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 1 [9, 12, 0] (by decide)), ⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), ⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [14, 2, 26] (by decide)), (m.upC 10 0 [14, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)), ⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 1 [14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)), ⟨(m.upC 11 0 [10, 9, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 43] (by decide))⟩⟩, ⟨(m.upC 11 1 [10, 3, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩, ⟨(m.upC 12 0 [4, 28] (by decide)), ⟨(m.upC 12 0 [4, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 1 [27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.upC 21 0 [20, 17, 5] (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩, ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [24, 18, 58] (by decide)), ⟨(m.upC 26 1 [30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩, ⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 27] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [27, 23] (by decide)), ⟨(m.upC 31 0 [27, 15] (by decide)), (m.upC 31 0 [27, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [23, 15] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨(m.sepC 32 (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [34, 48, 0] (by decide)), ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩, ⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [33, 39, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 35 1 [43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [39, 33, 45] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 46, 34] (by decide))⟩⟩, ⟨(m.upC 42 0 [40, 34, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [47, 59, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩, ⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [32, 16] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [32, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.sepC 50 (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 58] (by decide)), ⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.sepC 51 (by decide))⟩⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩, ⟨(m.upC 52 0 [54, 48, 60] (by decide)), ⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [48, 60, 36] (by decide)), ⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩, ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.upC 55 1 [51, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [61, 49, 41] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 49, 41] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩, ⟨(m.upC 58 0 [62, 50, 42] (by decide)), ⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), (m.upC 59 1 [58, 57, 51] (by decide))⟩, ⟨(m.upC 59 1 [57, 51, 43] (by decide)), ⟨(m.upC 59 1 [57, 51, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩, ⟨(m.pinC 60 1 (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 44] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [56, 52] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩, ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩, ⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 0 0 (by decide)), ⟨(m.bitC 9 0 1 (by decide)), (m.bitC 10 0 0 (by decide))⟩⟩, ⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 2 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩, ⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 13 0 1 (by decide)), (m.bitC 14 0 0 (by decide))⟩, ⟨(m.bitC 14 0 1 (by decide)), ⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 0 0 (by decide)), ⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 0 0 (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 21 0 0 (by decide))⟩⟩, ⟨(m.bitC 21 0 1 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩, ⟨(m.bitC 35 0 2 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 0 0 (by decide)), ⟨(m.bitC 36 0 2 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩, ⟨(m.bitC 37 0 1 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩, ⟨(m.bitC 48 0 0 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩, ⟨(m.bitC 49 0 1 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 50 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 0 0 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩, ⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.conC 6 (by decide)), ⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩⟩, ⟨(m.bitC 0 1 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 2 1 0 (by decide)), (m.bitC 2 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩, ⟨(m.bitC 5 1 1 (by decide)), ⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩, ⟨(m.bitC 9 1 0 (by decide)), ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩, ⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩, ⟨(m.bitC 12 1 3 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 14 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 1 1 (by decide)), ⟨(m.bitC 14 1 2 (by decide)), (m.bitC 14 1 3 (by decide))⟩⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 2 (by decide)), (m.bitC 18 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩⟩, ⟨(m.bitC 24 1 0 (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 30 1 1 (by decide)), (m.bitC 30 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩, ⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩⟩, ⟨(m.bitC 35 1 2 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩⟩, ⟨(m.bitC 38 1 3 (by decide)), ⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩, ⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 41 1 2 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 1 1 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 51 1 3 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩, ⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 1 2 (by decide)), ⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩, ⟨(m.bitC 59 1 4 (by decide)), ⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 11 0 (by decide)), ⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩, ⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 38 0 (by decide)), ⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 28 0 (by decide)), ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 41 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 47 0 (by decide)), ⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩, ⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 56 0 (by decide)), ⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩, ⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩, ⟨(m.pairC 16 1 26 0 (by decide)), ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 28 0 (by decide)), ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 32 0 (by decide)), ⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩, ⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 32 0 (by decide)), ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩, ⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 56 0 (by decide)), ⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩, ⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 1 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩, ⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 38 0 (by decide)), ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 41 0 (by decide)), ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 32 1 44 0 (by decide)), ⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 0 (by decide))⟩, ⟨(m.pairC 32 0 52 1 (by decide)), ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 35 0 41 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩, ⟨(m.pairC 38 0 56 1 (by decide)), ⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 41 0 56 1 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩, ⟨(m.pairC 44 1 52 0 (by decide)), ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 0 (by decide)), ⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩, ⟨(m.pairC 47 0 56 0 (by decide)), ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 55 0 (by decide)), ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 0 (by decide)), ⟨(m.pairC 55 0 56 1 (by decide)), extraU0⟩⟩⟩⟩, ⟨⟨⟨extraU1, ⟨extraU3, (m.upC 0 0 [1, 4] (by decide))⟩⟩, ⟨(m.upC 0 1 [1, 4] (by decide)), ⟨(m.upC 0 1 [2, 4] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [8, 32] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), ⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩, ⟨(m.upC 11 0 [9, 3, 27] (by decide)), ⟨(m.upC 11 0 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 4] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [4, 44] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩, ⟨(m.upC 17 0 [21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), ⟨(m.upC 17 1 [21, 1, 49] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 50] (by decide)), ⟨(m.upC 18 1 [22, 26, 50] (by decide)), (m.upC 19 0 [18, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 21 (by decide)), (m.upC 21 1 [20, 17, 5] (by decide))⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), ⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 30, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 63] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩, ⟨(m.upC 33 0 [37, 49, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.upC 34 0 [42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), ⟨(m.upC 34 1 [38, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 39, 51] (by decide)), ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [33, 51, 3] (by decide)), ⟨(m.upC 35 0 [39, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)), (m.upC 38 0 [39, 36, 46] (by decide))⟩, ⟨(m.upC 38 0 [34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 45, 57] (by decide))⟩⟩, ⟨(m.upC 41 0 [40, 45, 9] (by decide)), ⟨(m.upC 41 0 [40, 33, 57] (by decide)), (m.upC 41 0 [40, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [40, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.upC 41 1 [45, 57, 9] (by decide))⟩⟩, ⟨(m.upC 42 0 [40, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.upC 44 1 [36, 60, 12] (by decide))⟩⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 15] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 51, 57] (by decide)), ⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 17] (by decide)), ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [50, 38, 22] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [53, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩, ⟨(m.upC 56 0 [58, 60, 48] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 61, 49] (by decide)), ⟨(m.upC 57 1 [59, 49, 25] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 58 0 [62, 50, 26] (by decide)), (m.upC 58 1 [59, 62, 50] (by decide))⟩, ⟨(m.upC 58 1 [59, 50, 26] (by decide)), ⟨(m.upC 59 1 [58, 57, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 44] (by decide)), ⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [60, 58, 54] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [60, 58, 30] (by decide)), ⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 58, 46] (by decide)), ⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.bitC 2 0 1 (by decide))⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 12 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 2 (by decide)), (m.bitC 19 0 2 (by decide))⟩⟩, ⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 2 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 0 2 (by decide)), ⟨(m.bitC 25 0 2 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩, ⟨(m.bitC 26 0 4 (by decide)), ⟨(m.bitC 29 0 1 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 0 1 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 36 0 3 (by decide))⟩⟩, ⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 41 0 2 (by decide)), (m.bitC 42 0 4 (by decide))⟩, ⟨(m.bitC 46 0 1 (by decide)), ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 51 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩, ⟨(m.bitC 62 0 1 (by decide)), ⟨(m.bitC 5 1 2 (by decide)), (m.bitC 9 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 1 2 (by decide)), (m.bitC 10 1 2 (by decide))⟩, ⟨(m.bitC 13 1 0 (by decide)), ⟨(m.bitC 13 1 2 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 21 1 2 (by decide)), (m.bitC 25 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩, ⟨(m.bitC 31 1 1 (by decide)), ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 3 (by decide)), ⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 3 (by decide))⟩⟩, ⟨(m.bitC 46 1 2 (by decide)), ⟨(m.bitC 49 1 1 (by decide)), (m.bitC 50 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.bitC 59 1 1 (by decide))⟩⟩, ⟨(m.bitC 59 1 3 (by decide)), ⟨(m.bitC 61 1 2 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 28 1 (by decide)), ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 1 44 1 (by decide))⟩, ⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 21 0 (by decide)), ⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 41 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩, ⟨(m.pairC 21 0 44 0 (by decide)), ⟨(m.pairC 21 0 44 1 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 22 0 25 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 44 1 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 32 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 41 0 (by decide)), ⟨(m.pairC 26 0 52 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 41 0 44 1 (by decide)), (m.pinC 31 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed313Bank.Shared0


namespace Packed313Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x4c600c687a341d180d1b0d46054680a307237064602468223401183e1b0786038686c302c3780c3074341a1a050c090d8043078341c180c1b868302834041a1c0c0c0d81030203400183febe0ff407f50dfa82fd00fd61df40df502fa0cfae09f401f50f7a83bd01bd61af40af5017a0e7af067a027a823d401e83eeb07ba03ba86dd02dd701ba0eba835d015d61974097500ba0f3afc1ce80cea1a75053a013ac38e818ea04740875c00e83f6a0fb503da0ddac1768076a1db40db5e05b419b504da806d07ad60eb406b50d5a055ae02b41cb5065a025ac1168016a1f340f35f039a0d9a82cd406683a6b069a029a824d004d70f1a071a818d43468146b011a0e1a830d010d7820d000d43faa0fd407d586f502f5407a83bab83750175433a813ab00ea0f6a83b501b57f0d6a056a80b5439a819ab026a046a803507d5707aa03aa86d5416a806ab0eaa06aa8155025578055079541caa06541a5582950095438a818ab81150215400a83f2b07ca03ca86e502e57c07283b2a0d9502ca0ccac1328032a1e940e95c0d28352a0a95014a0e4ac1928092a08940095e1f140f15038a86c502c5603141d15068a028ae091401150f0a070ac0c28342a0a140215f870503054082a0814001587f903f940fc837cb82f900f943bca0de405e586790279403c83dcbc1dc80dca1ae505720172c39c819ca04e408e5c01c83eca0f64076586d902d9406c83acbe0d6405650cb28259005961e640e6503320d32e0a6402650e32831901196086400650fd207d2f03d20dd282e9407483b4b06d202d286690269700d20f5283a901a961aa40aa501520e52ff065202528229401483e4b0792039286c902c9701920e92834940a48124b00920f12838901897868902894044a1c240c2581090209400483f8b83f101f143788178b01e20ee2837101717c3388138a01c50f620762c0d88358a0ac402c5c3988198a04c504620062c3e881e8a07441b45e0b4403450ea2835101516094401450f220722e06441a4505220122c3888188a04440845f801107e141f0a07841b8582e100e143b081b0b816106614130a01841e8583a101a143508150bc0508390a0c8502420442c01083e0a0f040705c3608160a03041d058341014141208020be1e040e05030286810281602041c0506020202e080400050ffc83fe01fe61bf80bf901fc0efcf06fc02fc867e413f003f30f7c077c81be06be7057c017c873e033e604f808f9007c0fbcfe0f7807790dbc82de00de61d780d7902bc0cbce097801790f3c839e019e61a780a79013c0e3cf063c023c821e400f03f7307dc03dc86ee02ee701dc0edc836e016e619b809b900dc0f5cf83ae01ae435720ab802b9872e032e409701173802e07ce41e7207381b3982ce00ce43a701a73c0a70127201390f1c071cc0c7034720a380239c3870187204380839800e07f641fb00fb3f0dec05ec80f643bb01bb302ec0cec8276007670f6c076c81b6435b015b3016c0e6c8336013678236003643eb20f58075986d602d6406b03ab383560156412b002b30f2c072c819606967c14b004b21c59062c022cc10b000b21f980f99c0f3037320b9901cc0eccc1b300b3219980999e01981e99074c81a606a660a9802990e4c064ce04980899004c0f8cc1e300e321b180b19ff018c0e8c834640a301233008c0f0c8386018670d0c050c8086438301833020c040c800607fa783fa01fa437d20be803e9877a037a40bd033d3827a007a43dd01dd303740d7482ba00ba7c39d019d204e904740074c3ed01ed207681b69c16d006d21d6906b402b4c32d012d201681e69e0e6806690d34829a009a61c680c6902340434e00681fa907d403d4c3750175203a81da9f836a016a4335209a801a987aa03aa40d50355382aa00aa439520ca804a9822a002a43e501e53c0e5036520b2901940e94c1a500a5209280129c3c501c5206281a29828a008a438501853e04280829001487f203f2607c81bc905e401e4e1dc80dc902e486720272601c81ec907640364f0d64056480b243990199302640464803207d2707a403a486d202d2603481d4906a402a4fe094801490f248392019261a480a4901240e24e0c4804490424801207e260f8807890dc405c4f01c40ec4836240b10331304c400c487a203a2703440d4482a200a261c880c8902440444f802207c241e1207081b0982c200c243a101a1381420242402121e080e0981820682414100413c38101812040904040004c3fe01fe207f01bf1c17e007e21df00df1817c067c413e003e3f0f78077881bc435e015e301780e78833c013c70478007887dc41ee00ee30db805b880dc075c7835c015c432e209700171879c039c40ce034e3829c009c438e018e302380438801c07ec7c1f600f621bb105d801d8c3b601b6205b019b1c136003621eb107580358c3560156202b01cb1e0cb004b10458802c07cc60f3007310d980598e03301d3106980298c126002621e300e31fe06301a310518808c070c60c30043104180018e1fd00fd103e886f402f4603d01dd106e802e8f0ce804e8807443da01da303680d6882b400b470e68066881340234600d01f5107a803a8f86d402d4406a21d500d5181540254402a03ca383940194434a20a50025187140314408a010a3c00a03f220f9103c80dc8c172007221d900d91c0b2033220990019187a403a440d203523f0548014887244192009230448004887c403c4703880d8882c4406203a23068802888244004478784038440c221a100a11808407044182008238204000443fc01fc303f00df082f800f87c3bc01bc205e10cf004f0c03c03dc20ee006e1c35c015c202e10e700670c09c011c200e01f61e0f6007610db082d800d861d600d6102b00cb0e096001610f300730c0cc034c20a600261fc38c018c2046104300030c3f401f4207a01ba1c174007421da106d002d0c3340134201a01ea1e0ea006a10d5082a800a861ca00ca102500450e00a01f2107900390c3640164203201d21f069002908248402403c430710031086880288701100e10830840840104300100fe083f001f0786f002f0407821dc00dc18170067041380038387b003b040d80358305600160873003307e04c008c1006087d003d0607401b4105a001a0e1d400d4102a08250005061e400e4103200d20f0520012087104188008830420002087e003e0703c00dc082e000e061d800d8102c00cc0f8260006043d020e80068186a002a0405003903832001204110200801f0183c001c0436001603c06003a020d0102800480c02003c020e000601c3400140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3b049d839d412192dc98400834745c920c8104a983b4c1aa609d3060585d2c4ce126c9868e85ffc1b320c9906ce820bc12961f4306a985f7c18162d489864cba24100120c9847c82ba46a920cd90739835cc56930d530569832cc1166208896a4c3c345a6135498552823e415d2384894a4c3a0c1b3931498400826842f420c809724c7f4413aa1fb506058242c1aa60ad31e24c32cc11663c011224c3aa41e1138498400833641ce6097306b98354c2ea60ad304a9832cc13e617f304598320478021fd10754824141412087104024fa263e820d509744c39cc1ae60d5305698254c196608b318444f226109a1f4c9644cacc42e81348986008398416c20e409444c2f241aa1308986408822678023f098fd88bc261d520b089b84c300414c20d6107204ac26144a3d0911208a1427a1309ab06d585dec7a4125098be48918479c1290998208fbc262130ca91ff04842618023c09056883b4414ae0a2504c48c82615d6220986958cc8278133bf11604c89046813092b04d5834ac1b560dfb0bbd8d9047a412ff185b183c94114a0a549df8c2d8c6be20f2504528289446020a549af8cf3c416c60a2518208fbc43f5a38f09f78c8e442e912ef1846d883c415b526f1858e825d42fba0bd49978c30f417a922f186558d10279e328f112784b3c61a56092b1120493c62eda091c9c78cf504123928f18bdd831ec41e30d2b0755824ac16d6224105a84edc6648217ba95b8c2a9411f20ae9066c839cc12e60d530ba985dcc19e60bd9069c4f9c63f6a2d3104ea832024ce31fb51d38c3b541b392a71868e8254c1da60d5304e9839cc2e960b5905f48367260e3220105a5481c6115217489fd8c5d2410360cab06bd8920277630801047c82ba416b20cd9074c87e84190236b104a983a0c13ba0d530fa54bac6126a0d9c9b58c20041a3a0e9904cc8b50265630d5304a948ac61ce6097306a985d4c2ee60cf318a04a2c6115221209858c38442e8120b19c20830327e630de904ea87e843eb234310ba04acc62ea60bd29998c3204466309d50fd087ed25a630da11a98c30d42f692531840083c343faa34911d2885ed27c631f7106404b8c61c3a17bb069585fac1c360aa90ba4488c61a5617ba9e18c5d0419b234319c2882f4a486309ed05a882aa41cd6203186958386a7fa335e1046d4bf4611b617bb14488295277a30e990fb88388267a30801073982dcc1aa609d304a98342c58a20c8098e8c20945c2121d184008347411b20b5906d087e8417d20c81118883b4c1d6a09d3041a8cc4271a308010739825cc16e60d530ba98274c12a60bd306858c94446821fb49ea8cce841b3a0c0b12a8c354c1295395184698a5461d660d4898a8cf28416c5215186a48302c5ca30d5306594d94616e609d306854e94613aa23409528c914412e532518fd0837a41c6217409628c36841c6a0bb49228c5d4c19e538518ba9825ca50a331c11e904c14618020975045082d441cd627918695830ec12763391873a8383247230bff0bff8c2441e5208a905a8839ac16d60d2b0755839ec15b60c7b1c008295451220d7f1e9082dfa59230ad51a48c3c343faa0eb49c48c2d0c1669289194f082d8a61230bff0bff8dc445fc20b7e9b88cbf842ffe0d7f15904ac4615aa0d3e9988c5d2c1b39231184008302c1a160d5304e98254c16e60c8106d08f846193208d89708c2ffc2ffe27e119f082d8c5fc20f29045482d4416d60eab056d831ec70022011850e8ff8615260a5497f0c2ab469c137e19fc08d9024fc30bff0bff8e78467c30d7f05bf8f78616a22de187358d7861a5625e1873d8dc8273c3304118f04a78615260a1c98f0c5d2470020b5106b582dac19560eab04f5831ec155a3ce185c483724123934e196308362249c31fa5052a4e3866a42087a9470c37441e1130e184d0883861ce20b089fb0c234c16952f61858e82d8c12ea09ed05a8839ac16d60d2b0755830ec12760efb056d831ec1cea38011730c38341a1a0a1d06de85f8c15260cc31e30c339414a92c619280827aa68c317930bf6491862ea209eb0655835aa60c30bff1bd0837e42ff20d4e9bd0c2ffc3ffe176705fc83c9a67430801068e83ad4136a1fbd0fd0836845a8129a186fa83ad419163ea18ba98282a5d430bf107444da86195a26a19890831d275430b630735834ac1b763ca18bf185fb2594317bb192085d2249430e1d1c50c21ec18f60cab0755827ac16d639c09b90c2c741cfa08fd0fae4ac867b023321873d8f48246430f110ba84f4864a420b1c9690c3a641c4135218655827aa4a43177d063e87d72524309c9052a4c4864a02083a9090cf5041c393e21860082c742ffe1f55066a8367c7b820e1f056a83c7c165a0e1d0bdd87eec18f60d2b079583aac2fd60ebb05b585d242ea20ec91da04f706195a0c75070e8ad04107539c185c483b242ea131c1873d835ec1a560cab073582bac1036175105c483b242e913cc18596838742f761fbb069583cac2fd60f3b075d85d24109a0cb11da0c2db416992b418655821ea66832381124048d061b420c809ea0cf40418f52d418640836741da609d30ba54a5066082174898a0c2f64127121418bf182d8a7c8317c906a84b9061b320c809b20c2c7416c60d03058182f0a64830d2b0bf54890618020c6104b0839026883081b11404910613d20d389c20c2a2c50830d5306054c1067b0217ea9020c7f542fe93f818ffd836ac2ed60b5093c0c5e243ffe09a705338352247030e7b1ec0c34ac5b030e6b05a84d6061daa083518c04e606181a0d7505064c6062f120d1d1d40835241d7e087f06ce4ea061a3a0eef0ff7836724503176d0ba44f2062f120b5f06b78352249030b1d0fbe829f43eb930818786836d241030c01058e8216418b20e410fae8ac0613560dab0bbd48c0615b63d01875582dac16a13501874d8940619560d6b05a84a40611220e409880c20042f120bff05f78217c2f7e3a0186408352464031f531100c234c1d653c018bc485ffc19de0cbf06a44e00617fe17ff042987e4c16fd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31490ba083202506b0ca107204c0d61ca20c0104ba8270415720a9093eac2ffc2ffe0dfd0bf787efc16fe25d513aa4d75611620b8892eac294c43aa0e5094eac7e8c63ab3441074948756180209c105e4832442f920b1907498218c3f4608a304b14b356108a34d584518321249ab265505c44e3561296174b06a98274c18160ed31aaa4dd56109a0d4c93aac2c742e92081b0655835ec7aab0d7d0fae4b55619220e509aaac20041902314916424a55619220bb898aac91541a560e6b057582a244cab0ec907284e9561e220e50952ac22cc15a6090a912ac302c78ab0d5306654b15615a608b29a2ac2f241ca12455860082c7412560e7b0720829643eb92f9584ba8e4526f2b0cb9045c85de417b12b95868e82ffc1b3a087d04a58354c1d952595847c827a419b12995840085e2415060a2314d082774129a0d410464824c2652b0f2d069f82b543faa20949a4ac5ffc115e08c51f0a4a25610021fa111a0482567aa20d1c9f8ac5e2410c22b1506a4821c45e112b158400826a416120f09053883744190125158fc682f32722b0a9107284a4562ffe0f2d15888d2427c2b17ff1fd2822ba6c2b08f9066c8236413d20ee91b584885614aa3c1594228a792582b0e9106b88ef92482b0e9106b883882502b204506404c0561956081a900ac2d8c1dca17930ba48edc41c393be584008254c2fa60c81061a8b4825bcb08d30fa94d7962e9225e5840d8e796195629e586bd8f48263cb0c0106788a4041ca12ee586328f4841cf60d7b0bbd834ac19560dab05758236c103609ab052a85d2444820f2906c44bd963ef20899046c49d961a3a0aa5047c82ba464f22b71115882dcc12220cf504e9889941a160d9d041a8c2026ccb0de904ea85d0274cb0de904ea8c2c264cb32b10640489961002094b0ba58354c13a60c0b07698c204186a0c809fd2c5ffc6c0a0f3704348da14161a0e8d05c685f7c2ebe3985193c82b3c408a20f906058282c1aa617530659827cc12960bd30bf989514424a0a1104488c2947a4128a59e3085d22614b08010600835ec2ef60cab06d58206c135617490720830a417823c010640837a413aa0a310ba0484962f06380106328db14444a179b0795825ac1ca122258400834742ffe17b90674833643eb21f79060a83c64105e2585069585fac3f360e7b0ba4830a419ca3c0106bc8d1a44d920d9d06408266414622f689b62c34742ffe224104b0824ac11560d2b065583c6c173608db040d8266c2f720bb90ba4833a41a321fd90fac8237419ca0d9d052a8266460892545858e8324410ca3c4511208258412560d2b078d82e6c2f0617b90fee83462788b3d211ac2839ea688b0a89052a827ac508b0cab066d4c1161b8a17ae9022c347412a60ed306a98274c1816174b0fda85ed41daa083506ce4d6161a562585873583942730b0e7305b98354c13a609530685883e26d0b3b051342cf4841cf624850695831845b013c85854883542590b09d50fda4d2167a1222409242c30041cf6177b0695836ac1cd609ab07208890446413b059e90835ec2ef60cab06d58206c13561749112082894472131059ec085fac144a3ef09702c7de47c2136058400834742ffe35e91e3c83a9417a209a90784834cc166608b306a985d4c15a6095304f98252c17a617f306b98242c64f20acf107c8cde479f20c8105e08a9e468d20d9d1854820bc3e8624810bef8b5242ebd3cf9868e837a44dd20e110582836741dba1740907cc20042ffe0b0d074682e342fbe3e710baf4cde610020d1d1cbc8a564190226e906ce4e5e61a3a0bc1153c8cf641b3a0be90fac824141d320804953ccf6e418013279847c82ba419b13c798400830041a3a17ff10648fca46ed20acf1a4c8a16465b20bc105008aae41b3a33d91edcc39ec1af6177b0695832ac1b560e6b040d826ac2e920e4106d4822441aa12ab98400834741ac60bff0bff87ffc17d20cd90fac82c542fca0c15074c87f0410420a210584834cc16660f3304598354c2ea608d30569832cc176609f30fe587f4c2fe60c8b072583a2c12163c0105948201416220d050491833741dba0e2305da82f8c12da0aed0446837d267b30c01058e828f43eba0b831d6c834ac125617eb072085d247002089106d48a8a275b30dfb1c0082f0a65b30801068e82c7452b20d9d051e89ba419021f53046983acc78020c290ba485fac10360d2b0655837ec1af61f5d1c0082e0c178529598bff82fa419b21f590fbc83c64105e3d21152cc25ec1af60f2b06558216c103617490672835e250b30c01068e85ffc6a32289906ce82fa468d20cd9073d835ec3ef20d2b0655820bc1cd6081b0fa185d242fbe0da905a883544691208910baf839041e1a0bc116e44d2662f120b4b19348f5a251331789068e822ac13560cab06d58206c2ef617491a34830a41b3a307106a44d4662ffe30a91374820bc3e8617df1ff48986458d2175e930cc92041cf60d7b0bbd834ac19560dab07358206c135617491a44836a416a13fe9840085ffc6f520c810baf87d4c11a60eb31e00830a47f6135e98bff87d242f5220c90567832447e522d289774c3aa418e20b089374c37a43fa20cd90fac82c54182a09990784834cc166628e986a985d4c13e617f317b4c2014120937698739835cc61920d53056987f4478913d6984008252c1696174b06a98234c13a60d33075983b4c78020c81075487f441e1132699a148234c1d5229509634c3c346c513469858e85ffc11ba0be90fae833642e861f7904174dea6100217ff15548354c12a60cb306408f0043fa22e49075483c341e1217df045987d0c15a6082f06b98c2a2555317ff07398302c6152082f0fa185f7c1e1a08350bda4c2a63ef20a99046c4fca6100217ff058683a34171a17df0baf8d8a45c9229289694cf4841cf625298695839ac1aa1292996e483204106a0953142085ed26c532d3106058ad2412152a2985e187fec1b56176b06a84b0a62ea608ca9a14c252c16960d530469834cc1d660b090fd88f0026f93097506a8839ac1a56) (ReplayFast.packedGroup 6 0x9d30fd082dcc11b126e38400828041dd235551b288336279c7080111888b4c4190124e384008252c2e960d5304e98302c1da60c811698830d4631a0ad699b1c2ffc2ffe09ff05e38395c121e0bef0bf78217c2f7e1fbf067f82dfc6d060c3f14c182d247d060c0107868e0046d460c950672823941afa278d073d825ec1af60d2b0795832ac18d60e6b054d82e6c1936099b04ec839643fb20a8106dc8be526d470c01068e82ffc1afa278d073d825ec1af60b7b0bbd834ac1e560cab0755836ac18d60e6b057582a6c11b60abb048d8326c10b609fb04cd832ec135609d9052a8ad341e320c2f07288c50c4386382307208c08c1122083514a48273a70470c0105408a5b260470801060082d8c17fe0e4104a083b041b820c8104a982a4c1e260d5313ce8302c2e7e0ad5075a4870e18020d1d05b182ffc17820991061a839041cb20891076083704139e0e83054983c4c1b3a279d0b9f82b541d6a3a0d060587db41aa60aa90be985ec415e20e2104d082ada62870c0105b182ffc1296174b06a98274c18160ed313c182f04186a0e41075a83b041b820ad50b9f82a4c1e260d2d066649e0e10020c0105ff8e35419020ab704a082ab41c820f2106c44a60e700228bd064a89a0a7d072b0d11464ba0e71aa0d9c9b41c2a344319268385ff85ff44f1a0cdf073d825ec1af6177b069583cac19560dab073582a6c1736175b040d8266c135609d90ba483c645a5a0c2f0fec8a554139e098307418980c187e0a8d11c04980e18020d1d06b182ffc1e1a0e5107888390441020bc10790827943f5e315504c982adc17c638d50415836742ea61fd5052182e8c159608bc9cfec200418020d1d05b182ffc2ffe2d9d0734837f413fe0bc7072b82fbc2fde085f0bdf87efc11fe0cff05bf88634161a0a8d1586830fc467a3801145e832544f1a0e7b04bd835ec16f6177b069583cac19560eab06d5839ac1536095b0bdd85d6c10360e5b04d5827642e922d2d0fa4830bc1ca20f11076485f2419220e4110408273c17820f2105028279462aa0f050bc982adc195e0c1d1c6a820643fd20d2d06ce8c4042e7e0d91047682b54741928bd93c6839ec1af60d2b0655839ac11b6081b052a8d1542e91233d861482d244f1a0c010bc482c7416c60bff073d825ec1af60b7b0bbd834ac1e560cab0755836ac18d60e6b054d82e6c11b60abb0bdd8326c10b609fb04cd832ec135609d91c00826f4569a1fd907288284451ba0c950654823941cb20a8117ca836e411260c1d069685cfc3faa0ad5075a8b974534128dd852a8cf341802178905b182ffc5f2a09cf04a0837041d820f1305498d9744f3a08350b9f82b54773a0eb5172ec39b442a1365d8bc48347416c60bff078982a4c3f4a279d065785cfc10320ad506ce8ee7416960e6d1ca84de7619260b6293cec213411993b9d84008a6841bea0c3519328222a5b3b0bff0bff8ba74198e09c705e38dc842f1a2380974ec2c7417fe17ff1d468de34161a278d073d825ec1af60b7b0bbd834ac1e560cab0755836ac18d60e6b057582a6c1736095b046d85eec12360c9b042d827ec1036099b072d826ac13b23801078c826f45fe2341d055f85e343f7d341d86008347416c60bff10a682a342f1a09ff072b8243c10be08ff067f830fc5d5a366d05a48ad343fb20c2f1eb683254195208e505028396417820a8117ca836e41a260893044283074195e0aad069682adc2e7e38d50fea82b541b3a0eb504918883414153d6d852a832941ca20a1118b68a5b6679a2f9498b6c2ffc128208911b268e9326cdb17491696830041a3a0bff06178394414220f1107648324417920e4110408273c17820f21050285de415120f05055b832bc71aa0aa506ce832e43faa0ed506798fa841d692ead841a8e4b42e922d5505ff8273c68aa2d2d06178290c2ef20e5105ff828441e220ec91040828143f5e0f05065782a9419720ba314464b4b618021f991d2a83902725b0bff05a48ad343fb20c2f05218394416c60bff050888f34112220810fd78cf34192a0ca906dc8224c183a0d2d0b9f82e8c15aa08bd112a8d242679b0c65052a48f3610020c0105ff825d4152209cf0540825042ef20e59047282954194a0cb90479833cc1aa6175304a982a2c14160c81075a85ed41322398118a487db4156e0af105544ad3618020b630fcc833941ca20e41044885f6412f217e304614853617fe17ff06fe82dfa6c9b0801192683472749b09cf0bbc832e2649b08f306798354c2ea6095304a58282c19020d9d061a83b541d692f8d8432826e26f1b358d11c649e3617fe338d06fe833fa671b3d55058e48e36470223f49ec6cc5246a6235549ac6c2ffc431a0cff07298df82631b31490bda48636163a23810fae826f46a0209d89d46cf434561a370d1146c8e04791b0b1d05ff87d746e420b7d066f4a23611e63c55045e4823616c61fad0436828726e1b0bff067f82ff411bd2b0d85ff85e341b1a0cde9e86c2ffc2ffe0b7f05fe85d7a721b0b1d05b1833a415b237f506818b03413863de09d06c20d4148620b1075a48836585209dc9e06c5fb418392c0d858e8a0341a560e7b1eaa4a03612ea0e6b067d839441d721f829bfaccbd41a560e7b1c008e7d447eb0bff0bff835fc6e420b7e92fac286c105139f5858e887d47aa931f585468243243eb0b1d05b182ffc16060cff0bc68fe04178532f585ff85ffc18d60e6b057583c6c11b617bb06fd8281c1a0e3375067f835fc1ca6178d1b204cdd618020bff0bff89f54169237b51dda82dfc1cfa0bfd1b90825ec2ef60f2b06d585eac2fb609ab1c008bed41e520b51072883a3413820e41069a832825f6b3035052a4ded614320e1917ca4eed66b6a303505298218c16a2081d07494d6d610020c01058e82ffc606a0e5105088270414a60a550794832a41b120b51060e82c342f1a0d8d05e38395c121e085f065782adc19be0d7d0fae825ec2ef60f2b06d585eac13560e4106b682f041942173f0bea838b415aa0c31075a8302c14160d530ba98254c17a6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26071590830fa4c0f0f0d14694e81e3ffe08670786830941e4e28d31afd4d01e17fe1fff1acd8299c2ece21fb1afd82f141d4e3e9b06538b7ec1a5617bb0731838725bf709751cfd4d7ee3ffe0a2504934e7ee1876093b073a8b56a43f71fff061283c9a5df717411b7dcacc4166526fb85ff87ffc5556355b053385d9c10ce0e5304f68323442f62d7b183083c9c4ef6283b049349dee3ffe1f45066283a9c154e08e512ed4b5ee3ffe0ac50ba28249c1d4e08e51b35485ee3ffe0975199d82de41d2a3061057c827e4194e08a7175d834ac1c360bdb061d824ec1cea2dba9fddc347412a60ed306a98274c1ce6174b18548f6ee4b2a0d9c96ddc7ffc787609271f4d83a9c7ad621bb87068e2441a192ebb8bdd8f2ec143926bb84008347412a6094b17588320279771fff06b68319c51760861105d4a2ee3ffe3f3b105dcd9ac124d3f3b856a8acec6e770831048883ba478612b3b91888e56a66771fff13ed8249c7c760f291fed8cc8272770801144a8320413aa0bb49f1dc25d45fa20d2b070d82f6c1876093b073a8f0ee1a1a0b431a1dc2aa41c1a0cf1059a4a0ee5db60f2912f08ff6e1a560aeb0556836224fb71fff18ed8339411ca0ca707538fa6c6bb70dfd07934976e3f4a3fd1052a4a76e6f3a0bc298edc7ffc6db60f27176dcd7845fa136db85b18218479b60d2b046d85eec40213cdb860082c743ffe097504958386c17b60c3b049d839d45ab60ca71fb583a9c51d6235b86008f5ac1c812d5b8fa1834326ab72fab1f558be6a72b70801068e8cf445cb5215b86968f96e7d260e1c972dcb1446152259516a04e96e180209750720824ac1a560c6b046d8b78c1521385b85b182dac1d560adb063d880425f370bff0bdf830fc151a09ed174d4ce6e1cea0d0d0706836f41985359b858e825d416a2243107358c14458d53e9b84308fdaa5d370b1d05b1825d414a62f1b05a8839ac16d60d2b0755830ec12760efb056d831ec1cea2e60978dc2c7417fe0975074a8365460c20ef9067c8273c185e366b055b821847ed61faf1af582aa413e22c6b060082d8c17fe09750635839ac12b617bb04a883874143a0a9106968250413820ec10b9f82c4c15aa0a8519e88c9e4195d35eb860082c7412ea0e1b048d8346c16360d2b0795832ac1d560c6b0735828ec3fb60b3b04a8839d4152228eb86868383415023faa9fb5cbd945ed70e7306b98354c15a609530659822cc7e293d6b84f882aa25ad70b1d04ba82f6c1876093b073a834341c1a0cbd059a4d9ae163a09750556838745c6217bb06788b1ae1a560bdb061d824ec50d70e750706834347f570dbd059a4beae17fe3eab061f82a3413da0a531b5583a5460c20ac50ba282adc3f5e0aad05788b8c27d57178d1755c5fe4564136ab85ff830fc151a2f609555c2ffc3ffe0bf507868b0cc2f7e176705298a2ae7e56232a9855c29541a5608da9f95c2ffc7656306118798353a76570bff14698ccae155a0ab69195c3004163a0bff04ba8982c1bda08a906548fe2c16f20d95183083be41bf20cf91469830bc156e0d89057583bac13d60deb05f5834ac1e560cab0755836ac12560bab05ad82f6c1cf60a6b06ad82bec160e0d6b047d8241c4296334b13a587ff43f060a3d055e826f41d7a0e9304a28328411461faf0720832bc1132094115388f38a4e970b1d05ee837741d25334b85ff825d43fda0d6d04a885cfc15220ad504a08df4a42970c01058e82ffc60e608c50fd7832bc11460963055e87ff41a6a1fdd044282a14188a0ab1141a4fe2e17fe3373060082c7416c60bff146982adc47220d890ff682bac1dd609eb05f5834ac1e560cab06d58316c16b60807053583aec1ad60cdb04838394414aa24e119e6828441e260caf06028273c5f2a08c5047c82ba41d820dc1066685cfc12c60ad51c6882af416b217a3078c839124c170b6305ff8eecc6ee60c95067283ca411ca0c2f0fd78c3cc1a9e28d30ba287de411320ab718f1836244bc60aeb0775827ac512a0d2b0795832ac12a60c5b06ad821ec1aa60a05060e839cc1ada0b1305ac85cfc19d20ad5044288744195d30f3857e8e43473fa0c8319b14ddce17fe2573055b8a34c66e70d4f057e8e43415fa36a31cfe495ce16c63eb306788c5ce7ce60d2b1bd94f9ce18020b6304958390470e60b8907608394416d60eab056d831ec7b25387384f5832ac7865307385ff85d141a9e0afd13c64dece11b617bb1ec94eece17fe0b79074a8c18419f228d3061782adc4d6617450fd782bc47d670d890554880c415d526b3868e82ffc7e660d2b0575836242f620af10fd787f54113231e31f19894c27e670c01068e82ffc12560e1b0fea82aa42f620af1067887ebc1c82089904a08c78c79c63e339a4883b4c1daa0ad504e98d64c2e960ba306ce4f0ce67260b629619c7ffc1ca625d3183085fe414ce2e53146989f4c124d37d391888d2424fa70dc31e90839ec1a560aeb0bdd8362411520e1c92e9c2d8c3ffe38131809837f41e4e2e5314698249c7a420e7b069582bac11b617bb06c4822a41e523d929469c20042f1208610562881146bc60c0b05058242c1a160d530ba982b4c13a60cb304398322c11660b731589835225ca717890fff834b4155a0c67049387f5415aa0861056283ad41816090b06a982b4c196608b31bc9c3524135217d107844ae4e1c220ac899c9c336c10f63d93852a82a4c1839359385a98334c2ea60ad3062582e2c4a293e93910485eea5d271f45158a4da4e3ffe0d2d0633839c42fa20e089149c290c153208790bac83ba41bb13893868e83264132217590fdc829e41bb20a4304f483672562709a9058483c241ba20bd10664823241902082115094c44e10020d1d17028c2a43ef223e306404e84e1ce20c809509c347411b21f59047c830641daa0add06fa4e04e3ffe0a671809c5e34564120139104839aa7fc70801061a85fd43f8217c1046c8cf8e162a0b0891f1c33647bc717e906ce4b78e174a0a549af1cb4c46aa925e3902287ed413aa3ce298f1c342c4622) (ReplayFast.packedGroup 6 0x86307494c67e1aa20ec905424fa7e3fc60b62974fc39ac11b62889052a4ea7e669e36ae954fc2ffc3ffe26af05bc83a5460c22eef108f82d9c2ece0af904fc8329c114e3fbb1d97827b410ce0f0d12988f38c1a160ee904e982dcc19b1311f868982d8a423f0bff0bfc889041df20cf906178273c12560b2b1fdd834ac1e560aeb0bdd8246c5fde0e1d064482aa25fdf0bff04f6822a4187e0f0d12988ecac79c60a0b04c4827541dd209110ba98274417a617409777c2ffc17ca08150ba28bdbc2ff20ef9067c830bc3f5e09cf055682bc45c6209ed1537830fa5edf0c0105ff87ffc16ce1767075382be413f20aad05788329c114e2a6f0433827b41c3a3eaf0bdd823041a563cd69537c20042f120f0d102287f544a620c0b05058342c1aa6175304e9832cc2ee60af304a5833cc16e60d491c4983444190209d5114983ba4412a0e831bca4fabe1c3a38e104c44dabe625e26af9057832a4495e22410495834ac2f760aad070e492be17fe1fff05b38ecbc2ecd20af85ff87ffc5a5e0b67159785d9a765f0aad1f2d4acbe155a3e93048e88824496d2d2f84ba8890412c2092b069588dda625f0c0105ff87ffc12ea0cb7055b8249c1c6e0f0d1a048dc2415ae27cf1990834ac18d60e6b1be78ff3e1aa21f4105484df3e11b633cc93e7c339411ca09d713a782f5a479f1fff05ca8841c1e1a20450512832dc124e0bff1b138b41c10021789051287f141bae253106058282c1aa61753065982f4c1a923a4f05e08320414623a6493a7c7de4113231e312f14cd3e17fe1fff0bf888f9c7002250f06a282e54152a358f041f8219c187e2a4f1d27c8824571d2a4f85e0829842f1e344f05088b4a2689f384f05e2836ba709f080104b887f141e5e2087064087f446cca36fb06844ae3e18021fab0735835443e82248e9ac7c2ffc13da318f181b833fa631f0c011f878f23c3e82388f0fd5839ac1aa209e11147c256443f53c8f9e6b834ac3f56248f876c83b82711f0d2b04758386c70ae28b69f87c300412ea0921059082aa412360b1b079583aac14760b3b19c84943e3ffe09751f2b8e5dc13da0ca9041f8219c2ff2280f05308dc241ac23f770495834ac18d60e6b1abb4a03e1802178f056289ddc7eee0a551efb834ac3f560e6b1f4483b827bef0c0105b1824ac1e7624e107208cf34109a0f13054983cbc128208c10fa082b04199e0d51193c825ac67a20f2b056a83aec119a09de9fbbc300411b63a17056d49dde18020a8111048cdde12ea23778635839ac11b6357799f3835424aef0c6505484e5de18021fff123b83a5460c217f9057c82fe4158a0b6704338329c7d360ea711db8e15a48ef30b7181b87ffc7f6e351704334fede18021fff06fe8fadc1e4e0ac512db88ede1a561fab04f082a041bc125b78fff8e15c5bf60ea71fb58329a7d6f0c011e5b828742f760c7b069583aac682e3cd69e5bc3004482e3257125bc2d8c11b63fe0945bc37c4155130b78fff8339411ca3037141b8219c1d4e0ca70fa28fa6c1e4e25e106958300412ea1fab161b82a046e42097b06bd83cac195617db069d838ec786f0e7510dd4b0de18020ce105908bb5c6e4128379deb880da606f20d7041f480de7bae0daf0fe78fa6c62ae178e9debc7d14158a0c8f1a048dc227baf0c01146b8f35c1a561fab18ab83b8443af0b211e908bb5e12ea097b06bd83cac19560d3b071d8ce4279af0c0104ba824ac1876093b12ab4a35e18021f4116944835e163a0b63058183c0c6c820d0d06fd834ac1275235786868383416860b21059a4955e1c820e7505908383262af370915808dc827caf0bff0fff833fc2ece0c3f04f689e5a64af0d2b04758386c422e0aa90540837c270af0b1d04ba8386c17b60c3b049d8f5ac50d52797860082ffc652e0b79074a8c1841df20cf905628273c185e3f3b0b9f834b41c3a2e310bdd824841a562d6a994bc2c7417fe0975160b87ebc3e8a3517067283b94185e3e9b06a78dc24165608ab0795832ac1a7609fb071d8ce6a6a2f0c011c2d835443e823fe7108bc300412560e1b07208248415513a17869583aac12560b6b1e0bcfa241c812c1784728905a682f0b6b1f444905e1802385b06a887d045fce3fe7869589f9a5fcf092b070d88d6a4fcf097506358236c67cf33cd054848f9e2f120bff0fff83c34408a260718308f63418160a0b04858354c2ea60ad306598262c10960db30459835245d2609a91e5383514102a0cc5052988d9c2ece0d4f06578b59c3f5d2367993388e9c42cd2d678472829846e120d6104958e96c4a5121679a048dc24129e1f8f1f49834b454cf0d6d048e4c99e10021fff05b38fa4c3faa31a70fb688e9c3f1a0c6706e6834b418120e71048e8320418da2b9291d3c20041cda17d1070482b241ce20e1106404c69e10021fff070e8287442b6369306368319c1902083115c94f29e10020f0906e88929e61c20c809c53c2ffc3ffe3b27067f82d9c1ca6178d0bfc8df82764f26fb06a282e543f2a0a9513e38809c4c4e2127130383094484d212785ff8d7ec2f1a3627851282ada4c4f0bff0fff8f09c2ece0c8d04334f09e17fe178d0546830fa484f0bff0fff83c9c2f1a0d4e9013c2ffc3ffe17bf0bc68299a4f8f32c70fb6827b46b8e3e4705ff8a41c740d35c79d638e81c7c0e0b510735834ac1cf60c2505ff8f4841a9d3ac78bc48931c1ac532c78bc48358c680e3d8706d68931e175a17ad04718377c1e1a31470412827141a6e0baf0fea825c41b9a084b06258354c2ea60c0b05a98f632628f084f17238f91e144a0d369723c2ffc3ffe086110228d78c1816090b06858354c15a609d3041982a2c12960dcb045982dcc62263fe305c885fd4101a083506a14f61e2f123a0712838b41c178a0c250fe28323c2f1e088f04b883c343faa208718a485ed41816090b06a982b4c196608b3174983522410f178904a987d4c1aa608d3069983acc1a9209a905e8824225a0f0c25051282b5a4a0f0bff1f038a41e144a3107959082ada420f0a25071b4f81e17fe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3d04e687db442b55591878697784168d459184b9835cc2ea60ad30519833cc11660f39050a82a94bd230b3107845ba461d0609e912ca8a9441671669194af82a1a8d23744131e09b444c02209d50fd0824441dd20bb5066c839cc12e60d530ba982c2c17a60c8b07258232c2e821789068e8358cae2209ad0bd6827d41d064f11851a83672ee230b9305f155c4614ea1789068e8358c2ffe0a3523a0836741d0609dd04fa833241c26096cb688c20042f120d6304a58352c1696714106a985d4c11a60da10699839cc11e617b3075987dcc185608d917028288410421fc105ec82ed42f6a0ad50bba87dd41e720a1506f2826941b4a0b092c109a0441a920be3067682ca2d0230bff0fff82fdc153e4080b008c2ffc3ffe71e107568265c17ee08ef054f826fc2f7e0a6706ef8a57c1a6e08613af09508415aa093f2ef0d900413da215aa6f0d1784100175e18696824fc15aa5420a2f0c254c10960c8134f0c39c41c6a0dccb8f0c30043ffe476133209838415426aa125708379c1aee17f704c082c9c144a0aad227052b86c5c20e9f055694082c5c30c010fff82ab49f8265a1068b836042f4e0a252270d8a0469c20d2b145885fac2e9250e18bb694a02c1c30d1d0fda85ed41daa0d9d135d83cf41aa60e73046c51d8617fe62a1055082184512a0ab5065a8254c16a61f5306a985d4c11a61f4b0625830accd424fc1373082cdc19ae0c37065b82adc15ce2a5f1f498f77adcc30c01068e8358c3ffe546132d08345c1d3e0d810bd382894c50234e1069585ec4516217eb0ba499e84494154618600834741ac61fff06f385fdc13020b27051298a0469c20d2b0bd88a2c42fd6174935e099e863eda17cd07518284c2eda0be3048e8268c10f60d9d065583a0c13d20e0704ee8308c12c565a185ff87ffcbf825021152f93a8416ce176705128fa4c4bca091d368085d229d4328f1182088a04123966a185569aa828d433bb105ac8248c6d616aa18fff8335c186e6c41049358a8610021789068e98704a8420ed5056a82dd42eea1f75045a83674dc420e7304b98354c2ea609530be9832cc2ee6098b04258332c3f960a3306d9833cc2f960a2b064087e341b32752106a482dc41c420d2906e65d4861ac609a5065c83ce415d20bd9069882c8c15920f15048982f8c13460c43045e5b88610021789068e823646c2a0d99059e832046b260b53066985d4c15a60933062582e2c11e21f8d049482732a8430d1d05da8cf44146a3dbaac10c2ab41a5a0936a410ccd3c714d702184ba8f212a0430bff0fff87efc42120e66afe0c7ffcb4020e26a7e0c2ffc3ffe0d7704b785fbc1b4e21090feb5af063ffe0b27066b82894494163c184008347418160d0b06a98274c12a6094b05b98a25445bd79c1846c82084938169c197748352293830b0938e0c3aa4958151c1859889122c38308010bc49cb041ce60d7306a982b4c12a60cb30459832045dd230e12560c26a41a9172c1840085e241a3a2595046c836741b320a35059e8c2a419020bb504a987d4c15aa17750fba8354c11a63593047983acc3ee60c7105ec83524ce8309a5079c51d061a3a1fa1048883ba4176a0cd9051a839cc12e60d9d06a985d4c1d060b0b05e98322c119609dd053a85d04189a09f4b8a0c20041296174b06a98274c1ce60ed3144a832041dd20cd8b320c20041a3a08610fda85ed41daa26bb06a9839cc11b20f3d05108ba0ad8830bff065b8c41ae8830bff0fff8e77c15420861144a8254c16a60cd306a985d4c15a60c0b062582e2cd7020aad065b82adc124e0cd7061b8ac82d7030c010fff93a04de020de706bb82fdc2fee098105938335c144a34e1314085ec451620d2b0bf587f5469221749056a892843f1a1f6d06e653a0618020b1d0fff85d541a2e096f054f83a7c2f4e5481061b54a067142091cb140c25d418d60e6b057585eec2ea23ce10548552063faa3491056a828943f1a34e10bd88a2c41b9a1f6d1f10502062f7e0a671084834dade030bff0fff9d4041c4e0da7073382d9c2ece3491056a8fa4c18ce091d320082db418523b26b680cd1046a423ce0ba80c2ffcb40259010fdf88424166d590185ff958042fde0ab705ff8d24415aa0a250b9f88e44608228f13c005580642121fd7065b9c804c4015a0185ff8255c42120ae6b900c30a416923b26b100db004155a0d2d1648824dad80321091a4882b54126e64019f4989794f003091d05b685d22d00308010bc48347417fe17ff0fff8fafc72fe08cf0bdb87e1c159e08a704e78373c199e0c690bfc8394c1e1a20451c6f8302c12160d0b06a982b4c13a60cb3063982a2c129608b305b98c44c72be3f15130383aa416120f090fd8824a414520c8105a087d642f320f3d12bfc34f41819397f85ff85ffc3ffe08f91cef85d1c192e0af7068f838fc17be176f0bef820fc10ce0c3f063485fe41ca624bf04ca8f8fc4bbe3e9312f285d243f9217a5048e83cbc1a5a327904ef82b546e7633d090dfcf05c16a13ebf8bff8aafc11f239df131385f7a557f0bff0bff87ffc159e08a70bc68273a497f28bf0fc38837a517f0bff0bff87ffc11f239df0ba38325c15ee0d1f071f82f7c2ede17df041f8219c187e25df1aef8c0fc1b5d3e3f861482d24753e355a931fc30042f760c7b069583aac125617eb05b5839042e920f1106a84c0fe178a3e931e0a829543eca08e50fe78f77c1a5a3f3b04ef4f77e123a2ddf9cf28d1026bbf2f6b1b0a4977e52be0e369cefc20041a3a0f0d10228e37c18160d0b06a98274c12960b73116fc965411b20cd906ce83ba45c8138df84008b524666130df8fb28885241bf0bff0bff87ffc119e17b705678229c139e0dcf066783c34408a315f1cafc3b5c52bf0aad10844c57e4c0e35e3048582b4c11662ee8932fcadc41d062764952fc30a4169238a6912fc26a451c13c5f846d8295258bf0c9106a84d17e2f12339f17748352460bf0eb316f28fe7e19660eb306a98234c1ce60b4b18894ce7e1a6608b306a982b4c12a6094b06b98c44a533f) (ReplayFast.packedGroup 6 0x2b95203487e341aa675a906998312c61c21753055994aa2c6d30d1d0bde87ef41b395d6984008252c1696174b06a98234c13a60d33075983b4ca5526d28b8b4c5ef43f7a2094b0b4ce3541816090b068587e241d520d5305698274c91520cb3063982a2c11660b730fac8fc54161231130bcc824a41452083512bf551a61e1a204507868d78c4c0e090b162a8fc22e0d32c5f0ba4541a611ca1748b034c39b415914069868e8262c1096094b06ce87e34eb5157a9840085e2412220d111d0056ea61dd20911049c52ea63eca0a54b9d4c262cb3520d8ab1d4c5e2c3f160d530ba9832cc166651a8bad4c34741c7a093d05e6516a612960b4b2cd4c354c11a60d330759946a6a5520b08b0d4c20042f120e7106388352419660eb306a98234c1a661f53369456aa617420ea1064052aa62ec231d0b954cb944a55371c10bc458aa61a563376a154cd0246e123de0ae54cc54414396ca9864082754d15174a998ab8f782a953370905a8592a617fe1fff044385e342f8d68a98fea826d2915308010bc48302c12160d5305698254c196608b306408352416822448a394c37445df6225ead94c23e4b4516b2984a582d2c1aa608d3069983acc1e120ea913c05b4a61e124d29841883202ea530801068e832cc1d660d530469839cc3ea60b4b046c89654f45141298400834741a6608b306a982b4c12a6094b06b988b7af4532e4106ce568a61e6a6c293c1483a5c1bee1f6f064f836fc14fe4690b614c38943fce0e770737837bc183e4690bc14c20042f120d1d33b882fd4ab920f01044087d4411a20cd10fcb8215c1aae0d090699822cc1aa60ad304a5835cc121608d912ca836741e7a0bb5056a9d944152d55c9840085e241a3a724904aa8355416aa099d048b831bc113e0b9f0bcf8297c1c020c9d05da8302c14160e0b04858342c1aa61753046982b4c13a60cb3063982bcc1b961fcb06798322c101608b305b98236419b24f49041c830e413ea2ee906a4826a4f5614f498bc482ffcba9266490688828e41a920ea938a482c2412860a290438838a4ac915d498bc48358c13060e3905f19c5241a9209a9078485f44eca20b1eb8a4c5e241ac60ea90bb282c24112a087105148364cac930c790bcc599262f120f39050a8269416120c7106a45c92610021789068e99fc4df120e6906b4829dc13ee0cd90739825cc1ae60d530ba982b4c19660cf304599a7041a2209a5049c5be262f120d1d06b192824db125589048883ba419b209730ba9833cc167209390601824948d216d8986b18378c1d7e4690aac4c20042f120d633c44824941dde0849062498f04cc82628905da83b5415aa17750fba9b8248b220d53046c8254c1966094b06408366463016289ae44823644b2a7c08ae44c39cc12e60d530ba989aec19e60e8312205e22610020d1d06b191a4410060c03062b82274f6127c09046c839cc1aa6095306599a3c419017b0984009b8241aa60953065983204aa1208b305698242c176a0ad53b2882cfaaa1308010bc48fc241a920d1104d2826a41e720b090679820842ea60973046c5b82618660d3304798302c2f6a0bb50fba82b54df620f38a504c5e241a3a0d6305928240c8d217c09840085e241a3a0d63079e82884e2820c8106ce8ea0412a61f5306018240c1aa608d30699823cc1d662ee906a483444ce8167f1840085e241a3a0d63074e87f0c10460ce3057185d5c1dfe4f7130f88354c1a660c0b0bc59d9443e7e0ad50526839b458a22ee91d00587c610020953065983204d1e254f1046c8c9e45c0a0f19074c82abc145e086f076287d0c3eca0d790fcd834ac11b60dfb14ed82952a9e30b7304e98342c176a0ad52bb85a3c61002178906108288411b20d730569822cc7e124e70a7b8c27546e765771bb2887cfacee30d1d06b1959c4153a0e9d067182b8c1aae0a3f07869d5c4466226e319588302aeae308010bc487f542f6a0c0b04858342c1aa60ad304e98254c196608b305b99e70419014e7186a4826a416115671840083474946263b133d8839cc12e60d7305b98354c2ea60ad304e98254c14660cf304598342caf620f0d1c6f87ed446620e6906b482b54df620d39067a824e2df630a15055282694bd2157b1867b964c2cf630801068e8236419b2327912ca825a41dd262b0b1d8c20042f120d1d04aa8355416aa0c6f044f8247c176a0f0d06058282c12160d530ba982b4c19660a8b0645822ccb5620d490688826a415ea7ab1866483c22b5631789075482c24145209290bfa58ac610020d1d06b1964c41e1a39df12718300c14060e03048183b8c2ec65d3105108320412a61f5306a98234c18660d3304798302c14960eb30fda82b54a6620d1128e08d602a66317ff389883ce4134a096cae98c20042f6a0c0b06a98254c15160c810fe087fd2b2630b6f0fef8377c72fd71318400834741ac60f3d051083204e282095306ce8354c18060e030fef8222c1e1a0ef4a518c20042f120d1d07808220411a20cd10fcb8225c1a120f0d0699822cc1aa60ad304a5835cc121608d912ca85ed41e7a0d9cafe8c20042f120d1d05ff87ffc8d220be10bf087f841022094907838321c130e0e4704a38231c138e0bc7334882184dd22565106ce8252c1a960d530ba9834cc1ce608f306058222c2f160bcb07798336464f20ce9062387f144bca3c151f499534415aa1f4706969d944ab220b473a68c7f542f6954d184ba82ed4692217d505a39d9443e8e5e5125a88287418da09f506418260c1a460a4d076682c243fca515105e189e441bf54b5184f685d242f4a0a5507329f944a2a20bc306418f48410c60f39073d828541a560f0904ad8274415095151842187d0c18f20846bf28c88241bf55e51870e8247413da2ddebb28c34b4bbc15651868e828d49f220bb506058342c1aa609d3054582dcc11b232791854826641a7a0c4704238291c3f8a1f6512f28f05414aa17a50ba48ac846a2e1f6d04f682834168d4f91868e82b543e8e0d2d2ac885ed418160d0b06a98274c1316084b05b987e3411b2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d52f8282ffc8f723491119882ed41a5a0a350b9f9d3e410620cd9058a87de41e1261a9069982cccb1d263a906a985d4cf10a0bd3056685d0411ea0e4cb722c200417fe0c8104a987d4c1aa608d3069983acca5520b090784988e41a5a173ebe22dc814145a5539040095864830a0d5929fc8354c1a661fb306058222ccb0a6641078693e1414426419187053e1610021789068e832043ea60ed304698274c1d660f0b0ba594aa414ea0b090784831c4b87261c13dfc8c402cb0b0801068e82754168217e905da83c241e7a683929545061610020d1d05ff9bc14140209d523dc8d244176a0c3f079e97c14850a58e929748c804e5d1428584b882264a5f21f6d3c428354c1a660e733bf482c22f10b17890fff820cc19660bb30bc894aa41a920d65059457c161c224728b782c2004f60a08210510916a4e7525be8bd82c20041a3a0bff06408254c16a61f5306698354c2ea608d30569834cc1ce60a73062583acc17160cd9295487de416120f091774825c4c4724e390bcc87e34187e0b3d079e827343eda52f8b502c37a417d236b0b902d93e4145a53f906a9834cc3f660e730445954e410021789068e8236411f20b15078482d0461c20c810fa98234c1d660f0b1774938e41a925c39053a9efe6199208c9060c83b5415ba09f4a9fcc254c1966098b04258252ca55263692b0c9bbe43f1a0d1d05ff91ee44a620c3f297c87db4d3c24de11c9d85fa49e216ef984008347415aa6e79045982b4c12160bb5071a828d47bc60c80a97cc30041c3a17bb1ea0898fc1a560a811e6b5d3e61ce672a924bc593e6145a5fd931b487d641ce60d7306a982b4c12a60cb3045997fa2bef30d4904648332415e97779878688102aef30f0d345459de615ea1f6d063682872b6f346190bc35ade68f723490a5bcdbce4147e0f0d2bdc58de6155a0926a1bcde0648f7263691a48961629af30b4911405d5e64d5e1748aabcca97c79c21748a2bcc2ea43f5235e4acbcc5f141711697984d282b2292f30e7306b98354c15a609530659822ccdcf30f090be8962e2ecf33279057482a941ce628e904b9569e61002178904a985f4c19660c8106a483a4477a15c7986f485d02d8f30aa105a8531e610c20f0d3fdc551e615aa70790bde87ef4c6d22095061a975a2e0f32045146987ed454aa44b8bfdcd7f648f721fd531b485ed2ef73295f057355ee63faa17b523dcc302c12160d5305698254c196608b331dcd4aa4817143b986008347417fe0a110fa08a6841c820d8305e083c7415ba57e8b4dcc3c345c8e636904a58352c2e960d530ba98274c18160c4b076982004d3c26ca8bd5cc300412ea0b491fe752ae6145a0c2d06af54ae611f24690b15cc8f3c625d42b9b81c82d8af973178904a987d4c1aa608d3069983acc6f2544b9840083aa4a17158b9840085e24a5520d49285cc3c247e124d28a05cd00e410017f3985e083202be7361a905845bce617ea7dd8a79cc5e2415d20aa5193c8adc41ce609731fdd8fe7c1aa6175306a485dcc19e60d111bca5b4e61b5217a91af25d4e6b5520800aa9cd7f64c6d1653986009a4e4198208c105425a4e6dab2319ea49cc34ace27309752b6c544e610023fbb3a94904a4190252a91070538e6145a781931b48981acc730801068e827a41dd22d40b51cc5ffc1afe364106348fe02c4731ff1040485f44c3515c39840085e2417a21fd11d00550e61a3a1ff304a58367417465038b41cc3acc7ec20d9cb81cc224c1239503985cc87e12c073092d1533500e6161272e91d0957f661002094b05a585d2c8b520d5304698274c1ce20d33075983b4ce5d20c80b1ecc300418220d50beecc30043ffe3e9312f29176418222d2904435176618021fff236c83a0417020e2704fe837f47a420e7b2f6cc34acddb31fab07359db661dc20b50ab6cc31ac1cd63c84a36cc7ffcf1b20a2706938269c174e0a6706b387d9c3ffe74d90fd382ef4b0b174d98456953661c3a091d04f688a02f1b368d904fe99962d1b375590ba48300412ea3d212f0c839ec12f60d7b11c0902641a560f2b065582c841a0e2e9f069d838ec68820c95073a9646412395d5992a898da2dab30b1d041e82462eab309ed22ac822b41c394559860082d2413da715910eb8ac82e2b30975372c834ac17b60c3b049d8f0dadcb30c010635839acde327020b32cc300412ea25e51e90839ec12f60d7b11c0834ac1e560cab073585f6c1a760e3b162f839d42e9209ed11ab56166ac325c990fff8fa4cd53235db1e90839ec1af60d2b06558236c1a0e081b0ba487d2410ca1fff0bb685e0c123a0a1d0749834b43eda0a6304518319c14aa0aa71a2f8399418620ca7359487d941d4e097139d483424a9320d3306a9820cc19660bb30bc894aa416522780b54cc7ffc114e0dfd2d9483c9ac5330e7122d49cea4a9315c99a154942642f1e64993400552661c6a5be8b24ccf4841cf60d7b0695832ac1cd6081b3834542667d264f19204cc30046812201310df5bc667d120b50a78cc300412ea201312f282d441aa21749059082f242f92091d1990834ac1a0e3d2104bd835ec1e560cab069d838ec1cea5919848683b0c533d491984f285e8c3eb60cab0603504661aa60d331774578667a420e6306bd88bc412395619861482d2490414619847c97f42f4330bff0bff87ffc16fe17f904b35486617fe1fff068785fe4164d5c1985ff87ffc110e17f90be355066b6520eceb20cd4aa460e25ee8bc0cc252c1696174b06a98234c13a60d33075983b4cbfd352a904009cba4494d77e9858a83362afd331130fac8336495d21798adf4c5e241a3a1fff2a3497ba461c20d3304598ce7c1aa60ad30be9820cc1096090b05da83b5415aa0d9d0fc683664d3c20e21069487e42bdd30d1d058a94aa419660d5307398302c11b20bb506cc8e9c295d3097119f15cba6bed21788a974c5e24b1d2225f17748352419660ab31fcf8354c2ea60e7305399fda2b1d30d3304598ce7c1aa60ad30639835ccfed317990fac57da644be69c0b7b4c3b5415aa) (ReplayFast.packedGroup 6 0x8ad13505b7d616c60813060082ffc3ffe4e75053483b9c1bce09770bbb82fdc141e0e0f068783c3c130217810593948641ca6178d357a82184c9e96af5ba7a87f348f725fd906969e3d285eb0f0d325a5f3d699ea0ec30632836e299eb178305e15d3d689ea0a2d327ac27f411ed44f5a3dc9d5d2f1eb0ef73a7c9c29410020bbd04fe8c44c11ee1fb7056a98394fe8a2c5105da82bdc190217d50fa1820c42fd237c9066c97c1414220b1530d485d046df60b08babac2ef413fa08f7307282bdcb2eb6ed9069585faca9b2087b063d832ac1d56086b05b59db629ceb0bff0fff9a1d43ea209e7040b8245c132e0c57052b8255c2eae1f5707138394c2f1a17f904fe83c5c10c20a2d263c9f764192d687585ff87ffccd6a0a2706938269c174e0a6706b382d9c2ece1f6704738394cd76a08612b5a5aed6177a4db4a5dac325419ca1f650ba4828141b620c84aedac28b4aa716db586b683a4a9b6b7eb504fe996d2ab6b1f651855596d63ffe1fa7051698c9416f20af904fc8329c114e7595289c5fad63ffe0b0d04c68989c896a1fa6ab5ac27f43f4d66b585ff962d4161a2b0d10138989c2f1a086104ff8395c121e0bef042f823fc896974b58fe282a8c12c564b58716951e2896b0a2d3fdc5e2d61e5625f4ac5ac294c17fe7515329a9c4d43f9a5e3505ff9dcd419be08df33125dcd617fe473504fe833fa8e6b7d350bfc82ffc185a173f3b6a839ec1a5617bb301c5f4d6aa6a348904d5836ac2ef676d4aa9ac8e04eda9653585ff8303c121e0b0f0fbb85fe48329713585ff9b35415420ea1371a978d6ed2a0dfeb71ac2ffc8c6a0b17042b973541cad463585ff9eb54c06a6ad505ff9b0d4edaa23810bfc8217c2f7e7434b61ac2d7c143e7435ba9c8254c16a61f5306a985d4c11a609b30bd983accffa9603585ff827bce5a97fd585ff94aa4afaa0cdf046f8baaaafab178905ff91b5419fe76d5073d835ec47020d2b065583be419f217bb040d8273c185e0e1d048e95364c0721f6d0636830fc2e7e5ed506a495ea42fa26978af6ac2d9418e20d9105945db56163a097d067e87d728dab17f928ca5eb5617fe62d5356ac33fc2ff26a38b96ac2fbcb9aa0d6eb16ac2ffc115a2eab066f573562ff23340b66ac2ef4b52a17f92c6a82c5c10ae0b5720ca56356a1aa179f072f90654143d50d5afaa85f0c1dfe4195056f57d5610020c0130ca827f41ade0b5f0faf83b7c11be6995054096954190209530fa98354c11a63d21069983acc1cf60b7b177494aa479020d2b07559c2941e1209db055d832ec1abe09d105e889bc4109a0d2d0fa682a8c165d5a5586009bce47a420e7b04bd835ec1a560f2b0655839ac11b617bb068382eec103675950be782d441aa20d2105089265416920ce5389c8a964679a0ec304ca87f1418c60bc5074982cbc135e0d6d0fe8825c41abe0d0906ea82ccc56625c78bacacce7c60be72e8b2cac236c14aa0ba50bd29c4e2d32b4fa50600526562e9217c92e5454656d4723340b0cac2f04ad294195924085dec1b5609ab1a4488e02ed2b09fd076f55a56180209fd076f8237c9f495a9585ff827fc1bfe0e5705f78217c2f7e08ff067f8337c163a0bff04be833f43eba0e7b0bbd834ac1b5617bb04d5980e46912173f11c09d3e416f20cf9258a8236419320c2ebd8ac3474167a0f3d0be652c5617fe0b79077c833e419b208d904e7830bc15326638ba8ac2ffc1e6a08612d0a83be419f217f904ff8395c121e0bef042f85efc11fe09cf0617828b4aa72339f1fdd8fe7cc7715a1584008347417fe68150734825a4181e090f058782ef43eb20b7304e98342c145a60e5379c833dad02b0801068e92b14d3ca095506aa82d54142e0c6f044f85e7c1cbe0bbd051682ed418160a0b04858354c2ea60ad3065982a2c191608b3295483c248bca6f39048f517962f120f0d2d5897de2d3cb0d63277285f0c19c60ae306ab83bfc177a0a2d25bc53b961ac642e5040183b8c13c61f97057f82ef4145a47b930729bce43fbd42e5840085e2481ca08d106688215c16ae0bbd05168342411660ad304859bce4112e60e587869d34281cb0bbd0bc48358cfb4a09250692827bc103e1f63051697e94a0ca09d51e909bce41cf60d7b0bbd82dbc1a560cab06d583c343faa34912a62839ac11b617bb040d826ac71aa0c0b05058242c1a160d530ba982b4c13a60c730bf98272c11660b732432824bc3f8a238106a89a1943e9e43b905d28324418da0a550ba4832a414396865847c98f0290cb1fd106f482412a0cb0801064095314de720b6eafd2c300417824fa59e90839ec2ef60d2b06d5839ac135621beb5d2c5eec18f60d2b075585fac16d67068bed2c5e241ac651a506d682eb42f5a09bf063f8292411c60a2d34dc9bce41bbd51a585b1964943f9a60a5060982004f03247b90696822fc15aa74f916289fd14176a34910bea838fce14a0c811889820c42fd20e2f2f82833643e860b151be497ce414222efab852c254c82327cb8b052c2c7416c6561931928340c1106364106fd82fec1a560f2b0bf585e6c2e92541904328a552c64b08010bc4834748d8a58590500827541e1a26070fda88114c2d15925b7e28250413aa46252f128fa7c86f26401255c57896b38a5625071f828b4d6f15625ab0c99896dd8a4ab8a312c3004163a0b63058183c0c6c820dfb0bfd87fec1a560eab06d5824ac2fd6093b063d85dac1c82091d1fc082c841aa2090d0be4820fc2e920c29271c5bf16163a0b6305169e71414ba0d0304418d904ac320dfb05fd85fec1a560f2b075585fac2f360c7b0ba4824743f9229552a0c5e7167d3e46c4ace2c27b41c3a17bb063d8f5041a560eab1e6b82dacad896ec59e90913141cf576c5b78c83002ad8b0c011f448f5028d8b5859040083c34a8d22814a562c2ffc13fe0dff072b82fbc10be17bf047f833fcb18a7c44aa62c3c34408964c58bf5913161a5678c58bdd8a99ab18b1fcd2a9c98a64dc8a574504ea85fa4fe8b0d1d3c0c91ee41b3a0a3505da55d16dc8a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38010fff99cf4d67a0c1706d3828945de22ff0b39ec7ffc1b2e0e67147888232d67b0bff0fff998f41c4e693d0bb350cf615d609eb0695832ac2fd6087b2a6c554f618021fab057582b8412420988b49ec2ab4144a3d211f4989794765e0e7b048e834ac15d6715d26bc9d5e2cc7b783d391e928f2f47b1feb079582eec62a14a3d855699972e47b22410495822ac1a560cab0bdd8206c155a0a25048e838742eda445cbc1ec2ffcef720956b41ec2ffc3ffe08d7055b82cdc3fae0c3704db820dc1d6e17d70673822dc1a6e0e8705738249c150e0e533eae85e341e6a0bbd159082a84b9ba4add1e90839ec1af60d2b0655831ac1cd608db040d85d2418525add06a2823142e8a0dd705eb8239414aa0ba53d5c56b7686ba6659315c52b763f9a3d21073d820b41a5678c5049b57376169248dd29ae87f34105a093705b68f484123a2231073d523761a8a08c506eb8f484402625e50bd2839ec1af60d2b065583c6c12b60d071a208228c1d267069329c54d7686ba0c91169450d76a5720ed6beaec2ffc3ffe795d055b826dc146e092704c690652f2bb0bff0fff98574ad6a1766b8aecf38440e20d88b0aec2ffc561a4a5d06ff8337c3ec20cad1c0099976144a28f118208fbc44a12091ca52ec394c155a0a25147882474a8ba34e118208a2c44a121748aa2ec7d841dbe2108a22ec5d2419522d2eac2ec2ffc2ffe1fff04bf82dfc2efe1f7f066382b1c172e17970ffb833bc15de099f06cf832fc157e0967079b821a418a617ff2e1682c34171a0e8d0baf85f7ca2da0bbd394e82894690a0c0104ba8cc841a560c6b073582bac1ca20b8907608bb941521669d910482bac11b60d89052a83ca46bc9729d8400830042ffe1fcd10a082894522a0f2d0fea8302c14160d0b069f8354c2ea609d3056a8254c196609f30ff982a2c12961fcb05e9828cc1b661f8b046582dcc512a3495070290bb43ff231131f5f820bc174a5ded1120917b413a20ab1072082f0419026fed069585fac1c360dbb0ba485ffc522a0f2d06058282c1a160bed069f87f541aa6175304e982b5412a60cb305458252c3f960a3306d987e2c11960b73144a8d2541c0a42ed1f5f8c44c105e0ce522f68222415516fed868e85ffc1cd608db07288295414220e650fb285d042f5e17e906ce8266417460b84aef6c24ac11560d2b06558236c103628a4a2f6dddb49dda0a55067285d242fd6081b0695832ac12b60a5b05028d3529ddb08db066d82b6c1a560cab0755824ac2fd609eb05b585d2463ca0a88a176c5ffc122a08150ba285ebc3f4a44ecaa76ca9bc11da51aca276c20041802178932b68890486da0d493bb68274415626069072083844fe71776db5b6834ac2fd61749047282bc468896b6d85758256c11b60a8931b6cb35414a9436d8bff830a411da174926d685facab6a082eb2b6c24ac11560d2b06558236c10365069052a545b6100217ff0fa49eab41a8a0e15048a82f94102a08c50ba2822bc2f5e17a5335687f341e5a5e2d069f87f54522a0ad506058282c1a160d530ba98274c12a60cb305d985dcc15e60a8b04a587f2c14660cf30fc58232c16e628951e00823b4935a0c812cd682b3c9b5a082f0fb28295411b62cf13096536b61ac60d911d0683034412a0e433896566b6a35a0bd92dd4526b61d220b710594546b610020d911d068e24c412a6639064083a0c12220cb8b356cd214641235d4bd56cd214b45a1fcd2f169b2b4512a3e15070285f142f4a54acb656c254c1aa60c0b148a552b61ac617ff34008e614a98a1fd530728302c14160f2d06a985d4c1a7e0cb304f987fcc1096094b0fe5828cc3f1608cb056a8f0043ff231130476820bcc25a0a55073287d942f5e177106c285f34f62a692d86d188254e25b0be305368a652c25b0adb075582dac5aa95e2d8bff87ef42f7a3294bb16c20041bd26a050640830d448295a2d8512948b2d45b0801160a83202e45b09111928548b666420d2b073582bac49a95c2d85de950b4154226851882550b6e05a1fcd1a4a85f144d0a340912f29ff32e05b402d05128b0245211402d85a48ac22ff9b22411f7857f3617fe17ff0fff85fc4158a4ecd20e69b7341afe0b7f0fbf85e5c101e0aef06cf9f736157e6d3904b35b73617fe1fff063482ea43f520e2705938369c2f4e0e6705b3947362ece08e71af2507362ffe1fff0443831a4158d4ecd860082ffc2ffe1fff3666821041882088705638371c2f8e0c27325497064b99b201331ec5b3361002178905ff85ffc3ffe704d04808340416020be10bf0820441c920f0706438261c1c8e094704638331c1d8e09c705e387f1c104e17f9072985e34177a4d4d05508218466820d46a6a6dc9343f9a794d352696de41a8d794d8456834b41a8e3e930fa39996415aa0b47307283c3418160a0b06a985d4c15160c8b33bc9dde2b49b09ed07065a9364902087511c05c93613fa3d2106a3839ec1af60a2d0695832ac2f76081b070e953643eda0b473bbc8e104c1c9704d85ff85ffc3ffe5d0d04bf835fc16fe177f0fbf82e5c2f2e1ff70407833bc15de099f06cf832fc157e09673d0c9e634161a0b8d074685d7c2fbe0861225a5e6362ffe430d0bff9f434177a0a2d0bff825d4692a0c530fe28804c4bca3c151e90839ec12f60d7b05bd834ac1e560cab07558256c1a760e3b072d839d48f7260e50bef9a2341a7e0aa337865a2362ffe74f9056a93fd4176a082f0bea87d0c12196f0da986820bc3ef23e9b3aca85ebca2720acf05d29c1a411ca0a54a986d2ed4ed8a6594a186c2184fa1b09fd0baf5743617fe1fff288685fdc1d3e0bbf0fdf839fc1cce0e530bc68fa4c4119510d860082c7417fe1fff36fa839542eaa1f55046a8385c1a2e0b770537825bc153e1f9f062f8257c1b021f810bd38394c2f1a17f931fa9c0343f9a08ad06968387cc01a0f1eb806c27f4b7ea0e1eb006d0bd4e9f20d1f33fa82f3c9feb5db53c0c9c294622567f58fa18c7d4bdb2093aadfac28b4bb6a47b93072965d41a3d63f58550821841c3e) (ReplayFast.packedGroup 6 0x469339c9824749726176d2dc9c5d24927217eaa5c9d0ae4f52573938bdd87eec1a560f2b0bf585e6c1ab60b070ba49164c19222f8ca2c9c5edc11f27e931bce8c47c110a0bbd043b823148d217e9385de91a442eda0a65046283a4c11460876a349c2d24a6457a938bb6831941ada79c306dc85d2464820b9aa149d324c190e42a93e918361a99270dfd3e9182d3c1c9e0db704278313c1d1e17e73f8987f3442120a2d2a915fc4e9e2634091120928f29e27552338b183514122a0be5040a833147d2625e510098223cd8c61f8f05de8f4841cf6097b06bd834ac1e560cab078d8256c1a0e0bbb330988e04a9b20aa1043199964ac3217490bd2994e463a966138bc79684c15424a12ad09c5d4454be4994a509c20042f120ad52bbc8302c1416090b06a985d4c15a67ba2aa09c2ffcd0260cff05fe9bd8c11bd681385ff85ffcdfc643e30bcb8255c17fa7ae3078b5bf8e18020bff0bff87ffc10820c4106088221c158e17c720e6992a45bc20d50a1f1d778cf5c6214caef1cf43414a60bff0fff9178c18be41e2a2f1dc78c3ffe0bfd047b9bb8c3f4d71e385fe8387aa3c71749180a835ea83c7176706348ac34e8c56ee386348ac34855176e385ff85ffc18a60a5305bf5eb8e17fe1fff3a71837fc12ae0d0f062f823fc2ece51830634837e4df4574e38fff96d8c1c4e0b2706d385e9c1cce08e730715c38e3ffe5fcd07935838ebec60dfd3fb1d7f34484d5f63a2bc90d8adec70bff0bff87ffc19fe0d7f2db182d9af6c717ff3eb156d8e18d2178d21b152d8e2ffe1fff04bf85e341acd43639c009758afac75fcd05275758e17fe17ff0fff9c58c1bfe0c5f067f82dfc2ece518306fc9d18ae2c717ff0fff837f4bf9a0c4f074785f9c1e4e094f06c78c184149e174f05db828b440266c79379c85e3cd8c61f8f056a9318ad8c70d2d31415318e8f725778ba31c2ffc3ffe17c704ab8343c2fde1fbf047f85d9ccf064aa9055b9368c3f9a6fa3861293e8e9d4677a39b84826ac1b5647a38bbd9c60af7470953065982ecc1b6608b311d38352418e208ed0704926b49a514da385ff9da8c19be0c25051693a8c6e12092b0455834ac195617bb040d824742eda53230ba453a8e177a30f2bb51c3cd411c22381077e8f232f54772a305db97f3495470a25066b5ca8eb38a7d230ba78361c169e0e4f05f382a3c1b6e098f042785e3c4212552320ca82004171e0f0d05e287f14191e088f0fea828b412e2208718a4920848f7273a904da82754ded20c80a991c2d8c3fc66522a191c5d3cfa475fcd225e9a0f2da471fff079397f34b7055523b41e82b5aca470c01058e87ffc970670433ce1839543eaa08d50bae8251c1c2e0b77053782a7c3f3e095f06c085e7410ba17a73011832a41bfa0d8f2fe6830dcec061f61070f9980c3f760c7b053d83cac1d560dab053582dac1db64a82b011c38742f761fbb063d829ec1a560f2b0755836ac12760efb053582dac2ff60edb2d269b70c14aa097512bb83542db870975100a833941aa20ac3267a82a42f3870c01058e87ffc12ea5343070e85eec3f760c7b1f49834ac1e560eab053482da42ed21f6904c383b9c2eee0a0f07878260418ba0b27077b8386c3f360bdb061d824ec14d6179b05b5839d41bfa5f43064a835441522178306dc57d0e176e5fcd066b9d80c3ec22e31073c82bc43f6e0c771a1d9290c15ed53438fff832a413da08a926a182c9cd0854d43860082c74d0860a690bb487da411d20987077385ddc141e0f0f04c083bdc15ee3377069587e6c16b60e79072287edc18ee0dfd2521c2edcbf9a1745066b9d80c3ec20aa1047b83c3415aa082d0fea826d44e9e5d5906055a10e7d263c1529415c10e17fe1fff06878317c2ece6b83065499e0c81060e7b38c159e0e17fe0d4f28c196e0eb17a683cb5c1c2ffcdb054b8385ff87ffcde066283068785d9cc3066d83870e85eec18f628f1069583aac156e092b05b5952a4a3057183857e8ce32a3070bff39415860e19520d6d048e87eec18f60a7b079583aac1b560a6b05b583b6c16a24a8399e69eae2e5075fcd06a754a0eac06091cb141c30041ada0f23048e85eec3f763e93069583cac13fa0981079d8376c1d7626f11baa5420e7d260dfd05db5020e1a560e6b3b628cddade070c01058e82ffc3ffe0e550baa87d5419aa175d04a38385c16ee0a6f054f87e7c18be095f06c085e7410ba17a72c81837f41b1d590384ac97f34d07a7fbd070f9980c3f760f2b075d835b41e460d4cbb01ca2c469c15603988482d8acc07091d070e831b43eda0a2505de993f41a3e0f0d2cfe953f418520ca906f6822a469c21fd50550835b41e3e42b9056a820b46922680106058354c1c660a8b042598aa410020b6304038cf3416260cdb056d832ac1d560e070bfd8258c17860ea30bd18210c2f9a0e85060685f0411e159fd85b18345417ca08c50697953f4195224e105098224c16260d6d066d82b6c1e3e0cab075582b54105a0e070bfd8d24412c60bc3060583a8c10860d53243e553f6f47a1748b27ec20041a3a0b6305fa90cf413da0eed0ba48d1042fd60c1b3262832ac1a560eab078f90ae411360e07073582e6c11b60dfb06cd82b54105a0bc3050982c4c152608430fa18258c14aa0b5106a89c4e4179e1fd9248c83a8c1cca0a450550828443ef20db904c4833a41a3209d10702981f42eb20cd9064c8345490fa0d5306e98222c2f160bcb0ba08253419020d230fa9833748d79487d86b187f2c1c567710b03ec25cc591233d0bfdec7d846d415fbd85a49def4144a50e0bbdec7d841c3e6abd06a2823142e8a0d2f075785e94116275bd048e838742f9261bd1d5083542eb7b1fbb043d829ec1e560cab06d58356c13d60edb28ded8db4131161bda19e8262449e21fbb053d83cac1b560d5b076d98db28d7b09f5046983c2c14e96abd927887eec1e560ebb05de952f42eda74bd041683c7a997b0865052a5d2f619620b4caa5edae94a57208cea25ec2d8c3fc658bd85ff87ffcc17a08872e6685f1ac17b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd53073991a82f2d7092b3a55834ac10ca3c5eb8b5c2004d0ca265f1fdd98eac11320c810488838c47e61566b85ff82de41df20cf904e7830bc15d20aa53432976ac100245ab37d5820b4a756349138a091d04a8420c8105508254c19a60b8906a982b4c13a20bf306f98bda2df570801044c82d641ce6097306a985d4c12a60bd3391683204a757082d162858eae161a2627061a836d2bb570b0d3ee58989a9b570d8904c482a8413a27678a2d5c2ffc867a0c3f07869f72a93570bff0fff82c9c1b4e17a7073382d9c2ece08e7072982894aa5566abb8ae838728d5762ab04f5832ac1ad6087b048e85f2412a162ab85c48f3841d920c7b075582dac12a174ab8600824ac11560d2b0655839ac15d6081b05c4836242e920f29072883b044fcd6f2b85ff87ffc12ae5d2b071359cae16c609750ff6832a4109a0a5519e6839441e260a91075885d32ba5717f90bc695dca9a575c19325495dcaaa57562b06fe8f48413fa0e7b069585eecc2567a192a99584ae54ce4d4b3fb18370c2f1a0c8d32a59548aac571fff35a585fc4a0565773058692d8c9a960dfd04fe954cc484e178d10138989c191a7d5d05138349c134e0ba70fb383c1caa960c66a815c7ffc16f230612e0c9e8642ff20af904fc8289c1a4e09a705d38299c1ace1f6707838319c194e76cb04535f72e3faa082d38b48d24418160a0b06859a1941aa6175304e982f94102a09530bb982bcc12960cf305b98a254a9d976cb8fff82ef41b863d2104fe8ecbc1cf60d7b0fd387db41a560cab056a82bac2f76081b0416955e4a9b20aa104338e5fc1e1a60e50fea82f94102a08c506058282c54de0d530ba982a2c3f960a330fc58232c9b596b4b8fff90d2c2ff20bf938718249a8697577306fe954ccfec65522a6a5c5ffcc9520ac6aaa5c20b4c515654ba0a59ca2c16c60ca90bc985fb417760f2b04bd8f48282977f8b05b6832c418023321069582bac15760b892a9e8f48415820b7b05a683aac9515624b860082c7412ea17bb0fdd821ec1a560f2b065583cec1bb60ebb04f582134169a174d05c482b0465e17f8bb8c594e2ccf160d2b0bdd95e2e1ada0c1cb3c5c3cec109a0d6d07918f0cc2e9a0cab04dd54e2e3fda2209060082bac1576098905c4822a4aa7a174905608206c169a0cab045d82132e3170eb1394587fb466420d2b04ed82aec1e4609751e9085df416f60bd507558353495170cbb04265ca2e1ada3e93060e58a2e155a1fff051282ef47a4209c3073d825ec1af60d2b0795832ac15d608db0bdd8281c1a0e0bbb040d9ac2cbc161749152f82a84b61608c50fd282a9ab6170c6534005ac2e3ffe0a552a8585d24cd3a08e5067282a841d4e0ca70ba289d3aaa171fff05a48a75412c6510b3e058231411460aa6a885c2d8c17120dc91a3083072bc171fff0bd29582c118a0aa6ab05c2d2413927c0b05c45e82e19660eb306a98234c18161f5305a598da471bd7c0b855082ef4a8156c0b8fea823b42ee217ccaa05c5e243ffe3ebf10228e37c18160a0b06858354c2ea609d30be9832cc13e61ff304c58212c12961fcb051985fcc3f1608cb05b98c44c194e6af30553897942e921f4904328352444120d1d0fff8236c14aa1f6507539a8b4ec5a0941066c87d64aa7a0c1504cc8274419620d9d05828248c18cd6af3870282e943ff235e50bc487ffc3e920d490fea823b4c9e630df0753593ce1ac66a2d06b285dc413aa0dcd0bc287e341746692ca079c2ffc2ffe1fff067f835fc2f1a0b66abb9c2c7417fe17ff0fff905cc14ba0e5d04ae8371c14ae0cff05ce835fc16ce0e5306348d9041bf60d2b0495839ec4f1a094f2fe6832dc44823f80a0b9c5ffc3ffe587320e6909cc3efe1797040782bbc1b3e0abf04b3954cc47ea0da90bd49478a84e70bff0fff831a417521fa9071382c9c1b4e17a7073394732b0e764332a99930cc94665e33072990eccef660d7704b79f48c1d1d77b38fff96ecce7660d1736d985e9ab7671fff06f39b6cc164d73b3be919b48c2fce6db2a1d9c5fdc1d3e7d2306275b6ce18026b330bf898acc1482178132e9970cc195a1f6120d991a4c1a8a5dd2a0d9db8cc1b8a2941127885eec10f60c7b0695832ac1d5608eb04f582dac2ea20ec9175058ace18020b1d2399839542eaa1f55066a8251c1c2e0b77053782a7c3f3e095f06c085e7410ba0d8f3fde8387cce660aad2fde8b284cc05673385569f74a8e6765d31084832b4b8656b33a0999548cbf9a0d8f32e9970cc4902177b06d5826ac69126532aa99ded8ce4656533a619928ccbc665523072997f341b1e65d319a0970ca82670bb72fe68335abc677a3306005b8ce180217f13919928cc1ca642333d19c210418827d2305c3528ce17fe6232b919c5ffc101e73d2b119c343ca7a5423394a082ab4a1c15c33847b9f48c171d4c33858e8357416ba4322b219c2ffcb0660dfd062f560ce18020bff0fff9ff4c108208872de985f1affa70bff0fff8e004429a67d306fe85d9acfa70b630ff192f4ce8c55bd386138b784c7b14bd3b2e99374ae7a7585d052754f4e17fe0dff062f99e0afba70a2523495774e18520b493d515374e17fa0f17047b9bb8acba70f3538e98205c12ee74a93e9182a3ae3a75ed3048b85ddc85527d2304c757b4ecda61f51077390aa4fa460be6b369c3004163a4293053482da43ed208e904c38379c1aee0bf70bfb8283c1e1e09810fce9814c3f9a7e5331a99b94c8d265b932069834ac90a540d386dd93d4c123a0b6d322953d4e12ea1fbb07958376c17aa7353066b9794c158a5082b9a9cc54479826452b1a9db94c8d2665530ba485fac1a560b9b06fd9f3d2caa70c910432826e41736179b069583cac1b761fbb18a883872fca76e5327295794eb6c60cd6b729c28b495454e53a3499194c2e9264c532295194e12ea4853069585fac1e7654d90fdd83cac1bb60ebb05ea837f4176e5fcd22298335ac8a7082d077b5114e109a082d0bb69d2f41ded4853873585eec7c82091cb029c37f4176e5fcd066b82894155a) (ReplayFast.packedGroup 6 0x6bc72e9593f1cb78d7c27b1e39609c884e54273ee39209aa84f17ff379585e5a884f17ff2be38203ab04f17ff2ac387dfa904f76e3376387f34df8e0bff31e3823fc9f456fc7ae95885329f8f51833be3c2ab4aa4557c785ff87ffc1a1e5d2b059356f1e14a66ec6b5e3c7ffcc78e0c6905b39f71ac78f17ff26a38367afb8f0bff0fff9271cab0e0c6905d487ea4164e0da707338d7942ecd49c785ff85ffc3ffe0b7f0fbf8203c15de7dccb763c2ffc2ffe7cc706bf82dfc3efe1797040782bbc1b3e0abf3d0c954cc184a552abe63c2ffc9a566f2b2ac39351c8a8e0d4505ca95dcc81e620273063974ac3f7e6f46b063c7ffc9356092711479fd8ade8f0bff2e958ac3413fe0bc7072b8243c1a1e0bef0bf78217c11fe6d47055b82094f4f60d4eb6a3c3094a3054d4785ff87ffc18be5d2b0bd35151e17fe1fff30a382c9c1b4e0e6705b39c61ac28f0bff2e95827fc178e0e5704878343c17de17ef042f85efc3f7e08ff067f9d61cf88e0ab73bd19460af88f0bff0bb087d8444820d4f066f824ac1156657b0ba2823141a560cab070a87ebc195e0aeb04ad8236c2f76081b261d9a9ec2e7e0f0d056a90e1cc70e08b10bd2946f2c70f1fa532b650e1e17fe0ef9067c8273cfb960c2ebac3d9a1cb30d558785ff87ffc1bfe5d2b04735661e17fe1fff28c39c61eaa561766a8c3c2ffcba5608ff055b9460c1bf257731586828b49f45668785ff85fc493565d2b04ff837fc178e0e5704878343c17de085f062f85efc11fe620705a487d248d560b0d131383634151a2b0d05de9cc1c1bf27183073d825ec1a560f2b05758236c2f760bbb05c49442c524173078bc482ffc484e657b0ba2823143f5e0caf1aea85e94987609eb0b9f832ac15aa0cdb0fea820b41d6a7a0b06058282c1a920d530ba9823b415161fcb051987e2c11964dad0617833e49751620785ff917ec82e60d951830837e4caf617450fd793fec2e9217eb040d959ec1a560cab066f82bac11560b892f7d836229ff70af117d58362417ea0aeb0775837ac17d60d2b079583aac1b56092b05d582f6c1cf60d5b047d8241cedaa214aa2fdc2c344c4e0d8d05468ac34f6f60d2b057582e24edf60d88af7dc300417fe0959217d5dbee18020bff05de993ec2e92081b0655822ac1af67183121390beef4f61745046287ebc195e0ef1055883902c9f70c0105ff830a415e20cf1145587ebc105a173f04d883ac4195e0e4105a2826accaf60dab23d18353af6f70bff0bf5839ec2e920c2905de9c60c515624273d3d82314195e4c3b041685cfacaf70bff04ac9e9ec19be615d158687d8418aa0b952b3d939ec1a560e7b3b6a539ee15d617bb3355559ee10360cab06bd9db52f4f70f3505de949ead4f70bff131395364187d527b85ff9b76c195e17c5052982ffc9876173f056a926ec15420c611120824ac165608ab069583cac19560aeb05cd8256c11b617bb06758206c1336082d3add82d24116217a504c482fc459aa0a55077c82944a9b26800baddc5d2418522a9f05468294410a2631b1f5f526ee10020c0105ff954ecb2f20d891aea82744156217b104168a97c2e9217eb040d834ac19560c6b07358236c11560e4105e083bc43f5e433b077c82e94aee60a55072882c344c4e0e65050887f5469220c0b05058354c2ea6095304f987fcc17a62895064087fe42e8217850bf482e8c4129433b85ff825d4139e0a9134329b0ec12a1553b857583bac13d60d2b0795832ac2fd60a1b04168a97c2e9208b10bd29a8ecaee626271a489a194557e0c911a20820a2d4770bff05bc83be419f209cf06179a1948b566c3b9a488989a98770b1d04d882a8cafb6224105c482bac1dd60deb05f5834ac1e560eab06d583cec1d7608fb048398f6aafb70b1d049582aac1a560eab055d87dec140e0cbb31eddd2d4157a1ffd0bee8f222dbb70e05052982894ca36459b23ad95dcc151a5adb065882e2415d60eeb04f5834ac1e560cab079d8376c1d760d6b04268e95499355adba86d9636c1b120aeb0775827ac1a560f2b065583cec14d60ebb06b58336c10f6672b2bc55636e16c608a9067883ca462e550db85b185d242fd61feb069583cac2f760bbb0bf185fb4af15475b85ff82de41b2a0ef9067c8273c185e0ae934329816cf2b617490bf5834ac15d60d890bd89056af2b70cb105b682e24c496091d077583144f169415b860082ffc12ea17490bf58206c1a560cab0635839ac15d608ab05c483ac41c820a910778825443f5e0b0d13138226412ca1fd505ac839cc1aa609532a1c8a2541daa0db4b02dc2ffc1852539b0bd882bc43f5e089904b282d641ce60d5304a9950e4512a0e83279c54e6e163a097506c483bac1e560afb058383c8cdb6a0ddd0fc15166e154209611120824ac11560aab0695832ac1d560aeb05cd8236c13b60abb0bdd8206c13360cbb04269326c2e92629b05288a99ac537577305868989c10a21fd52c4d5326e12ea0cb105b685d34169a0ca305ea5626e1852509b0794822a47865509b840082ffcc63609cf3432936ac64f2265f1fdd93ce41b6a0e7304b283a0c13aa0d531f18950e2c6370b6319e68325419ca0ca90fec8307411260bb8b28dc2ffc2e7e0ad52b3595dcc161a2627054699fac3f5e082d1a488302c1a16686506a98274c557e095304a582dcc512a3113061787d94983622410495834ac6f9d4c1b86008a97cf2d6401b06c482e241de20e41044883cc42e9235850bf55006e15d609eb0695832ac2fd60cdb265e85d22cfd70e853eb58aafc8dd60aa106308890412560b2b0455834ac1e560cab05758236c2f760ceb05dd8206c17fe082d13a7830bcfdd6174906728cf32fdd70b49043282fc414aa0989057283724781946eb8bc4820b43faa2a5f1a489e82c18160a0b06858354c2ea609d304a98212c2fe60b73144a93dac3e925a7906a4837a41c626c0b066c87d64182a0985048253dae180217490bf587fac1a560f2b0fb582bac19d60b8906c482ec415020bf0beb5c23e415d2716b144a87e8412a6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58a7a21395dcc81e64d4b2893835142f2a1f95376387f34ae4e7a272a9955c9e2ffe582704129f49c198e0b970ffb833bc133e0cbf2a0983cdafa4f0bff10139549cba566d47055b5549e3ffe582705138349c134e0ba707839504c124d512785ff85ffc3ffe54272d138259c2ece6bc72de3837f4884e7a27bfb19df1ab44f44272a139f09caa66) (ReplayFast.packedGroup 1 0x3ffe58a7042a8315460c27a19376382564bf9a637905ff9629c10aa0c5518309e864dd8e09592fe6974ac6655)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 116 ||| neg 124 ||| neg 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 116 ||| neg 124 ||| neg 126) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 116 ||| neg 124 ||| neg 126)) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b116 : f 116 = true) (b124 : f 124 = true) (b126 : f 126 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 77, 87, 120, 142, 155, 193, 214, 233, 249, 253] := by
    by_contra hno
    have : (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 116 ||| neg 124 ||| neg 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 120 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 214 ||| 2 ^ 233 ||| 2 ^ 249 ||| 2 ^ 253).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h233 : (2 ^ 233 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h253 : (2 ^ 253 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h77, h87, h120, h142, h155, h193, h214, h233, h249, h253]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 233/2=116 by decide, show 233%2=1 by decide] at ek; simp [b116] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 253/2=126 by decide, show 253%2=1 by decide] at ek; simp [b126] at ek

end Packed313Bank.L0Data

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
theorem Packed313Bank.L0Proof : Packed313Bank.R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L0Data.last (assign p) (Packed313Bank.L0Data.link m extraU0 extraU1 extraU2 extraU3)
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b116 : assign p 116 = true := by
    rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b126 : assign p 126 = true := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L0Data.block (assign p) result b32 b38 b43 b60 b71 b77 b96 b107 b116 b124 b126


namespace Packed313Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1318031a1e8d0746034686a360a8c028d0e468323012370446004687c341e180e1a1b0d82c300c343a1a0d0c050de090c010d0f06838301834341b05060106870341ff8181b810302034001a1ff40ff503fac37e817ea03f50efa06faf817d067d413ea01f407fd0f7ac1de837fa0bfd037a0d7ae0af402f50e7a833d013d411eb007a0fba83dd40ee836ebc16e806ea1d7506ba02ba865d6097401750f3a839d019d70d3a01fe829d404e838eb063a023a821d400e83bfbf0fda07da81ed43768176a03b5876d036d40b6a0dfc19b5c13680bfa01b50f5a075a81ad61ab419fd055a827f00ad7872d032d403fa04b41efd045ac01683e6a0efd079a037ee07340b350d7e82bf00cd405fb0e9a069a873f40a6819fbe04fc0935047e804d003f43c6b0fbe07be838d40c68346b828d008d4386a0c340435041ac00683faa0fd503ea0deaf05ea01ea877540ef836fa0b7d83750175433aa09d41ed5c1da80daa1ad5056a016ac39a819aa04d501be046afe00d41f5507aa81d506d5416ab01aa0eaa835540aa83afb8255035f402aa057c1e550cbec1ca80caa1a55052a012af0e2a062a8115410a800aa1f9583e501e54372a0b940395c3b281b2a05950cca04ca806561e940e95034a86a502a57c0528392a0c95024a044a802561f140f15038a86c502c57018a04be874541a280a2a09158045078541c2a06141a15e0a1402150e0a805f079f41cfb033e0d3e829f404f8182b810502054002a1fe41c7d83f901f9437ca0be403e5f8779037940bca19e409e500f2c3dc81dca06e50d720572e02e41ce5067281390239401cb0fb207b281d9436c816cbc06c818fa1d6506b202b2865960964047d00b28799039970332043e8699414c804ca1c658319001f43f7a04640fbdf03de0432801943f481f4a07a586e902e94074a1bbc0bbdc3b48077a0da502d20cd28269601a41dbd06de87a903a9781a9016f4354a19bc0aa50152c1378394a0ca5025200dee08a400a50f9283c906c961ebc0ebd0e92814902497f8049078941c4a06241a250512c0d78044a1c250d5e055ee0c2404250412800907f141f8b03e20de282f1407883b8bc1b88057a05c50e5e065e8671609c401c50f6283b101b170d620562812f40588398a0cc5822f002f4098a1f3c08c5f00620fa283d140e88368a0b4583cf00d143a8a0d440545c0e78367a0945059e00a280cf60e441d3d03228691029178091071141a7a0c44053d0222c1088008a1f8507c203c2e1b840b8501c2824f076160d84013d0f1e816106617e098401850f4283a1038f40d0b0d42054280a141908090b8221002143e0a0f0407050d82c1608060a1d05031e0682f02820d1e828f412083c0a0e05818106814140a023c1c3dc0408180a040504020002830f61ff80ff903fc810f06fe7c17f0107a03f90efc001e837e605f819f904fc807e07be70fee07ee83be40fb80df21af986f702be405f21cf80cf9e04f808f9007c82f700f743bbb0fbc06ee8177433b81ef3827701de436f20b7801dd80de075e41af21edc0eddfc0af032f206dd04bc00bc879e60e781add033c869e029e7013c0e3c831e408f010f20add801e07ee405ba1cdc0fb9e07b81bb905dc80ee076e41b7302dc0cdc826e4037019bb87ae03ae409ba08dc06b90d5cc157005721cb9065c025cf822e002e43e720f3807390d9cc167006721d39069c029ce00dc09390fae83d701d7436bb009c05ae80d743ab81abbc3c700aba0e39031c0d1c828e602381c39061c810e020e70cae001c825743fb01fb303ec0dec82f6407b03bb3f06ec02ec8676413b002ba1e5d8076039743db2065c0ed9c0db035b21a5d052e056c809761c5c1cd9062e803601177821707d641eb2005c07590dacc3f3816b20f9d01ac0eace0d58079d02ac825606e7402b305ce0f2c839640cb0073be1d9c0d9d0d2c81670296404b30cce04ce8716403383d3b83a701a7400b21f981a9d03ccc153837320b99014e01ccf0ecc06cc8166433301332019987a603a64393a06981a99c153005321c99064c024cc113001321f19078c038cff86c602c64193a049c1fe9044ec1fd00fd2009d0f8e078ee071c1b1d05f482c7067a413d300f40f7480c741dd00dd3c3a3835d20d1d028e057480ba6091c011d007487da03da703b40f0e838740c38343a1b6982da00da43ad20d680569f0cb404b4805a43cd01cd206698287029a404d21c680c69c08d0043a1c1d060e0434801a61fa80fa903d486ea02ea780ea01074103a0da8001d02d4c3350135201a90f540ff6e0ea806a90d5483fb02aa602a81ca90654812a01fb7e08a800a90f9486fb02fb41e5303940d9482ca406503a53834a00fb40a52092801290f14c3bd81c5206290d140514f01140e14830a4085010520029837b07f241f9207c805edc379007921dc906e402e48672619ec09c904f6807207b27c1d9003da1eed0776037686bb60aec06c90d6482b200b270e64066481324119001921f4983d201d2436920b480349e02ec1ced0ea4835201524129300a40676813b411d801db8792039240c921a481f6d829203db404921c480c49fc08901092076d0db605b680db61f880f8903c4875b035b702b60dc4865b407103b120d898162066241312096c016de01881e6d073687a2019b41d1303440d3686a2414d804db871b031b408da086c02890e44c19100912088900440f84f801b03c243f5a0fac07ad0384c375836120b09018405d6e1d080d0902848242004243c13070403048682407581413c041038120c0902040404800261ff00ff103f886fc02fc70ed601f8877c41be00be306d60cf8827c403e00b5bf0f78077881bc435e015e202f1873c033c4335a04f008f1c01e03ee209ad07b803b886dc60b7003710eb8835c015c7865c006b43d5a097001710756c3ce01ce206710d380538e02701c710356831c011c410e300380fd883ec40f60355be1bb00bb101d8876c036c40b630cd804d8806c41d600d6382ab06ac4156202ac02b10e56c3960195a0cb102560258f0458005887cc411581e620731802b07cb436620b300331c1e583a62072d0d960698c0a60126201310f180718ff03180d18828c4046038620c31810c020c400621fd00fd1c0fa037a20b2d019601e8874b61dd00dd10696817406747814b0274403a21ed00ed10368c35a0125a0ad101680e68e0cd004d10468803407d441ea303a8009686d4416a006a3e1d501e2d0716818b068b41aa300a80f28839440ca034a3828b008b4385a0a5002510e28c185818a2045104280216f0028041687e4400581f221fcd81e406e44172203901d91c1b200b22199104c800c8c1f980f9a1bcd0f4805e6fc07981d2206910ee606e6817361a900a91014887240324702480448802443e201e22071186c402c4406221d100d11e051009110ce68044078441c2303080d08828440420139b8704030440822081000110ff0c1fc00fc21be105f001f0f8778037840bc219e009e100f0c3dc01dc206e10d700570e01cc1ecd076681b306b34159b01660e668333405c039c3c19c009c208e10070026687d8608cc0f6103b086d802d8701b00eb08358401983e9b02b00cb08258402c03cc3f83980198434c20f4c074d0530c04c038c20c6102300430e1b4c00610fd083e801e84374305d001d0876841b400b43c3340134201a10f50075081a861aa00b4d01a6875300a870e50065081284114001421f2183c801c8436420b200321f0e90069081484124002421e218353015341c4206201a21c144004421c210610021082536082000210fe0805303f0781f006f0417821e4c03c10ee0c1b800b820e4d0ce00326e1a4c09c100e087b003b0606c01ac1056080b007307e0cc004c104608030029343e8307a003a086d0416800683875003504049a1c4c0c4d02a0c12800282044d04260026f0f20072081904348014820241871003104088208400041c3f003f1a0f8103c00dc0c170007021d8106c002c0f866003e34130201801e8103c6c37181d0206810d400540e02801c810640812002e34110300400f8083c040e00071bc3b1836020b0101800e80834060d8c050104808040016370f000700818043400380306000cc68100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c29be4c59ac14d527c98e9d8f9c42e752bc9855a85c84110e3ac105ec4b72616b61d6b04434972615361e9b0b35875ac2ab6156b06038cac26d931731060c82c241136176b0bad85f6279930a9b04644b3263a7609fb16848295271930b69046c4a32615321e7105104832610020cf304f98574c2c6609d306258d1242e0123498b128bbc27a931eb105844b5266ea216dd05c58e5262ba60a2a94a4c7f4c6293087304244852667221f629f24c574c2f652e4984f9858cc189526498b6a8948274932f89055c4a9261572324997c482bca449315a10474828c43a8134498b50824d412e9384985b68ae225093166b057d82672409332410f2e4fe262a620b0897c4c2f4c3fe5378985e982bca4f130bd919588b4c2571317ff0fff8754417cd3d899e308d2425b130c010f7a82c843aa21deb18c4c59ac43131fbb053d8ba262dea084c9b44c2ffc2ffe35090e9482ca43aa21feb040d85dac11d61f3b05fd82a1c70020a55168488c243efd2709866a8ec263c9a0c35053a4cc2614860ab49184c7d8c7a1309930f614b42674e21f629a84c2ffc2ffe310915b887dfa62132b7115044842661821d510f6187fac4fe2176b0f9d4a8262ffe177f19a087fec700234098ea885fac10361d6b047588026170e0a8717f8c7b0c612216c293f8c7d8c2e520993052a4cfc619aa0abe91f8c200417160c4b0ae9858cc13a609f30b8085a847de308990b6c4bbc617fe17ff11b88b3c42efe1f7f0ea88f3c6700231709678c7d8c56e21d290594875443fd6176b0f9d82fec70022771842e8edc62b260a5495b8c2db45f61337198608ef0246e30bff0bff8e0044ce2177f0fbf8a5c63aa231718ef585fac7ce3166b0eb582d6c7361267192608a9c274e31593042e4a9c6119238010ea885fac3fd61d6b0bb587c6c17f60b6d1038c32243b920a5c97d8c9f44111137b18632829524f630a8904e985f4c2ba61fd30f65821cc2c5a1fed04244e6c617b237810bec4c6c67a221dfa90d8c77ac2fd62eb18b35875ac14d61ffb05ad8cac618021e5d05ec85f6414b20c590f1e85864148130b18ae88282241630aa11f98c7ec418112f318fe9878aa6e630c0106888272414820b0905358f4c62cd60b1a9698c7e642bc935318f2e87d8c3dea0a9d0ea8877ac3fd6166b0bb587eec14f60d070f9d82fec2dea38011a18c2134149a085d05be8284c2b261d4317e8c5b9414a937d1850c878f24fa325010f8d4ef4614aa2bd18ba98267267a30a590f1e48f4616a21f1b16e8c75ac2fd535d185ff8c7443bf217f904674c74617fe1fff040b82fe412cd36d18b2e85d8c3ba60a3305e9858cc1796152b055682f0c2db938d18fb185b0c16a6099d19a082bea5ea31d6516a84dd461002165d053a859d43dfa15a10b508a4825aa315ad0ee585f2c2ba6163305c582a2c14ea167505ac829124ca30b510ef582fac2cd6096b054d8766c105208c89228c282c2ba60cf29428c5c3414ea154b05e985e2a5f230cf10b844de463ada279193f085dd27723166b057d8ce461426099c91c8c5ffc752223110f2f4d64613f631c104644e6462ed60bfa94c8c317463231dfb05fd875ac2ed61f1b0ff58bd82752317ff118885c3c124a33410ffd8d2463d8616c318488a2464a020b869848c79745c221f629f88c590c5e230a830f1e4dc461a220b509388c5dac17f63e109588c2a64144133118ae98772a46232d110ea84f4463ad61f1a9688c77ac3fd6166b0bb582a6c17f608c91f08c787410b92e118541878f43afa0c9304b14a846121215c9052a48846558217f29e08c2d4418021e5d0f7a85b043faa1ebd0f614804619ea08f50f5e82df43c7927e1928082eea77c33921062e4af8618021e5d0bff82d543eaa1e5f14708267c19aa179f0b368317413f615fb05fd859ac12d6176b054d85dec3fd608c905a882724634128e18eb685dd418ba26a105dd4bd86191209c905a849d862ffe1ddf049283354157e096d11a0859ac1536097b046485b3416620c890b8d87c6c12d61d6b0bbd85fac7842152c9e30c7fec180e166b0eb5877ac16361e9b05a883224139208c89bd0c59b418ba09fb0afd859ac12d60a9b04bd85dec119216cd05988c6862c3a152c90d0c2db43cc60c5d05c389a863ad61dfa9d50c324c16c52aa184008597451420cd5056a85b54137e16bf14904a28610021edf0b2782f3c3f5e09d5057c85a9416d233218b8082ae413a62d218ae985fca6a431e93042e494862d4217009c90cf40417f529218b8085b7442430a330b19854aa5c4317070543859ac11d60a9b040d82324784317c905a84b086498208c89a10c20e4167124218fb18e0867282085c9410c284c3ec530218be485542404308f90b3c4ff063d32170097e0c2a241a3e1fbf04244ef063cba1f630b018780c15853dc1854482ffc3e3e0a7f04244e7062c3a0a5c94e0c5c1c6383166b054d4870618020ba10b30829026d831e9b1a2049b063ed217389d60c75ac16b52ac18ae98282a65830a8904f78317c10912cc185a58d3062ba60b8a9260ccd04153538c1861a87a3251830a330b804c306150e08eb1fa0c206c3aa12f41854487ffc3ece15e704244ad063ff633418b3588d063bd61d509ea0c5f2411912d41856a828d452812541852e8e5063d261ec294a0c2a242cba2641042485efc3cfe16dc9320c5974123e0c9f0b6e4c9063d8616c305418290c3c7934418f0e8232248830a89054f825fc10913041854485fbc2c7e084897c0c79343ce9378186008797414d61ffb1f40829041582161905a8878f41036177d18c0c23ac150e16c29f40c79742cb21d510f1e8206c137a08eb054387b0a79030b5304ce4b20618021e5d062c8296414821e3d0fb5823ac140d2f01860087e6414821d510535859ac3bd523018f9d8f4062ed62d018ff5875426a030b5b1280c75ac2fd61d509480c2c4414813101840082a2417fe1f1f05af829fc740317011500c2124640317d31100c7f4c10e53c01854485ffc2c3e1dbf04244e00617fe17ff06698234c3efd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84b1e00854a4100a091104828248c3e7a0cbd0b11825d418260c1d0f8e825342e1921558600879742f7a1e3d0b418a1542cd60a6b054d8290411923801058885aa4570928558b838c15670020ac2902ac20042cba1e5d194a85b742f7a33250b8085f4c3fa608731e00830a411920a9b0f4d859ac3ad617070603878f47002168305614ca562ffe0ce90f6c82b6419f21719065782b4c2d8617070b3582a6c13b608c90b7285de2562b0c010b2e85ffc6dca2be50b6e833a4568a1ed90ffd8301c19f2166b0eb5832bc3bd61e9b04a182324127e16a90ea8855446f720b110eef829043c9a15c11e424df9615121e2b1b628909257cb0a890b2e855ac3ed61d6b047587a6c140e08c915a2830a42dba2fe904244db962ffe17bd14a28cc94195e0943049f8a1942b8228e51da28777a51cb35650ffd8301c140e166b0eb5823ac3bd61e9b0fb5823246f7216a90ea84d59618021e5d0f1e85a0c74ca0b1105208b99614d6166b0b838a99274cb32651532ce0043d8532658b8382a1c2cd608eb05358206c6f7209509432c20042e0217d30fe9821cc78020c29046482a6c3d36166b0eb585c1c180e274492d2c20042cba17ff0664826a4620a0c2f0b8888514788a344516e289094544a2b450b6e8cc942e0209d30be98574c3fa609b304398f004764b0ca905d883022664b08e90be887b6415b21715050a85a64141209b30ad98f8962ba60bd30f0585c2c744b08050f024a89619e61ef314828574c186617d11b7c4909610020a2b0f15854ac2ba61fd30b19826cc10e60a331e0085c04195217d105044b71610020a890b2e82804520a2b45156285b743c5636c596c287f4c195231489562c79742ffe17bd0f4c8a5143c7a0ad9065785a0c3ad227f90b6d825ac3e0e27459c008aea2768b1e4d1bc24ad163cba17ff049e833a43c7a1ed90b21833e4195d2945867c832642db12145840085ffc2c9a0b4d0466824fc3bbe378512fc8a112788b380119c285b0a688b1ffb1222c59ac3bd615509422cf2142e020a3504e98d3042ae937859b5482e2c740a084a95c2c2b0c670b0a8704758206c2aa12d858515878ac2ba61fd304d9821cc181215b11e004ba163dea15510ef5859ac3f760a7b0b7a83132790b08010b2e897e42e0209d305198574c2c660b8b0a958ac626e0b165d0bff87a64113216dd0657828ac128615d3049f82e2c6ff12905963c82002620b0af905b48efe43db20cf30f798e8162ba60c330bd982ecc67713c058b528bfe2580b17ff060885c44185e16a5057c82da454921ed897fcc2da4157137f98f268daa24ff30a650bdc4efe62d4a0af905b48ede247f308010550826842e0135f99008879724bf317d10b6a875d41716084b0ae9830cc6df317b305d98f00455f30ca905044cbe6100217f30ff98574c17a609d30bd9856cc78020ca90504830242fa215b10b804ede610021ed9067982bcc3de615d305e9830cc13a617b30f0585c2c176617011e0085f4419521e0505f8876c410093c7985a08554258f30cf30f798574c186609d30bd982ecc57713fb98b6682cb25f7331a90ea04dee618021fa104b0829025773170119dccf004477315b11edcc32a418112db98ad982f4c2e1525b9860085e843cc20a4098dcc24946d7217071bcc8c3026d733ab910e08f62275730a6b0fb5859ac11d6158705038bfc2697338b9066b8ece27173333906008334415a23739049287c226e7329590fb149ce616e20a409d9cc7d8c3dda2858999ccbe647a7123398be48b4e27a7309251a9c4b4e647a220709a9ccce6418ba0a5d1f1c88704498233589f1cc7d8c14d6156b0b35875ac3a761e9b04648f0e62e523b70961cc7d8c2b260a9305424e0e6180239d9066882b443bae09250f8482c6c3e360c9b0b35875ac11d61ffb044387e1c5fe139d99a6c8870414d61f6b0b35823ac2e0e158705038ef04124a2ff0916cc7d8c114a0ca5052a4d3663ec63f59045283294124a2301052a4fd665f321f6304928930466b21eed15cc4cd666d1208c891acc300419a208970b1285d844fa20c8894acc7c6c3ad61dfb0443895025cb31d3b1ecc87cea4cb31e5d0f7a829742bf6096b055d85dec3a5a152d1c2cc56f42fa9285999cc8297260b30c0106308758414812f9999cc8ee626f33166b05358870277331e1d052e4ae6672420a5c99ccc27ec17f63d998b3585dac14d61feb1cccc87043aa1299998e0827ea633316a5057c82da43db20cf305798574c17a615f30ff9820e42e712c998b2e833cc15e615d305e9828ac2a9616dd056a85c326e331d751b5485b542e012b198eba8cc6615aa16dc918cc30043ec617ff0fff87d8418c21d6105f38290414d6166b04fd85c1c4a813a1984b585bec133932198b2e8274c146615d30b19833cc2a5608d9180cc33a42db920199d94829aa7fd316990abe4bfa644021e2a9bf4c2ca4119127e99af4823241536166b04fd85c1c79d20c5c9af4c79742ae20b29062e827ec3bf60bfb0b35875ac2ed616bb0ffd82eec190e37689e74c7d8c1192169b0f4d825ac3ad616fb060385b0c40923c809bb4c23d42d8620491c544ada6103608eb054348da610020af905b4823643db20a990ad085c0454d209d30f8182af42ba61d2a9d34c54d42db92a698400859741532169914904b1a62ba609d29a34c33cc15e615d305e9857cc3fe634209fd4c2ca477c12fa98508875026f532cc10ec649ea610923ba99f24833ca57531e5d0b618fc443d853da985be87c825b5308e90b6a8568415b223290ea04c6a617a6093290d4c5c047d5316d50ad0875d26d5316a11354c58d42ae93aa9840087934186a3b091324855d259531e830f614d2a63e3215650f3c4e2a616fa16b49454c79c42e0130a9862e827ec2cd60a9b0bcd87ca411913b298b35827ea56531d410f6c88ca66f1209329e94c2a743aa21f290ef5859ac2f3529298bd98212262531f631860875443d861e930ff58e64414b92a298afd877ec17f6096b0eb585dac15760bbb0ff58321c78220cf49fe4c5ad416fa) (ReplayFast.packedGroup 6 0xa9b10e0823243d0625231591c322411121571052082eb43e620abe9291c7c6c19361d6b04758221c3f0e34229711c310c3f460cc30eb18a88e110e32238eb582e1a444717070ac387a0c68471f630eb18254c198528238600855c4520216509fe1c5ffc3f5a0bb71f218f70c7506200299e1c326c11d61f869ee1c59943d060c010f2e8bd0c2cd60a6b054d87fec508621c10464878f416220a410ab8822243e360c9b0eb5823ac110e1f870661875f43ac52f43860d82c6c14b60adb0b838561c58861ec305b185ee43e460b110fc887ac4191121438ab8829027c87171113c18a10c2cd60b1b052d82b6c58861e8313fc4b10e18020d190fa087b04191128438bff829ac4382358305b187c8c400527838b418a60c2cd60a6b10e085c8c16c6358385c3875ac2fd6165094c1c797415b6158713fc876f416c53683867c87c642db13a838f2e87b742d060ca305b18561c170e166b0eb58341c110e1ec3066189c0c169a0b429381c59942e460b630ac382e1c2cd61d6b054d85cec54f939038b2e85a9415f20b69105a8c66468d209f30b08828342c6627fd062585b74146a2f809201c23a42daa1d409401c2d8c1946200385d682afa7ffb08e90b6a8bea26ffb2c690b8049ff610020a2b0a958574c2c660b8b05198be042c6a17009cfec59ac13b529fd8fd682eda63fb17ff1a7a82edc3b523a1d0b2682d34119a093f0eef8d474416a0c2f144e8f6d41716178b0ae982f4c2f661e0b051585cac2b56086b049985c2c49ba20bd06578e2f418220b1112de8249444fa166b056987a0c64f92a7d97e88232264fb1665123e489f610020c01053582a6c4d79247d8b2e85d8c2ffe1d3b0b838295411ca08ef06618560c568a0d130b6e8304c146a1da31ff4496f610020c0106038281c3ad608eb0f4d87dac4d7b08c90520830a42b823c010b80823a42daa0c310ea04e2f63d0638010b328dcf2417b0cf90f6c823a447e1373d9bee88cf42db6096b05f585942467b08010b2e85ffc2f721d690f6c82b6419f20a150b8c832bc5a3a166b054d8276c3ff608c9061485b947802177915a28dc142dba17010b4c830c4744937dd8b2e85ffc438216610535855ac2cd61d6b052d82b6c3a761e9b046d85ee4177208c90eb48346414720ad9049e85b942dba0a550b4c8e27249bb0a890b2e85ffc1992171105328212448ba21c10b30829ac2ad6166b0eb58296c15b61d3b0b838236c70021e830bdc82ee43ad20d19051c82b64127a16dd066185a6412f22b6c922ec59742ec638011b4e89a742b06174315a285b742ca20beb04b585b6c2f720d130eb48304c3db20ad90f8e87d943e2a1e7d0f294da767a3a1ffa934ec8a74150e08eb040d85942453b1e8306614f27616120a550f8d892763ad6173a9c4ec5f1411dd289d8b2e8274c146615d30b1982e2c2a563b1d8eba855d415aa0a350b6e4f4762cd62d1d8ef5859426a3b0cf304f98574c2c6609d306258f6d27c3b0c0104e4834444e720b089d0ec8db479da0c491c008c6e4603a1ffb1416859ac17422340980ecdbb4618217ff13f68b2a4185d27ed840085a9415f20b69105a833cc15e615d305e98274c3fe617010b0882ae416061ec29b76c87041a120a6b0b3585c1c2b0e2ff09e76c7bd45f1a21c10b30829ac2cd61eeb0ef585c1c7002376d965489db6192215509db6c5b543ae92b6d847785f1414a9236d8ae0881b44ada396d17c6495b65cda396d90e0829ac2cd617071c0085b0a5cdb266d0b358f1b24cdb1deb0b8382d44580a0b03182a4f1b618020a6b05208e0041a2216c315b482d4240db165d0bff8560c679a0cc914168d2b4416a390d15a2830bc195e171104a1824fc558a16dd05158574c171637f90eef87d8416a2081b047582a1c4e8934ad8544859743cba17ff06798574c2a6617b30505828ac10923a2d0f1e824f42dba1e991716824fc12860caf067c85d9415221e789716c5a442e6a262d853882882745b17ff0b218290c195e093f067c822643d2217650f3c4a0b618021ffb0503859ac11d61deb0fb5829044382371099e6c5ffc691a0cf30579827cc2ba60bd30b1985ecc2be60a0b051587fcc18963b8d061785a9415f20b6913a68301c140e1d6b047587a6c3ed608c910e08dd36124a368893a6c2a242cba1e5d0bff8c9342dba093d0f81878f42e720ab90521820e43c22093f044c87a443cf2176504244c9362ffe2f8d10e087d845cca1ddf0581854d412ea1575040682ae25f1b3341054d8249466b13b8d8600879742c72310d0fec8da343c7a16831732829044382290d05888786443e9368d8bff8590c14860caf049f833e411321e91053c4d2362cba17ff105a830bc781a310d15a285b74145615d305c58e434195e164304a1824fc6ff228e50eef4e43619f23ef09486ca8341801310d860087fec140e166b0475877ac3ed62a0d852088704441b0b1105a84f0362ffe17bd14a287a64195e0ad90eb48cfd43ff60a070b35823ac3bd61f6b1ccc4cfd618021e5d0f1e85a0c45ea0a4110e082c4416a221f58ef582fac2cd6096b054d85b6c66b209950bdc48bd614d6166b0b8389d1269eb08010b2e85ffc4b4a2f350f528774415520a0904d9856cc176615d305e9830cc13a61e0b0515824cc2e161ef30425882d4185e3db510da8bed42e0215c1185a8ad142dba17bd14a2832bc12863565049f8dfe43bbd2fb58b2e823a4664a0a110b8285b74197a1d409edac20042ffe164d05a682334127e37190eef486d61002165d155a8ca542e0233250b6e4aad62cba15c1185a885542dba0ce9056c8781415320804985acb8d4180120b5857c82da43db12f358400830042cba17ff188288514544a0c2f1bf28ac5440aa15c105008c0d42dba2155171ac7fec180e0a070b35875ac11d61deb0f4d87dac11920a410b548a0d616221550981ac20042cba176305ff85ffc3ffe0ce90f6c82b642e2a17e5050a82a6417821fc1061083024136615b30ed982ecc2ba60bd30fe9830cc2f6615730f05856ac2e66170b0aa5820ac1196))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b5b05338b92c7a362f5b186d859ac14761ffb1e2d4c36e3ec61d3b0ac38912a5eb7275b0b9182d8a4eb7389b0fb14ed6e10020a890ed085714513a277305c585e2c10960c4b0ae982f4c186616330bd985dcc2a960bb304f989c2c10913c5b8544879743ffe1e3d164d8299c3b4215c5144e89dcc1716178b04258312c2ba60bd30619858cc2f660a2b0bb98552c176609f304248ce2c41160aa90bb385b9418121e5904318d54a59371f631e8d8a26c71373ccb05c34a26e3cba1f630eb182d8c3afa169306498295419861f3b118dc5dac190d3d1b8fb1874a411121f1b064d875ac11d61dfb0fc38fd2a5c370a890fff829b416da09e70533830d419aa1da10ae2829d41716084b0ae9830cc2f660bb31bf5c212415523beb85e88282257d70801054487ffc68560a671db5829b413ce0c35066a829d41716178b04258574c17a60c3304e985ecc3ce60bb311fc821243fda0aa905e888e2c14121701060a89dae14221ec89db5c79743ec62aab0ac382e1c2f0e166b0eb585dac14d6179b0ffd8341c2e761dfb044385d6c2fb20bd91ed587e7450d61e3d0bbe87a4c1985286b8600879743dba161904de8290419861f99069082d0c13ca1f289ed5c30043cba1f630b4e85ca414aa0993066185df43c7a0b430b0c87e6414812aab8fb18758c16c63b2b0b948d2ae4156212b05ad875ac2e76272a9055c7d8c3ff6166b0e9d89cae2d260a549d95c7d8c56573d2b0b35827ec62553d2b8fb187fec42560b5b0eb5877ec62570a930fce484ae3cba17d91ce582f626c571e5d058d8226c1936166b0bb5823ac3ff633ca9a15c797416da2e4b1465859ac14d61ffb18e58226c1936176b04758cf2e2eb61f870bec82f643ac60b631ce5c23f43b7a1e3c98e5c30043ec608890644874a42ae20a410f6085f6416b63ccb8eb58b32e2e761dfb1265c29542b261f9c9465c7d8c619709fb0ac38fd2e3f3a2f4b854982d8a6e971e5d058d8326c2cd608eb0ffd87e1c3c7a0ca305b14952e3ba6083305e9830cc179616cb10894b92e3ec60b290b94822243e360c9b0eb5823ac2e761f871225c29547097169305b14a12e13f61dfb05fd8fe2e2cd61d6b0bb587fec77170b8706438bfc2671716c5104948e2e3ffe0a6d04f387ec417a217f09cc5c27ec5d621dfa98c5c26dc14da3fa918544ba2e17060c99063c833642ed21fd89945c597411321e91066c821e43cf21fd905c187da42db9208b840082a2472161d371385c2aa418120a090ae8877442d920ac90b8087f0447e5390b840085974721a2945067c8fdcc2e01360b84008faa46d521701144e8768476120cd504db829b46251380b8fd885c02501723410b3587fec73620b5b0bad875ac2ed608870bc38bfc247e7165d0b6c82b6415f20be9056a822f42e1931f38fff8579c7de70ccd1779c75446de71deb0bf58206c2cd61d6b047587fec40112cf38400858d43d1a0bc10ee085b6441e7171506044fdce3db22f73857485b726ee71fa5052a49dce6d522dd29db9c2c6c113633738b3585dac14d61ffb0bad8cac24ae70ccd19594e5ce513a1d750b6a8f6ca42e70c4b11f8858cc2b4209f30b6c4e9ce1636089b0b3585dac2eb617d905ec87fa410322cd29439c79743ec609530ebe82d0a5f671619042c878f24f670801050085da45ba62e490f6c4f6ce100223f11b5485c024b6708010515854ac2ba6163305c5828cc2e0236a90b1a8fccc126d32b3986087b0a45672fd30b6e4f2ce11260c129659c264c3ec534b390e982902496709d30b804e2ce2cca0a549459c8fe44d522dd29059cb74416b53f3391fc855d25e67350104ec4dcce3ec61eed04f68217256670bff066687d343fbd3d33851a82e0c6f520a749299c54a41091393384ce87e7252671d9b04144c4ce3a9a0c4c9099cd8cc14a93e338bf4830646ea536338b28830043dea0ac10f5c8324244671d3106444f0ce10621ff09619c7914686708a30542490ce17fe09c50f37821946d8208a30ec94bf4e1456152b0ae9858cc17160a3316e948f4e79a60a409ee9c5c442ca12dd3840085c0447f23b6c9ce9c5c44177129d385848c74e1392165090e9c34442ca13ed38eb88db225da70bb306198212a4da70c390ebc4eb4e2ba629289569c212c101222d3861982eca79a70ac10b284b34e18021e5d053587fec148216590f1e4834e3f4a17e913a9829526ea71ef5150949d4e3a76173b0b35875ac14d60b5b12dc85f626aa709b104624954e10020a2b0f15854ac2ba61fd30b1985fcc17161df30519859d42c6a17010b088d14e15720cb9047c820e250a7165d05ff85b742bfa0a2b0ae987caa4f270af90fb487b6257270801054485c0c14462851055e858b43c820ac90b184c64e12da3e9290c9c335459253e93855f8ba4e19aa0c35164949a4e2ba609b29d49c5ffc14de1ec513f148a4e100215a112904b24e5a92165c9a49c2a243b4220930424876c47b712093840082aa418120a090bd8857442e012b138fc382d8a66270c010bff83224111215710520830d43e6233f11ba84844e159a09ac9f09c322411120b310f988850c11912a1386488594264271e5d054d87fec2c8e08c90f1e8868c3f460889059487d4a7fc717ff04b68cfc4761127e38bff8c7f414dd2be38bff8d3d414dd23e3857c87b642db21f690bb48a9a273c70a55124e8d28a63c7169106388bd8a7dc716910638828826dc7289d0b8049b8e694608c90eb587a6a65c71f6304f285d4c11922999062e4938e10020cf90f8c85b645b5237fd06794bd8e100209d30a9985c042c6a2b1099b1c7f4c2fa523638f2e85ffc7f863ca30b888299450c624630b3587d6c3ff62e230f1e8898c3ad60b8714014898e3db6173b05dc8c18c14a924638b838561c684528638b418818a60c71ee5051c4818e3ec617ff0fd682eb4176e0abf05988868c191221c10535859ac3a761587052a8754c3ac521a38f2e82c6c1936166b047587fec3f0e1e3d0fd18758a794717ff12518a7f269470b870eb14928e180217ff1111859ac14d6) (ReplayFast.packedGroup 6 0x392f85448893c439e29cf0fe287894144a178f0f2782e3c10e21e4d061a89f3c47f2157505c58212c2ba60c330bd982ecc6716084893e7c2a2413a617d30ae987f4c13660873042482aa43ba21ff094e7c7894124a093690e7c2ffc7a9e234f0f26830d4124a08770fe2824942e6e3f4f11498274c2ba60b8b1d848335463153f4f8aba8312c2c6609f311f1854dc669f30c1165448d3e124a1eb69ea7c2ffc649e0b3f0fe282dbc672e1f2f0ea8877ac1036166b047587fec150e2ba89927c793476b5224f8fff87b9c3c9a1e2504b38ed6c531d284f85ff87ffc7f2e15e7040b8da3c531e1fc50bb38ce5c3ace09431cc7859ac2e0e16c29cc7c7bd4431d298f8fff8249414cd218f8fdd829ec2dea22d69b47c7ffc3c4a09669d47c5b542c2217d10b7482024591f1d411a47cc6a42b65248f84fd8d75c17f5288f85ff87ffc4f4e3cd70af38205c3dce1ed3054e85534581e260f1ae88259c521e2ab705334a43e3ffe16c504e285d9c16ce0ce519eb4983e3ffe15c505628299c2ece0ce510734b03e3ffe1ef51f3b87de43d2a35d10f7c857e43ace1567127b859ac2f3616bb0fdd829ec2dea26f69afbc597413a60a330ae9858cc19e6152b14a28dbde4f2616dc937bc7ffc7d6e0a6719cb85d9c61ce2cf784268cc24149924f784fd8dddc10b928f784008597413a60a2b1d3485c026eef1fff050e8279c46ee1da116bb48dde3ffe357716bbc839c14cd3577866a885dc72ef1fd10b0885da45651217791f88e35a7cef1fff1e9b8299c7b6e1d2904f283394696e1e5d0f7a87eec14f61ffb0b4385bd4149a0a430f1e8318c2e4621a09ddbc2004452617010b6a825d27b6f1ef51664859ac2f3616bb0fdd829ec2dea3eb785268290c6d6f1f290426855c415692ab79e5b8b3242cd628b69e5bc74a4516e34b78b3582c6c16da0888945bc30043dea16bb0fdd829ec3ff616f5052688124109a0a4315e44f4de18021fff0f7a8875c2dca0ce50eb385d9c672e096717eb859ac12b61fbb053d87fec2dea0a4d102482134148608870eb582d6c438e0bd897ebc7d8c6faf09fb0b838e08277af0809116987bca67af0c65052a874ec3e7635d78b3585dac3ff60c8710244c75e59660ac290ebc7d8c5992166b0ffd8812462ae0c86956bc300461ce0a40916bc250c14993cd798b38a19c44ad34d78f978cb9c16dd38d784008597441922f56906bc29b47eaf284b062e4bd5e6892294513c98a48276af0c010f7a8290414d6166b0f75874ec6ee60c909cabc7d8c3fd631578bb587cec17f62770972bc7d8c3aa21feb0bb582fec6a422572912bc2ffc14fe0b3f0ea682a74472d38578b7a82934109a0b7d0ea14fe5e3cba1ef50ea88f4a43bd62d8919b34ce5e3b4232e691cbc79743ec61ef50b6988a5c3aa21deb0ff5859ac2ed61fbb053d8341c3e760bfb0b7a8d0c2452f1e5d05ff87bd43d2a15951ae8827e42df21e2f0b578839c10ee1da1197382bbc7fce1f290bb88cd9c18021f6305ff87bd43dd61deb0fed827ec3ca20c5d042e8324414da16410560833043d7e0a93066a82614419220b50f374ff9e18021e5d0f7a85e6c3f36085b062d859ac12d61d6b0bb587bac3bd6087b04dd879ec3ca216f5064882934109a1f0114b34cb9e6d0622e7867987bcc2ba60c3304e985ecc176634929873c5dc43e5120e78f2e87bd416da0c5d1854827ec2ae233678b3585aec3f760a7b1ab3c5bd4109a0a4d14b3c2df41569316785ff8a19c167e1d4d054e85b4c7f4e1e951ae885714158a0877057782db43ae230a89433c7b4c199a17f917794fe9e17fe0b3f0ea68d4c24f4f0bff0fff87c343c9a2fbb053f8205c2da60bff13a38a49c1a2a0c151ce38d744119e0a8905ff829b416da1ebf043b830d419aa16c504e2829d415de1e6f05c585e2c19ca15d305e98834c2f661e730f17821243c2225278ff682f443d912927854482ffc14da0b6d0f5f821dc186a0cd5053a82e2c109615d306198274c2f660bb311fc8dfaa604f166b0aad8ff1e2fb20bd9050c8306459013bc7859d89d4c12d60c1904f58dd4a5b8f0a550b35874ea4b8f0d1d0f294e71e17fe3b5b18e3c2db410ed21c78b90825627d8f36c70b358fd1a6d8f0c010fb1829ac148230c70644833042ca21feb0bb587cec17f624ca9863c7c6c3ad637469fa3c74ec13f624ca9ba3cb32c3ec52747860082ffc3dea3507043b8ed6c6ba208cf15438c11c2b0e1d8705c385e1c2cd6096b0eb585dac13d617eb0bad859442fb20bd905608b34c10320c909823c7d8c3ac62b2b05b14be1e2cd61d6b0aad8561c180e1d63109582d8a7b0f26870ec382e1c2f0e096b0eb585dac13d617eb0b9d85d6c750d26879afd82d8a750f21330bec4aa1e2e522307060087bd43b0e0b870bc3825ac3ad6176b04f585fac2e76175b0b288e2cc2fb20ac1064848c1e3ec61d631a5582d8a6a0f1e5d05ff8cfec16522e4b044487de46ba216f9058d8326c2d5e166b047587fec3f0e1d6305b185c8c11461f230f1e879bc3d7e08630f628335453b60aee99fdcdbec5df60b631e8d8d7ee3ec60a930b4987e7414aa17fb0475822ea5df73d1b13ad4dbee18020bff0fbc8d7442df216af16bd8561c3f0e166b0475829ac193608890644855c43ae20a410577859043e620ac511f88feea5af71f6305ff82d8c18460a93045187c8c3f3a1e6f0f5f857ec3bf61ec5066a825ac3ad60a1b0f8d8322413a21eb113d8859047b653fbb938487afa5f771f630fff87b4c43b61f791ae885fe43df215e70eb38b86c76b60a67111d8baec2cd630ca975dc29ac3ff61e5d1e5d82d8c727622bb8b91878f279770c010fff82e1c3f0e1d6b0475877ec19361f9d0444828742ae21d7104f3829042ece0cd50b2082b1447e23b089c9dc7ffc3ac60b63043187c8c2ece09e7056287c6419aa21731d84488ee3cba1fff05948222416360c9b0b35823ac3ff61f870eb182d8c2e4608a30f91878f416ce09e7043187b1419aa176714edcec243e32217290edc7ffc63e63ef315f58259c5c36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6b23b0c59ac13f60b6d062e5ad8617fe1fff0ff39c584102d6361860082ffc3ffe5c610ff38205c3dce1e4d144e8f97ca2c2096734b0c21842ac20a40b8b0c2db47ead51618fb187ffc75520b8b062582db4509615d30b1982974145609f31c858759c8902166b0ffd82a4c57522a2305b1571863dea21c10b30829ac2cd67980b230c300415120bff0fff87bd43f6e0877053387adc3c9a289d1f2f896e4126e72a11d5482e2c2f16084b06258574c17a60c330b1985ecc145617730aa582ecc13e608491045926842cd61eeb0ef592a84b54149a1860087bd43ff62ba90f838321c150e096b0bb5823ac13d61f3b040d8e2ccb543155105a08324295431d3b1c595ca862dca0ce50e9b9a4842e6d7ca18fff833143b2a179511a787934513a0925053382ffc7c3e29cf040082a24124a0a25059b8eaa41716178b06258574c17a616330bd9824cc13e60849105a854dcda4215c10b80830c47ff96d218600937042cd60a6b0f41829043d860b4119c25a48619f21f1910b98e5caa2430c0105ff87ffc15e22fdf1c009ed04198a1d950b4a927043a7e1ee7059f910849b82166b053587fec148225b905a08793c2aa2081b04759bf02884315c10bd08793c8f820c110aa8877ac1036166b047587fecdf830a870fe282dbc65ce2ba90f9751f06b7821fc505b756f06100208710512821bc4f9e17010be88900c691e0808b6e0c2aa414114dc1860087bd43dd61deb0b8385544168269c196548324293830bff054e90704e80216fea0e0c3004e18252c1356082d04a9820aeb0ef5855443dc25ac18aac8da3ad5830c011cff92204148152c1860082ffc3ffe08172c6082d042aa21deb2a60c59ac3c36179b15bf94c02b18339ff23a0923062cd60aeab860c30043dea1621049087ca43f360c5b04b585dac10f61e7b174451d063c4a16e0bda0c7ffc3dea20ff28c082a74165217290e9f87b9c2ff249410bd0896e43cc260410535859ac3dd61deb24c05250618021e4f0ae297e04c0820a553320859ac15d61deb2b20cf1e42dc16641860087d8c14d6097b1bd882904716616cd0b498564c10de16410ba082d04118217cf0aa8882d417d620c904b5833542ef6172d051f5810618021d3b169f87ceabf030c010f80878848b02166b0fad8276c3bb60a3b0ffd9760414aa173b0f9d875ac2ed63b8aaec0c31942cca0c05061c85d142af234d6a2c0c7bd4f3031eeb0ef5874ec9303343f0aa85c6062cca0c90a8c0c30043ffe72810f4a8d7442ff21ef905fc857143fce1ee70eb38ce5c2ece4c8115bf5ca06da0274013e4058a0619fa0ab4a140c30142e897c818fff9e204417e1ee6a640c59ac15d61ee10f8082782890357010fb15e206491e7f01042e5a20614d648818fb5859ac11d61707050388122fe031f63338091c0456fe166b2b80c74ec76e16701a4808ecfa8e030c010f8098c042cd61e1b0bcd94c0611e21f28b180c7d8c3a7617071e8482952da031fff0b7283394e8024c010f738923c10ba71012480c59acf80171018600879743ec61ef50fdd829ec3ff639ff0b7a87d0411820a4d102482a4c3d260a430f83878f412d6160705de5f0062e0e6c00ae00c5bd459ed6c019ca087d8a980350012a005d00675fe1d3eaa00c7d8c5ffe0b6f0f978ce5c3c9e25b91dff829aaa00316c50ae285e3c7cbe25b897ffc7d8c5dfe39ff1dffc59ac6fad2bff8f7a8201c180e096b0eb5859ec18f62e889cffc30043dea0a6b0fdd829ec71fd2eff860082d046de615509d7fc79743ec61e0304818ef04149a17070b35829ea71ff0a410b7a82484109920ff85ff87ffc2dfe0817059f82a7472fd2b7f8f2e87bd42f3616bb0fdd829ec61ce35669cbfc2ffc4b7e1f791ae8827e42df215c50f1785abc672e35770f5f829b4487e0c5d0f37877ec2d4a20b505b4875ac19e60af305c38574c17a60b630f0585c2c184608050482496fe3cba0bff0f7a8c4fc15de16c5105f85b9413ca16af19cb8233c4b721e6b0ab5825ac3ad6167b0583831ec70ad20bf86008e55c2aa20b411d1f8ecfe18020a6b0bcd829042c421f28969fc59ac2ed60a6b0ff58a4fe78f20a40989fc3394180239570aa882d04547e3a3f8b35888fa547f0a6b0bcd8ab5a447f1ef50f75874ec687f38b30648490fe14da16a3062e8c0fe3bf61d6b1fefc2e1c16c52fdf854482ffc3ffe1e4d144e8c93c6ba228b305c585e2c109615d305e9830cc2f660ccb0ee5879cc1766084919c582aa4653e0cc5060a827142da62f5f040b8233c3cde275f05774bd7e74be2b9f16af49d7e19ca17a112dc8798414d63b5712224b57e7cbe25b90fa78253c52bf284b18afc29b442bf0a1d052e4f97e14d6166b0b838ef0475713a5f840087ffc3fce284b061a8e67c123a2b9f05668279c2d5a0a6d04f887ec414ba170105f689daa573f08010ff682f442fe21ec90fd8828442e01399f840087ffc18ba085d106b88e2c17da09e70b8087f444ed5329f8400828242ba22c9f905885c02693f0bff0fff8dc7c2dfe1fe70f69833342ff233709b8fca23c198a1d950bca85a545fde281f170f8a47c649e1e25160f4a47e17fe298f06668f87e124a0876970fc2ffc3ffe321f040b855343dcd321f85ff833343a9a0b3e960fc2ffc3ffe096706668233a503f0bff0fff829fc199a15e697f7cb1bc123a0a9d0b4e8ddbc4d5e0bff11278a73c469e30c10ea8879343bd609250b35821dc3ff60d070fe282894186a1737059b8aea42d863f4f0e9b82d0c45260cf90f8c85ef46431376f91378893c7a9e252f0f268789417fe08cf0fe282894186a178f05c78c4a410e227cf053688fe4129e157504188ab4a44df0a89183785d8a58df0a890bb18a13c725e0ced1837c2bb42dda1ee30b1f879345d5e162505e2856dc3ede0c35043885ab43b960bcb0ae982f4c17161dd314594babe2a9e3aaf1357c24942b6d3aaf85ff87ffc3b42289d13b982e2c10960c4b0ae9830cc2c661f3305a5828ac2d560bb304f98e42c59e615910f4685634146a08429297c78943c9d) (ReplayFast.packedGroup 6 0x17b3049982ecc3a8215d13de4cec9410915bc986049af26195259c8a5e4c24c455f173c9840082a24d3920cf30f798574c186609d30bd982ecc2e023b2510589672615520848b4e4c20041512165d13c985b642dba1e990f1a879f4528a170104ba8274c2fa60cd50ffa820342ba61fd312a585fcc10e61df305d8820e4109274c98ad2822e2a993080105ff87edc10ee2b410536826dc19aa344930a496d242e0220c904e985f4c2ba61fd30bf9877ccebe23408ada4c59742b4216110bb4825d43db21e35067982bcc2dba15d305e987c0c149609330aa582cac157a0af50ea087f34161961498400828ac2a5615d30b19833cc146622930b8085da43db17a49840088a4c2e0209350aba5c9261002165d0ed0875d42aea0ad5147b8574c19e616d904be83084456578498b2e829b4bf121da10eba855d415aa09350f1a88acabf13165d0f2e82ffc3f6e08770f5b826dc56820cd5053a875d43c6a22930519858cc2a5616dd049e875443c7a081b05218c6028b130bff0fff87934ca6208a10ed088a4c13a61dd30419828cc2ba60bd30619858cc19e60b8b05e585b2c2a56428905b6821dc6c160a66a144c30043ffe7b09230485c5c13ee090f068782a043cce1e3704928bec49a1209b11fd4859ac15360c351d848232419aa29910566824742d597b098600879743ffe1d550b2b877bc18be0a5f05739a424156d6d0998c8829729a131ef50f75877ac163609fb05a8881c419216909861a8ec2419aa092505668bec413623fa90b568247457c17609853f8579c707215b6a304c2ffc3ffe680906338239c3bce1fe7040b8a63c76120cd514258279c14ba7cf10b0e830a46e3d78099b608f44440e1680985ff90fc48012167f1c1c876da80130bff25f88227c10ee0bff1d8483354124a1ebf1b448930467326cf0a5f8ce0e4116e1fb736f8907c287e30bff0beb8e0e43c2d6df18614831246e3d75f18fe2828942e6e0b3705b485a9411b21f191534820e43e061738a0f8d3bc416da0a6d1384826da9de3165d1c1c8ec2415aa0cd50b6e826dcf9e21fc5051285cdc166e16991c645f3c6509664d13678c29742c3a08c8ba78c20041512165d05ff85ffc3ffe75b133388773c2aee09c706178559c3c5e152f0be785ea42ff21ed30f268a274cc620b8b04258312c2ba60c330b1985ecc3ee60b4b051582ecc13e6390b24188d24c649e0ca90604828242b621e29051485c0412820ad905cc825f4ace3167d0ec6599c617fe17ff0fff82be4ca6215270eab8203c3b3e1f3f0f1f87fbc127e1d3f0f7382cfc2f5217f90f69906c4132a74b12a988a12cc9a208c90fe48219414ba086f0536882d4147e0cd51cbb88322b7630c01054d87a6c2cd61d6b0ef5855acfb63293f0ea8576c62c2217691a3487b62eb6317ff2cd882be4ca622e1f049f566c617fe17ff0fff830bc2ace0ccd0f17506c6bd6209c7311857ac617fe17ff0fff82be4ca6215270eab8203c3b3e1f3f0f1f87fbc127e1d3f0f7382cfcaa627531379882dbae9630c2906249964479ad44b18600827ec17f6166b0bb5829ac15361feb0520823241a221550b798c7f1450965d31052a8239419ca1f2f3998829b46aee0a3eb998c7d8c14ba36c12198c75ac170e2f4aae98c74ec2e763f8b0f9d5d4c645ce23e2aa98dc0c43d6d65318400859743c9a289d331882e2c189615d30b19828ac13e65e3193c985b643db216dd0bb48ff02cc6308011bfc886a2f4631f6304728295473c61d3b0aa98a122c4630bff0bff87ffc3b9e157706178559c3c5e152f0be787934513a50312418c54dce0630b6d1c1c540c6649e27730425830cc17663b24b7e8cc6643e063902bbe8c30a41892349eb3e8c2aa4616147d18e9d82952f7a3096b0b6d56f462e820828b5e8c5c442aa14bd18fb185c1c190e166b0bb582bec3e763bd0b6e8d3344e3a217070643859ac2ed60a9b0f9d823243cca0a54b8e8dab4414aa1d3b059d87cec2cd6096b0bb582a6c2cb6083b0ff58232419927750b568c30043dea1e650b32823241536166b0f75877acb5414cd1854a94344a9a308c93268c2a6c3d36166b0eb585c1c2b0e0c0717f854346199244510b35877ac14b61fdb0b839dd4618021551060882d041392171139a88250c2d8573518fb19914412321ec324a882c0c19261d370a9b8261419f20b3705b485a94549220b4a4a8c7d8c3d860b030649826149ca216cf18cc874ba9ca30a8921288ec941092465184398cd8cb4a317b304398574c3fa60cf30f158e42a84a309b305d98574c186609d3051587bcc72156451854187b0a88a30c010f2e87bd414d61fbb053d87fec2dea1e1d31c88290412420c4d0521878f4150620490f83825ac188e4b918b918764ae723155104e482612c7230c010ba082d0410521d9b04b582fac2aa155918b0987d8acb2351212fb05164617fe1fff277087de43d2a35d13b089bc443fce08170f7c857e43ace15671afb9f244153a1ee70f268eaa47b660c4b0bb4858cc13e61ed8be48c797416da0c5d04fd877ec17f6166b0eb585dac3ff60b871a518321c16c65f110461875f445755f11864987d8ade230bff0bfc8870413f216f90b57878bc14d61e6b1afb859ac12d60b1b04fd87e6cea220c5d0f0487ca2ea230bff054e82ca4167e1e4d1d548e71c7b66178b0f8485b542ed2161105e98274412661d40bb08c2ffc17ca0c1505629d0442ff209f90b7c85abc15de1e2f05b6875c461520a9d3df082cfae8230c0105ff87ffc3fce08170bb387be42bf20b6d0eb88759c2ace7be10f7382a7418ba68e104fd85d042cd639febdf0c200415121e4d144e830d475520b8b0bc58312c2ba60bd30b1985ecc2be60a0b051587fcc13e608491945878442e0216d5174585da459261f031a2953b863ec60bff0fff943843fce08173c709c5842e523e5f38708259c3d8a0b6705b68a12c14ba37b10f4987cec46361ec2bc70d7d84153a7160b470c317463621f08b870da584180150e190e09718414d6172923b057d86c8c263610b949ad844382)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa890b2e85d8c19ba15c305e18778c17c60c3704ff9b814c90a15d304d9833cc17161ecb105a825bc144a4fd904df83354105a1fed1a2495216764a3a00b242c200413a617b30b8096414a60a16d9105a8e4342e320a9904b787abc2dde1dc504a1823942ef209db0b35874ec2e0e31d7052a54c163de609f30619858cc17660c4b1a49825d42dde0cd50fe29e4169fb209beac82c200415120821061085b643de60c3305d988ee4c7f16e058b6a85da472ee1ed904df833cc3de615d306198274c2f660bb31a4985bbc3f8a4fd8ae02c59742ec67df9046e833743bc60be30feb85cfc3c9a40051f5489eccc00b2c6905c55001610020a89061a855d41716084b06258574c1866163304e985ecc176609f3321485c02c7f30849055483022fbf308010b2e996e4b1f25cf9067982bcc3de609f30ae982f4c1866163304e982acc3fe60bb306259f3e43c9a66310eba8faa410d20a69066a94be42e720a0d059c54be62c2a16a50ad29ed62f9f31ff73bdc573e61002165d0b6c87b64416a2793063485da4b2f158f9840082a242cba1e5504aa855543dde1f9f0acf825d43c9a0b8b0bc58212c2ba60bd3061985ecc1696154b05d99d5e410921e110554878349af316c905045d5e615120ca90604828a43c521e8cacbcc20042cba17633bdc87934ca6225b30ffe8200c18060a030bf18238ce0f20c210b808274c2fa615d30fe9832cc136617f305c587f2c10e61d75066a9e1e43c224bc916a05e1e62ffe47b9045c85694183970798400855d4171615d304e982d2c2e020bc104c65dee62fde153f0b1f999c28f7308010b2e85d8c12fa0c210b809852413a616dd0ae987ff41806153f04a5879341a1965b9840082a242cba0d01058087d4411a21ed70aab820243c9a09b305d98574c18660a2b0f798212c2db227930aba825f42db972b9840082a242cba0bff0fff98d643bc20be10bf087f843f121e470aa387d1c2f8e0c27059382a9c134e16010f4494d643b425b593bec85b741456162b0ae982f4c13660cf305c58252c3d961eab0b05882d43b8e0a253268974c450964139066a8749c14da4fd9226c8249cc2730c350aba504e63dea09751d84820d4124e4fd90e939d0e410ba0bed058682c0c11061d230416832b418121fe5241c82b0c63121706ba1cc2a7411920865052a82594c07216c3241cc560c128616790ae3580e62e0e0a870b35823ac88a23f40a7ecc29b4ee3177d98b2e878d4ddb2097505c58312c2ba6163305a5827cc2db220b514a285a642cfa1dc70ae382f1c144a08e53268974c414aa086504648bbcc417e091d054e82e34124d6ed98b2e833543a4e0a6d226c855d417160c4b0ae9858cc19961dcb04f982b342db220b50f3e8771c155a0a25048e8835a89b31e4d0ffa8249cc1b220b50ee382894ee3160d9857987bcc17a60c33055987fcc176608b90b0a85a94f6b30931050456d663e061f6913c98c9243e715359b8188751ac6b34589289496164ad3216d50ad0858442ed209750f6c833cc15e615d305e98292c1266154b041582cac3a820a890b2e85d8ce4b208ed0b7682c343e066a598f1a85b7294b31e5306095c96615ea0a890b2e85d8c2ffe1e352da485b743e060abd058685b242e260c1cac2cc2004151217630515858ac3c5661490ae982f4c3fa616a104d9833cc2fe61d730439877cc3b5616d91c86830843f820bc1041c825d42aea0cd50ffa82034117216150ef2856943b4a0c093d9497a6410920c130b8e854a2bd330bff0fff8243c18be7608ab4cc2a242ec60bff0fff90c643eda0ced05768235c121e0a1f062f87efc14fe15e70b1f9c0c42b6e1da1238c9dca419aa08bf338c8574c19e620b511f1831bc3ede1dc53b8cdf3c4153a20d6b38cdac64100147198536822fc19aa7728b58cc274c3b9673198b8094c663f6209350b5650c6618021fff3ef49c924e03208a12e0c984642e2e09f7068782a043cce092505b69a862c2335e19052f82db4e6515e19860087ffc16da6d293b348595c2d020ae704929a8669a122fb10b358fea4153608c93e0cc7874da115c1985ff87ffc3b6e08b70f1b82adc3f6e087705338785c8c5257e8b80cc59743aea1575056a85b7451ee097d0ae9833cc2db157e9bbe89e92413a617d30ae987f4c19e617f30ef99d7c4f9e25f88bef4c2ffca0d208a10ed088a4c3f6a1db504e98774c2fa615d305e987f4c19e617f30e9582f2c3be61dab3a349b4a4f9d21db70f1b82adc3f6e08770f0b9df44ebe2284b3268931a2f9d30c010b2e85d8c3ffe4f693b348595c14be16810573824949a122fb10b35826c47f520a9b04649d5a453214f698600859742ec61fff0b8b8343c15021e670492934245f62166b04d88fea4153608c92c949d5a6123a15ad04d18344c3c3a0c13052e8568c3bf616dd0eb587c0c3ed20b87055e8308c2ac5766985ff87ffcfa5273293be8971a43fce081704928a12cc9a20a5d3c0482322b8d333991260931a668820a5cba34c2db4b0d15469864c85b72c8d32369046c8248c54d158698fff878dc156e54c90533541a610020a890b2e9cf24ee520ad5066a85fd43fea080d04da85b74b9520cf305798574c17a609d30a9985ecc2be60ccb0ee585cac2b560ab30f3987fcc13561fab0b8082b343d324ea90424829c4144209290b5653aa62ec615a5055c822e416d208390f1882c8c3d92089504498304c2b461d830abe572a610020a890b2e85b6447c61e990f3e85c044a961dd3041982f4c18661eb305e585b2c12e20acd0f1482ab2ee53165d04ba883243c6a36f6bd94c2db414da09b6b594d4484693d4b298f7a89db2e6530bff0fff859fc70721de6be94c7ffc87e20c66b694c2ffc3ffe09f70ef78227c11ce3839045b564a63ffe1e670f1b824945321512984008597417160c4b0ae9858cc13a60a2b04f988a4cbc614629840082a24f09254c90ed09e0a4e7920a2b0f15985242ba61fd304d9833cc10e664298b6c87f04b7917829854485b542c2217690f6c833cc15e61ef30ae982f4c1866) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd30f958322c2fa615fd0fe2828942dde096f25da961d42e0171758fe2828942dde4c7504b75f9d610027835066787684a76a1fc5051285bbc12de40752c3a931d43f66087305e987f4c191617d325da85c0298eb0a893b1a8282418121dd10ed882122b0eb08e90be882c1414120b0b303acf924ec6940758400826cc2b6615d305e98274c1116170b25da85c0411d217d1058252ed62f620a99062254ed650965635375a85cfcbe6a4f350400914d42e021635105885854ec6a17b30fd98574c17a60b0b05e5834142de209acb75ac20042ffe1f0d27ec826fc19aa78b53a5a832a4ec6a1fb3043982f4c3fa60bcb061585f4c113a7318ba5ac200415120a0905e8920d2f16b080104d982ecc2ba60c3304e98212c2e0209350b3a57cd62e7e7b35279ac26cc2ba609d30bd99d8d4efa97b358400914d42e021635105882aa4ec6a17b30ae9832cc17161675066a824c43f620808a29ac2a242fa61fd304399d8d414123b25042482f44137e20d7048e830d46da17635b5e482a22ac6b16d52d1a8c57c137d7a358b3591602b46b1fd105168272c17a615b333e882a243fa20a090516832a475a61ecaaa1ac835c14da21093e785e0d63c4a3e5f12dc8a02a906b20b12a425c0d6100209d30bd985c04151223b9050487744109177d5840085c042c6a20b10fd8826cc662209aca5eac2ec43fe173d5861a94f5610e216ad058e89f3afbab1deb0ff5859ac2ed60a9b057d82fec1192161d10a482172d3ab08010544878442c22170104e98774c2fa615d305e987f4c1366174b04398212419520c090f14828a42b1952d58b8085b549aa942d58f6185c1c150e166b0475829ac103664d592dc8754289ab17070443963562cd61d6b053582d6c4b7239b0b06ac2ffc3ffe094706668569adeab0c010f2e859a43cd215d8b3aac7bd43c3a1e65041482954112225b913c454d5619720a150f9c50d563d3624c10eb5855ac4b714d55861a859d2eaab0801054482e2c109615d306198274c2f660bb30b808212412822af8bf2ac5744591e67d0b72ac20041512165d04a0827a42dba0a2b0f158574c3fa609b3043999f4414120ca904245715615f26264b62ac30442aa14c55854487ffc116615b30ec8832a414520c08b42ac54a42ba61572b82ac2f4c2c5550558515878ac2ba61fd304d9821cc14120ca917a055e56141267958fe885c028f2b0c01195887d042bb16b958448820a2972b1e5d0bbe85b0aa72b1e5d052d87f6c110a0a850ede824629b2b0a89274a9e654f7916595852a82194119179958400859742f6608730ae987f4c19e617d30f1585b644f265e64a74ac200415121e110ad282aa418120a090ee885b2417a26d15264a833cc2ba609d31c055b25612d6083aa64ac20042cba17630b6c88f8c3f82170104e98774c2fa608331afb8574c17a61fd3061985fcc11e60bcb0ef9876ac2d960b99041c82b343a6a1e7d045c82ab411060d1d06095b4563ffe16df051f8755c3a7e1ee70437831b4dc2a23e305b78771441ae7cf11f2f8dee442116e1585ff85ffc3ffe0cf3057985bcc2ba60bd30fe98292c2b16154b046582bd4129a0d0d0f8190d92982b0801054482ffc2ffe1fff0f869b794b9ca0cf3057985bcc2ba60bd30fe98274c2f660a4b0ff98562c2a9608cb0b8082bd4129a23b90424878442b4a43650f8187da415716de585ff85ffc3ffe16110bb487b6419e60af30b798574c17a61fd30bd98292c2a96082b046582bd4129a67d1040082a242ffe08490654828242a821fd104868783411060c1cae72c20041512165d0b6c89e4c81ca17010f4c87f04477216dd0604878ac15522948a072c2a2417fe17ff0fff8274c2fa615d30fe98262c12961f4b04398592c129a0af53de490d9615121e110554828242d920bd10eea87832cacb0a250fe2856baf2cb08010b2e826cc176615d306198274c14561ef32f18579967f8216dcb732c7ffc19ae1de70aef8dccc8ccb09fb05fd859ac2ed60a6b0ff5949966f721d50b132c7ad488ca50650fab8783c183e085f043f855fcc6b144658a9282e5c2dee15ef058f85a7cc6b15065840082a242cba5c050f86906941a020b010ba887d4411a21ed704eb87f5c101209b305d98574c18660a2b0f798212c2db220b513c987a5c2dba169904be8565c12ea1dc5066a93f6416ad41a5840082a242cba58250f2a825542aaa0add052b87bbc3f3e095f0aaf87d7c3c021f5d04ba82e2c2f161f8b04258312c2ba60bd30fe9830cc2c6617b30fb98282c2d5615ab0ff98552c3d160bb304f985b643db220b505d790c943c72093905868ec9410920aa926bc50c9615120bff2892930943c2215390424832a4b44a0c090fc1828a43b621629361254496151217630441874e418265a25042482aa414120bd105cf828949fb15a25854485d8c19521f650604832543b620a290fc99b0962cf20b98a612c2a24117216150ad28302417620848ac12c20041512165d34c290f1410d20a69057b8583c3db20cf3057987bcc2ba60bd3061985ecc3fe60bb33de4878442b4a0b38a1e2c2a242cba1763202290714dd8a16110bb487b6415e60bd30ff987ce416721ffd0e9298d62838b1763040985efcc6b16ec5840082a242ec657450e928247c13121d8928949c924918a0975056a833543fea080d3222983642ba616d904e985ecc145617010f4c8a502918b60c50b6c89e4cef0960c5867982bcc2ba60bd3147b87fcc3e0626c0aba2c20042cba176331ac85ff43ffa15d70aae95514ef0a16d906798574c13a617b32c8285c02aa8b080132228574c13a617b30b809691417660c330f798212c2db220b504ba82a642cde0cd50677877149fb216bead22c2004151223b90424878442b4a0aa9045c830243fe61fc105e982bcc2db164458659826cc2fe60b8b0aba825d4101a0cd5297c822e2808b0a890b2e85d8c3e4a0a0331ac5de1610020a890b2e85d8c12fa0c2130a485c042dba264104e985f4c3ffa0a030ae987f4c136617f304398ec9410921e113a645a6161002) (ReplayFast.packedGroup 6 0x8e50bd987ecc10e66e1d0ec78574c17a61fd30f1982e2c116617d30b808750491ba6e54b9eec200418020a890b2e87ffc122a0d1505f2940042aa20c1105a0829042b82465d04648332410ca17c9052a8217414ba08e5048e829b43b1e094f066a97d7413e20bb1042485ecc3f6608730ae982f4c3fa61e3305c5822cc2c1617d30b80875042e7a2853246ec7ef414fa0c7d0f3c859d43c9a1d90afaec20041512675d0b809d5745401675d8b2e87f442fe209b30ad98574c17a61dcb0499875042e7a2853043e831f42b59755d840085c0413a61dd30be98574c17a61fd305b985fcc3ae61df3224e8d14c2a520b0304c887b0cc0721e4ea32ec33946f617a5d8ac793c743f4a3e5f3268974c414aa1fad3a2e9400419ca4c5db5e882322e8bb0801060082a242aa20c110b8882c4411920a41061485ca419ca15c1106b85e3c129e5f1d0438821248f3b17b304398574c3fa609b30be999e541011639d9bfe826ca873b1fb3043982f4c3fa60c8b048587fe42f09659dbde887c1a8b3b7bc905445e676148216e12460829aa933b0ce504645c676f06a0a2505c7586763cba1f630b0190b543e9d6e9dbc1a82e3c144a2ef2ab4ec30041a2217c905208806410b96a9d8b2e85d8c11ba15e3244658a7615120849358e96272b93b23f904e989f3c2ba60ca904d987fc2893b165d0b9e877a2b13b1fed0f645a2762cba0ccb0ee5828ac2dba0acd35f65fc763c225f1d855482f44fa394f1d840d823acbc39571d8fd882ec4d63a551d05e898c72d63b08010544858443c223a00b18ed547415527d1d8ff6828243d9215b305e9879caaa3b0a893086821242e2a17b31690822e2923b1e0b0485944762ba61fd304d9821ccf4395e1d85438b2a2dc3b0a0b0b058574c17a609b30fd99e876ec6a0a08ad0ec23e440422211045c5c8762ed21611059c588764602421d847282952f83b083104048b6e41a094c1d863682874a7d9541d8b6e828ac2ba61f2b04fe560762e0e0a870b35823ac14d6081b2932500763d8627f110a457fb611ca4f4cb7f6c332cfbda0acabbf6c7b2c139615d305e985ecc2b6675ecb5f6c597410fa0c7d04d654fb68cca0a5cb1f6c28ac3c567ded8ae987f4c136608733af6dd8d4181155ed8b2e85d8cce9a772d04ae82cf42a7a173d0e9e97db418120809044a85854ec6a08310ae685ecc3f6608730639829cc2ba60bd30fe9830cc2c66094b0fa587b2c2f560bcb0be98792c17567cad26368224c18260d1d0ad682e8ccac940ed8b35829ac6f715f6d840082a242ec609b30ad9876cc176615d305e987f4c186609d30f9985ecc2ae61f730f058222c3b160a4b05a58772c2b56086b049985ccc2e16168b0aa58272c3f561e8b046587bcc1156763504249a2b4d35a08ad3236858b43fa21701263685a442a521de5040a87d9479654c6d85ff85ffc3ffe78acb236c20042ec60bff0bff87ffc2fda15cd060987d942f260ba30429854a43bfa0805058290eb414020bc10b4887d64129a0af5057c82444121943ad840087ffc2e021d410b088303417ea17a50b468325419f20b90b4d6c20042ec60bff0ad69f2b42fda15cd060987d942a5217c1045a82644151a1e530f0a87c542e0a1dfd0ffc87d64108a0b98be56c200417fe17ff0fff858b43fa21701059a9e2b6129a0af50b065a2b62ec60bff0bff87ffc163a171d04a682bd4182617ed0b065dcb61512165d0bb182ffc2ffe1fff2316827342f9a1dcd0404826cc2b661db30ae982f4c3fa617b305258772c145615ab0aa58232c109216dd043e831f42b5a0b1d0b8e8253415ea0c130589858328c5b08010b2e85d8c17fe17ff0fff99b34181208091d92822543fca16150b8a9d8d410621fd10ae682f342f661fb30439831cc14e615d305e987f4c1866163305b9833cc12961f4b0f9585eac3a6608b30b0582f2c2fa61e2b0f2582eac2e0216dd0f9a821f43f7a0a7d0ad68288417fa1f5905f495b3418260d1d04a682bd42f22160d049c831e2ad9b0883044959b3610020a890b2e85d8c136615b30ae982f4c13a615330bd98772c145615ab04e5821242dba087d053e831f42b5a09290b8e82884182617010bf687f4413aa162ca7a6c295446021fa1302059d3610020a890b2e85d8cd71a087d3326826cc2b6615d305e98274c2f6615730ee5828ac2b5609cb3b1a821242dba0b3d0e9e820b4b46a17ed0b808304c14a60c530a9485f042d59664d8400859742ec60bff0604820242e2a76350fe885ecc3f66087305398574c17a61fd30b19833cc3d961f2b05e585f4c3c560bab0b8085b74167a173d0e9e820b42fda0c13062985ab43bfa0c210fac5ae361002165d05ff95a34181208090b8a9d8d43fa217b30fd9821cc2ba60bd30fe9833cc3e560bcb0be9878ac135a1701063e830842dba173d0fac877f2ad1b0a890b2e85d8c136615b30ae982f4c2f661dcb0515856ac1396084904d687ab418fa171d0b6e8304c167a1d3d0bf6820b2911b165d0bb182ffc2ffe1fff066e8270c2b861dc305e185f0c3bc60be30ed385e9c186e1e8f0b4f8337c2afe09ff0eae85d742dc615ff047f8305c3da617a90bfc83334dfea083f3ffa94fd4b419610d840082a243f620bb1042485ecc10e615d30fe9826cc2fa65794ad06c200417fe156d3c1a827f4199e1f2b04558574c186609d30bd982eccd01a71753c06c7a8419421700b406c7d8c7cbe284b1bdc8297461823940bffac31dc3ada34b8b7fadcfd418ee092533fa55fd62ec22348b3fac2db47cbe284b1b9c8d4e443822070b9fad0fd4a7eb15c53c1a8333a87eb7e750f26831d42b6a17b50b9f933d4136615b305d98574c17a60c3304e985ecc3b9609cb04559ebd417fe0a250fe2857f412de40750b775ebd610020a8927ec8a12c137e5635051685c0417a208490ad8826b299eb5b75327a968d4f20964f5840085ffc9eea1fb3043982f4c3fa60bcb061585f4c2e0223b9044e94c629eeb0a893b1a828249fb209bf05e89ef22b6eb080105ff9c5d42f661fb304398574c17a6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6d0f6f94c4c14aa096335c182514a72a1faf1450820c416d216a52b518cc82a6271fc52af6821c43add7d13bcb293052ba270c010f2e87bd43f760a7b0ffd99ef42dea1f070f328787412d650c3062382484189a0a430f1e82a0c97217613986094c0c3aa166138ab68ee628c270a9d3e09855b418b96a13854d87a6c2cd61d6b0b838301c40917c13860083124153a58130f8090c0c7f2e1d510b4a8dbcab0271ef52009859ac2d761fbb053d9700280270c010f75877acfa864b28a7f1d278c145e174f057c906928fc779e33df1c30043dea2ca9278e85c1c6182166b0b5d87eec14f616f535e882324153a57bd04908b3daf3c70a9b2cf1c59ac2e0e2ca8a4f1c7ffcf20642233f7187b9a83c7271106435fb8e18021e5d0fff8923c98c6676304b3878947cbe64d11654823242e0e1f070443829942cd6096b0eb587fec3c0e1d9b062382d6cf1c71e1d0f41829743b260a630b91878f41486776305209ac8c3fd217d8bbb1c5964196a0afcb3b1cb2a42e0e1f070643859ac12d6176b054d8311c3e7608c90664829943ffe1e1d0f418297410ba1d930536824742cc608a304f38295416ce4e5104b2820c43ace5055047285d9c10e26fed04049db0c136615d30f9985ecc2ae60b913b1a854a45e814c638fff8559c88c65c5504b35118e3ffe1e251f2f974c4c9a24fd904648279c19aa7fa38f3297e8e3dea0a5523118200418021e5d295199ef42d861ec30b358250c14860a5b0aad87f6c2b0e5f1104b19ae0c128a1d4505ec857643e821d6904de82904163215c1054282744ad46170104e9944742fa556a38b08875043c6609330ae982f4c2f6615b32e7e54a8e18021e5d0f7a85c1c3e0e08870b35825ac3ad61e3b0fdd829ec3ff609eb050d8766c16b616f50f0e91c8c4f120bd90bec8cac414822fb30af251c8e18026b23399182902d6470c0105a096f42e6470c010f2e87c0412421e2133aa831342bb216b105218df42ca471fb131f69bfb4ed85592385448274c2fa615d30fe9826cc10e63b253b1a8212414120c090ee8821c4cac946238f21832742d8617070b3587eec14f616f505265088ef06a56c30f279d3c49e3a6423326893172c84708010544859742ec61fff051287f1410de0b6f04388cb9cc7da6fed2f419db0c2e0217d1047482024136615b305d98574c17a60c330f9985ecc2ae615ab049985c2c3de60b913b1a8900c3db23325050885f94142a16dd0424854a42e0a171d0b118304aed87093523fe55b0e491e4cc3042e9cb0c6de664d12a8152b0e17626b1cb961c3004132a7cc30f8096c0af9876c010b83859aca1854cc3860083274ba86534304ca9430c2cd60aeb0ef5959043aa150c38600829ac153667bd0520823243e0e0a8706888787412d608eb0ecd8206c105217410ea854d0e18023e5f1b799f6c2fa873c790ea85750e180215c10f8098e0c9fb236f32e9899344ca06094f0ea88554411920cd53cbe8304417920cc90b888272414aa158f2228980e42cd61fdb0ac3859742d861ec304a18290c16065f110ec78258c11f26b830ac282514150a0b8f041885a94923a08053dc1825d43c6a16dd0f748781415721f0b0fe98202af707178b3aaa8e922d70715e50631854ec3ad60986b1c1c20042d2a0995051287f14ad060b8f0bc7821c4bd0617011d478563c93072ca9278e85c1c2aa2166b0b888f322bd0709d313e793a0e2ba609b31d9255a0ec5067a830b3585c1af5072ca90b619715412861ecf197385b3ac5070c01054d87d6c13b61ffb04648812419921f0705438787412d608eb052e8286c3b36081b053685ac410521d51272885c443c425c55061c855e42d9d5b03842e90c0c3aa22e212981c77ac2cd667bca181c3004124239ff15ff859ac2e0e2048aa81cf5042aa165039b799b7443aa17903861483124d6516903857c9cae292070bff0bff87ffc3efe17f905f35f80e17fe1fff054785fe43ccd760385ff87ffc128e17f90ad35e80eb8aa162ead01c59ac14d625b8a501db25411097203bb1a8bfa483f9620384008208418420c090b8a9d8d4775216d8aa01c28ac3c56152b0ae987f4c2c6609b30439828ccc00776352001c2004b9fa2c9eaffec96e44f916ffd8b8a87b629ffb390b056c87b64f9fa0b98a3fec2a242cba1fff303e907f4416209b305d9909442ba60c330a9987ccc3b96084b04ba82b5419aa16dd056687a64a6320a21049485e4283fb165d0b8a9d8d42f6615d3067982e2c2db209750f4c8cc62b5fb09d30be98574c3fa609b304399d8d441617cfd8438883cab9fb7b7d05445b3f6151260fd33e88ec94109217b30fd9969442ba60bd30679823ccaef960fd84d982ecc84a215d3061987dcc3de6577d85cc82b62cefb16330b6a8a302f6fb67d13de456df615aa0cd514299a274159a15d335f6826cc179620b105e987eccec69557d8b2e85bf43dfa16dcbcbec200414561e2b0a958574c3fa6163304d9821cc146676352bca539f62dfa1efd1649559f613f658d50efd519f65fa60b8b04258312c2d120ca90ae9830cc2c6675550bd987dcc16960bb304f982b6469260c091c8582e643c520a29051a959c2c0fb1e4d144e879344ee6324f042588b4c477157bd8f7a88622cf7b1ffb102451ef6b8aa1fcebdded8674dd3a08a138ce9e0d4fb7953bd846498ef62aa221492b4e5f6f62ffe1f170ba782d3c2a9e0ac705c79e97410020a890b2e8f97c509664d12e988dbcc3f5a73dd3e9e830a462be094f066a9fc74109217b30fd9821ccde7a15d305e987f4c3c6609b3064585f4c12161ff90fd89ac742e021fd10ea082824dcaa1fe5043e829f48cba1f850bc75bcf610020c010bd9821cc2ba61fd304d985f4c1012633d0b8085704527d633d8fe88c57c129d7d3d84008300411920cc904328295412ca5a3d0aa883044168217c905208217414ba15c1048e829b4129e0cd523ce82004ec6a459d33ae98e72b47b1fb10aa8928f610020a890b2e87ffc182217c9052e829b4129e087105d883354c21a178f042485c542de2) (ReplayFast.packedGroup 6 0x1fd4aad5c30043cba5eab0520829ac3cd668810b35825ac2e0e678b0f5d8ff22bd571e5d0fb1875443bd61feb040d9622c2cd6176b0475833ac15f61ffb068382fec150e1ec30b618aea4d1562e57059482d4c16864b951ed45a2ae3ec621491a905c2ae2ffe177f1de085ea461817f2b8f2e85ffc3ffe15593595820f43bae177f0ff385ea4c3396b2b8bff87ffcca56712b0fcb827dc3c3e08e70bd4823843aa21e251e78594ae2ffe1fff068782efc3bce17a937325c4ae2ffe1fff3fe585b5c2e1e0be704709e0d4172a16a904d48232415366dcb0f4d5a8ae4fc21f74a515c5b0c2e0e166b054d8f1b411917c2b8f2e82df43aa21deb2c45859ac2d7616b4a215d3c744419782b8f7a823241536166b0f75877ac2e0e69c105a85ff2e18021e5d0fff9af2c2cd21e690f3385ea411c235010eec5af2e3ffe45cb063385ea411c242caa1e5c2d8c15260a5caee5c2b343d596dcb8b35875ac2ab6170706039832a8b9766cb0f54856a4172a08c9054d87a6c2cd61d6b0aad85c1c2ad60c070f619f62ce09566cba16598b2cfb157acb8fb18b2cc3d260a55042e85ca4429162cb8f128f97a85971f632125855b43c4a0a5d17a59532e2b0e0b870bc3859ac3ad6176b0ffd8221ca197175b3065dc12c3d8540cb840082a243d9615cb0ae987f4c13a617b304b985c0410927635050896272e69716f10f7882f44c219434b840082a243ba217d11d005352e2cd61d6b0add85c1c180e794b8f618d7e42d85694b8b2e8222c145616dd0bd19c92a82970873179885b72bc971e93052e5b92e1a260c12a725c2a24fe3a080923598212413667635058e82644d0a9724b8acc82912a4970831043887fc2849709fb0efd82fec2cd61d6b0bb587fec16b61feb064387b0ce0961d512d605c12e3cba0bd90bec92e54137a1e3cafc5c75b46e72207113f482222af170a9d046459e2e3cba1ef5065d856ec2e0e1f75047a87b0c3d7a0c6d0fea5f62e18020b610530829029b170c6d10af5d62e18125cfd1c055962e10020a2b0f15854acc7da15d30fe9858cc3f6209b30439828ccb9fa1700a745c56c41091768b8f7a943caad170b0b0b858574c17a617b30ad99e872951708c9186082a74506a39fea145c300410221550ae45c30043ffe248f35099022c102209470aa89622e3bd6081b0b35823ac3ff60a8710245022e18021fff2b3985d4419a20ad10b6882c5c2f2e0a57046b8575c186e0c8104c08292412920c672a85913cada17166b2685c2bac3bd64c0aaa85c7bd459524f1d0b8387c1c110e0c870b35825ac3ad6176b04ed828ec3c7616bb0fdd829ec3ff6083b062385bac16b60b870f9d85bd4c3e608973a05829742ada4c0b8b7087542e81753f30b4a828943f8a09970ecb821c4b7e617630689828742eae08310404826cc2ba6088b0ad58304c17460b65052256fce2e321f190b4b8250c2ef153f38fb1828742eae0a93161c82d8c132e156d0ace820c412ae22d72a019f0cc2d2e425136e093942c3e71f630f129dbcc99e60a930ab682d8aede71e5d052e82174193a16650f418764cbee6172304a1878f42aa208590aec85ae416f14cf38fb182a4c16c6159d167b513ce152e7d730f128dbcc3dea7f732879d9ef42cd61eeb13b65fdce3dea5372afb9c797414aa15e53db98298c2e4633d10fa25edce3cba1d9304b182a0ce6e708630f1e54dce3e0e096b04f589db2fae70897057c939cc12ae7d130ab682974143a6972bcb9c7bac3bd6276cb4b9c7d8c2eae66b33f399b00486620886bf39c7f14abda08710ecb539cea8067c332e2a559ce3ffe5e3304338599c3ece0ce70af385f9c182e74b30ab39a1cc12ce0af90fff944cc2dce6473aa01911ce3ffe16e73e1998d62d0e71fff0f128f97cba624fd904f399acc976677b3054e8b422ef671fff046487f2414ba156d0b738335499654bb38fff8295412ca61b3046497e8c11aa0cd50b73855b418ba0a5d064e8db04a5461d6b0b6182eec2f1a0b74b0d9c7ffc185216e506728bd043ace1767043891acacd6715a53f8e51ace100217b304398574c3fa609b30be98202410621fd121ce826642e014cb3bfd182322e9670c010f2e87ffca26616e724f18b2a42e0e1f070443859ac12d61d6b053587d6c3ff61e0704f58766c2db60c4705ad9500cf86609670f12974cc11920a653c71574ce3ec61ef5062482a74731e085d051c859943d261db905dc87fa43e2151338ab6984ce18ba0a5d3f19c2a7468815e33bc1a918cc8fc6156d062e82a7493054633a30982324199266132e19821742f9241e3122299ef2f8676a9d2abe570ce193a0c013b099744c2cd60aeb0ef58296c3fb61d3b0b838561c2aa21ec30b618304416820bc90be48272416065f110ac18250c148616e1052e8570414da64532a299f54c99a655d3042b87bbcbea555d3840082a24eda65f530fa8823443e2e1e570f6b87f5c192e08092e2a826cc9da739492abe5db4e151217630e9282c943e4a091f064f82fbc3f1e09cf059796874b8aa4c55382a955f299a71f9f0bdf879fc13be154f0fe7831bc8f7a0af90b5282da4aafa0ab91690828aabea70a8924a98313c2b9e0baf057c85a9416d20ab90bf987fcc2ba60bd30bd9856ccf7917d5384008597410d20c690534859dc12ee5355057c87fcc6f121f58a4a9dfa4c2cba176323c99c94c94a615c30ee182f0c2f861d5d0bae85b8c199e43f52e2a824ba94a7405327f15c94e2cba1763050182d74145e174f0b5f859bc55427852aa29c2894130964538f2e826f4123178538400820c42d4a0b692b5195c74bd061700a029db64caafa0a5504b182594d706739304a294e528f270a890f1598fb43fa60bb118a45ce4e1002158f05c7928f4bd063a8f0b805b64e10020a250fe29648c2e0251932abe8563c2f1e0b8f04388ea3aa32763ed3cbe821c42edd7e938b27820fc17be0bcf057c9f44c10020c013b099744c2cd60aeb0ef5874ec2e0e15870aa887b0c2d860c1105a082f242f9209c9058197c4412860a430b70829742b82)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b478f869722a968f7d1328fd5cd1e669e7613307d9221c3b420ca10f50955ec2dbe0bcf04e98774c2fa60833057c8574c17a61fd30619826cc2ce617f304c58252c2c160bcb0439877cc3b5616cb3b1a9a61ce08e6447061494becd88e0a6d0f6f5b11e83f60a2505d88f0cc3f5d644785449ac74109215a505368949c3dbd7047854498e1c18526b1d042491a1c2b4a1ef10b6482f4415720acd0fb487754161a170d0446832342d596387854494bec19925607042487b7c5de61fc50512875bc3f5e1db11e195a61e3b5a1df123438bbcc3f8a0a250eb787ebc16d216a50b9c820e4132234a8a343c2a242ec66b1d04248569411720ab90f64820e4df560bed040e87ee42f7a0a5d0609827ec1726166b068382d0a910f60070ed69021c3f5a0bcea043c2be43f5a4d07061482a245de61fc50512875bc3f5e0b690b52977ecf9f615d30bd99d8d410921dd1043882fc29a0f52fb06648bbcc3f8a0a250eb787ebc16d216a52efd9581c3dbe083135fd9781e151276350424876c417e15607beea8587416a20a5d06888272413f626590b35825ec2d994207854482da42d4a20b518cc833cc15e635f72d288574c17a608490af987fcc3c223452b003d1cec179e0af917799bfee3f8a0a250eb787ebc16d216a52efd931d4d7f717b306398574c18660cf30bf982fccd3f55dfb84d9856cc176615d305e9830cc2be61ff30f799a7ee2e721f590f8c820e2a3f779651d92953ea83f71f631b798a12c16a217c9042e82d4c133a0afb0b7d859ac12d6158704038c242a5f70c012eb587c04f0557cfb867985fcc3eb20ab9054c9ac72a9f70a893cb2936542ed267d113d487b6291f70a89335993a2cf2f960fb8600956ac3e024e6aafbdc2ffc2ffe1fff05bf85dfc3efe08ff0f938229c15ae16d705878587c2cbe1dbf05f3995ec172a16a904d495342aaf7780d0400595ee2ffe405b0624833249cf60cc520bd82edc2b8a5f9aa0bdc5ffcafea0b4f2ab58bbca9cf71f630bff992ec176e57f505a7916ec669e0c2f3c3d8777ce0d60d110a9882d44103608eb054387b0c46121e9313285e1ee3d6a30c10bff87b0cec260b03049f879349776229304e9828cc2ba6163305c5854acaafa31b90ed68ff8a977753bb06128bbcaa77717ff053782da42d4a4dbb0ed68c6e29b7727e32abe8954c11aa2760a2ddc5ffc114221c10fb08598414d60b6b0eef859ac2ed61deb052d87f6c2e0e17db0f618b2a416060c2f2f889914c15f21551060882f241392436b05378f014580a4ed30bf9592ee2ffe0af12fad9c0ec3d6a5f9b0aac97cec669e76130fd691ceabe771fad221d82194b676473b278e9af428e7774f13d9dd962caaf95b3b8600879743dea588b351d85c1c3e0e166b04b58776c3f760a7b0ffd8766c10760c470b7a9d8ec907609210aa8831342f920a430f1e82a0c3d461d92bb1dc30043ec61f410ba09ac8c1526436ab51dc7b0c595267bd0b358296c3fb65f1105129b0ee1802643b0fa085d041309643bb2299ce42887717ff05378af8c6fca557ca41dde6741801703b8bff8777cdf360b4f236d825846f720a6b0f3582dac3ed668810b35825ac2ed608eb0ef58296c3fb617070ac382c1c2fb60a070f6185b0c59522ba9058197c44c8a60c2f143982be42aa20c1105e48272486d60a6f1e028cbe43b5a1e62a36dc30042ffe706b0f808590488560d112515830bc16a20af90ef585fac1036588b0b35875ac11d6093f0ffd82eec170e0a870f618d7e43b5a5deaafadc200418020a890b2e879743ec617ff04509416c3bbe6f9b05a79c1ac19421ea10f80910ac1a2217012515830bc16a21dd30be9828cc2b060af90ef585fac1036588b05e987f4c2c66166b0eb5823ac127e160b0439854ac3ff60bbb05438212457521ec3065785d9413221e79064c85b74127a2cb30f1e82df43d261f7504e089942a0b717ff0ed097e6a80b717ff3bcd97e6ef06a0b4eb7cdc5ffcfe561ddebbcdc30042ffe15592a4d87c049d3608a105d087e84aad60bb70eef9466c11920c290fd699daccb16093f2abe90c0c752617290512974c46f61519b854d9e78c8337166b374d5fa6e144a16a305b15ba6e3dea7972a74dc5ffcf0560c293b0987544127e1deb0b3582a6cd6d64c9b3e4d87684d9357c9b8bff99dacd937706b0eef5326e2ffe374d05db5526e2ffe489b066285714aad67f1b05db5226e2ffe5f1b05db82494b2d67f1b9b44975aabe370801060082a242ffe42eb2eb5830a4ec26093f3d0d8768419421ea10eef85c04e0d609d30be9910ac2ba61fd3061785fcc10e60af9358e82124d2d615a53975859ac3ff6666b0f2e87b0c16060ab937d585ef45e217a1b860085ffcced61ddf38359a5ace5d6166b04bd85b349fd61dad0bd6823d4157e1dbb05dd82f5412d61d6b0bbd85fac110e0b510f6183304be220b2ca7f5c30042ffe676b0eef9c1ac2c82442b061782be4d2d672eb0b35937acccd65deb8b618560cd3d54deb860082e1c2f0e1d6b0bb585fac2f76726ab4f5c20042ffe1ffb15d4832bc5fe21fc52c918289411de1701053787c642aca1e9105b487d6448a21e78b975c30043bd615bb393550bae2ffe08a136b5824fca9d60c292eb5553ae2ffe1ef533b58777c6f7209610535859ac3dd61deb0b838ddb2fed708011afb9e654f2ca17013b1a8fcc2ced71fad2a01955f4649d5b6b8f918798ad6d717ff066285714aad6335905db50dae3d0a4c6b04c2575aeb76208c8b6b5c3004b1166881149f555ae2ffe0cc50ae282edcb2d73e5f10e05a5ae3cba1d510ef58206cb116166b047585aec150e3fc8a735d89acb03a7c2b0b61599ae110e0a870eb5823ac1776081b3935c7dd4a4d716c105a8589ae3aa217eb0eb582eec2ada08f4a635c77141409746b85b485a942e09646b840082c2cad1615d3065087a844965706b986087b0c2d8633410ffd99eac3aa16fab8400859743ed21769149059eae3cba0beb0bf5825ac3ad60abb05dd8d7e4bb561f7505be8bc42bb571e5d0f7a87af43cda) (ReplayFast.packedGroup 6 0x284b1f2f99344ba6236f338fb9e7de14ba15510be491974119171f7bd94830d419aa167505c585e2c2ba60bd304e987fcc3aa24af70fd28295419ca4982a57bc54dc2aa2465d3c6382324160608650be487b0c97a2085caa7bdfddc43820a6b0f35859ac12d61d3b04fd85c1c2df640f7a00e89082feef368918609199adeef70310b0b53dde10020a890b2e82bc42b8a52d70ed09ad1cb2ee1f51046887b5c2aae08090f26826cc176615d30619828ac1096557d1d8e565de2cba1763355b87ff410060c030bf187f8c2a7e1e4d2b3b539de61827677b9e387b0aacef63b70517981dc13f60bfb1425859ac2ed60a250fe287fec190e166f067787b0c2d8658270b528aea414da0aaf0b5f8559410e208312725581de62be16bf066a99acc8f6e090d34ea858d4dd6e1674a3dbc252c2a9615d305e98274c2f6615b33ce358ede9e3a535736db5f6de186a6eb70aba5b6de186a6eb70b3a833542d7e0a6d052e8317417da091d0b4682d2c2aa215d306088252c1a196eb785c58212c2ba60c3304e985ecc17665ab7bb1a9bb1ad56f0a890bb19a35c3a4a17250f928762415c609e30bf7879349bae1639278e8cd3ce8ae5357211b93cdcaafa0a2b05368574c103e0b8b28cb53cde513a663105c585e2c10960c4b0ae982f4c186616330f9987dcc16960a2b0b5582aac176609f31c85830d4b26e0a6d040f564de10020c010b2e82ffc3ffe0cd533eb82fb410ba091d0aa882d04148215c10b80856443fa21d8d05048210c2e2a167d0b6c508de14ba0bed050e8207c19aa0c350b3a82e2c2f16084b06258574c17a60c330b198274c3ee60a2b055582ecc13e6557d061a99f5e2aa20c010b2e82ffc18220b41142882904190615c104ae822f49ff96dd7a233820029baf080104e79715415f2557d0b7e87bf41456152b0ae9858cc2fe60b0b0f55828cce43a17010b1a8b24c19aa081f0a919cb5c3b5e0a2514af5cb5e16d20904a96bc2fbc3cae09df05ef9065ab9af60fb04b08dee414d6156b34409d15cc0ad78d7b44088704ec2568d7854485d8c832e08ed067682bb42dda158905c48338c3dc647573818856da8eaf0af13eab87eb413be4c1d0bd6822faa6af0bfb0bb58321c59517d5785ff87ffca8ae163919a782284e8ae37b904ef9ad1c2c7e1e4d1d57955f43dfa0a2b0ae982ccc12960cab0641858341a1a16d504885e95e3c9a3aaf2abe828ac2c56152b0ae982f4c2c660b8b05e5828cc932d7457acf1829aaa8af1fcf057c93e5cc1f609611bdc829ac2ad66881302bc59ac3ad61e9b36139e49c11914f9784ef907143b42557d0515858ac3c56152b0ae982f4c3fa6163335a382e2c1796087305198c1043c9a4996b2cbc2fec2ed60c870f619609c2d854997840094c64a5a95197861a833542ce94197b73385c1c3e0e0887064382a1c2cd6096b0eb585dac11d60a6b054d87d6c3bb6168704f58286c2cb616db041d8311c170e1f3b05fd8206ca1ce0af13f8b8c304c26608a10ed69ad1afe2f6c17052e8317417da30c104508dee4a62e6b172a8156c5e10e648fab58bc30043dea0c492d5054c5e98ba6d17050e9f45e3f5a17ad0f6f5b45e10020c010b2e87d8c185247c70b4e85ca42aa238b3050e82a4c1682658b0f6f82904a78e15c10b8087f4413aa0a250fe28798c3f5e1d6f0631821c42f7a77ed0b6e8248c2c596c178ed687544114237b92cf39317418926816ac0bdaf9c1801681785369bf9c2b3a17290f418599414aa16630ec95bf9e18021f63042e8284c2b261e9305499cf9cd7cf0b410fa085ee2e7cf1e5d05588ecfc2d2a16e506728258c14720a050631876e458721edd068c5679e8e760a890b2e85b7c179e658b057c93b1c968e1f03044185b7414da1fbd043e87b7ccd6642e704248ec941762772d2b4650b9e2ec617b30fd9829cc2ba60bd30b19826cc18d60bab3fa38304c112a1fe512e35439e61820c010450887046f7216b72db39ed9c18924a8b1e3c9fdcaf6cf5d13046456d9e3d6e1e4d24b382974aa060c010614831242aa20a1d061a82d04136e0a4105d685704c0ce16fd2a335259e3b5a7e67262e830a418925066bf33c54dc15f267a6b733c7b0c2d860b030ac19c0c4f4cd46679c6888e42f4cf7e272ed383124b74e1eb73a338cd3cc1f61537057c9909c3b5a67a6ba33d219cc84d546784009819c88cf557d0f7e854accefa2c92a433c76b459524066a833dcc9cc0cf7ca132305019e2a6e0af933d38dee412c20a6b0b359b09acf4f16b70f269cc9cc6b15ba786009622cec2667bd1654859ac2aa20b41374d5769e994e588b34409d84ccf7a094316549109c6f72166b0e9b854dc3b5a16b7052d87f6c19f263592f88955f414566a130ae9823242fe61551060083044168209c905e48f014c8a65453059b5329e3d6e64270ed693c9c1142334f307d854dc2d6e0af90f2698d64814f16fd0f7e82ed410ea2c92a793c3004b64e43272eb5823243e02519aad93ccd3cc1f66d270b5b5cc9e2dfa1efd17499eca2864f79270b5b9260cda4f0c350f269d3c42dfa1efd10c99eca2f24f37b90fd0829ac3cd6166b04b5877ac2df663bcbf13dcd1c11424c271bdc825843f420a6b0f35855acd102166b04b5875ac3bd616fb0f4d8b2a4b84f53bd3613c3124dd354c27a7e3876b4884e6427ac139cf1a884f1f6312479792ab04f09fb0efd859ac3ad61ffb068382e1c57525f1114398798a9f8f7bc723e39ad1c9306473aa3e3dececf2057bc7bf639871ce78e55c714255cf1ebc961f62a9e3c2a2413a617d30ae987f4c136608731bf55d71e77d60848aae3dbfecbd8d65c78400832a4e38d79c7840082a24ec6a084938e3c282447726794b0e3c2be43d060bcebf63d3b1cbd8f2ca905e75bb1eeb160800a763c2a2415f26ffb25a3829b46de63e5f0f6f99accbe8e08490bd9821cc2ba61fd304d985fcc2fa67f470b0a85544f18f080106008304416820ab9052085da4818f15c10b805fd1ec21a0c08afa3c597417623b2533a69dcb412ba1f690e9e82cf4bed9))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x167505c585e2c109615d305e9830cc2f660b4b0aa582eccec6a75790f068282415920848beefc76b43f5a6ddf9c1c832da9bbf0801054487ffc88be09010af08778417c217e10ff085e243c8e154706538769c2f525cd70f139037cc5be1fad316f87684ac5e0a5d062e8247485bd62df9c1c8751a85bf68df049387934186a48df05a585d2c2ba60bd305c5858ac831d68dfa3f19c37a91bf1e4d1c605c37eb1166a133e099540a81bf1dad2a2f82db43a8e1da105368749c19aa4e5f2abe828ac2c5615d305e985fcc1716160b372f8249cb11647e335099f04c3d8e1d51046482be4a2be17070b359744aa2bf1ec30b6182c0c90721de5045c5b97e3c9a4d54a72fdd17ca6ae47e3049387934186a3b0905c585e2c2ba60bd305a58552c3d1a1e0d048e82fb410b9745fb48187b1aa8bf15c505b68751a88bf17630fff9c67c3bc60be30bd387f5c186e0c170bd49735c107e6d9f0ed69aa74f73e53f52dcf5ee7ed73e5b9f85b6831dad73f0af10ed09ad1c14da173f04df83354dd6e3b08b6cfd267c15e215c50ed087eb4d53a6b470b9f87934fb6d499f9c1c831dae33f1fff35a78219c18ce1f670af385f9c128e429f06628571414ce0ba905b6974c4509664d138b092dbc14b9429f8fff9dbbc2ace79e33a2b94d5cf13e1ea90ad482322f13f7b1f0ed6855b43ffe16e705368279c19aa6f1f2f8fc2db414cd6f1f857887684a8066eb72abe8ec2493c57b1f8fff8297418ba4eef05339d3bcb3de09953cf787ffc144a1fc5289982d9c2ece4d8b04f3820c4ffde0871270f955ec13a627cf0ae9832a413667d2ea70fc200415121e5d0fb19648c101209b30ae985ecc68820c2904249d9dc3d4a5f1d0b838221c1422166b0eb585c042d760bbb05c385704152608f50f3187df42d697fef84509648c10e2080904d98574c2f66344104008300415120c2904249d9dce78e1ea50f8397c7412d60a110b6d85c04b02e15c105205e7be3ffe49eeacf7c7ffca3de49ef8b738768483dd51efae98944ccc2dd41ef8fff85b9cd68e7d8f0f7353bbe124a6b6ebb77c58e415f2726f045485854e1de1dad3e7752bbe18021e5d0f7a87af4118217d4be77c7ffcac5e78ef05339d3be2f5a09e70fd69362c2dcd78ef8fff8c57c13ce406f34975c3be3ffe4a6f2b178297418ba736f2239878ac3fa608733b1a8299c124a64d135b7d74c496df7e3330b75cdbe3ffe6a6f05339d8d42f6608730ae987f4c13660cf3058585f4caaf66b4726c58279cfcde5d3130b7c7d8c7872538ebf37c7ffc144a1fc505b385d9c16d208310fac878143b0a0808b537c8c64bc5d4a6f8fff9b1bae4df1fff37178279c88de1dad38179b1be16da156d053385b9cca5e6472a237dc0bc6e7254af2fd79a4bc3ffe406f0bd68299a80df1fff118c944babf5f1fff20d78299c975e09252b178317411122071059495342975f23192239828ac3c5615d30fe9958bc124a167304398297418ba64d105f68d10418520b2928e78bd02a35f34a305a2833c2835f66b32957911cc3d6a562f052e96abcfe8e610d2af69e592b55f0a893fa3826cc2ba67caea957c78acc7da1fd32d8b5f2be2f6664d10f0e82124185208c8aa57c2284d25e652f326782974aa5e557b06508274c2fa615d30fe9826cc2ce608733e97993443c3a08c906149ac745e820bd10ad296272a65f16a5041892f54c5397d2f8fff828943f8a0b67292585d9aaa5f1fff3f17594be3ffe16e72239884844525692f8fff958bcc25e512f85d685b9ac25f1fff0bd69f8be14ce5e2f849297e2adc5f582f0ed69c0bca89d562f92479965acc5f0c870bb582fec9b155a2f8400828ac3c56152b0ae987f4c2c660cf30bf9877cc14661f590f8c82a641072721d0b80560be14da4ecf20179c0be172a502f8f54856a4a9a1402f8fff8dce4e79e44732a679af3c14ce6b4732cb9362af79f166b2de7c5c1ceced6bcf84928f97c60b173cf8544828ac3c5615d30fe9859cc10e65ecf04928a12c41ae7cf1052e830a416520bed04249473e3e1215a50f08827443d915ecf8fff9962c14cd4ecf8fff82284d59e40cf2a6785b9c18ea40a6b567c7ffc11425ccf0636859b42dce1da105335733e3ffe40cf2a679cae42dcd54cfa6c59933e13f61dfb05fd859ac3ad6176b0ffd82eec190e794aa067c7ffc17521ea90ad48299c11921da1054d87a6c9a9616e6ada7c309419116b4f8bd494a3c861e17510bcb8235c2bae0949394782bc42b8a7e8f26275953e3c22081d0f645e53e3aca0844aca7c56943d91694f867987bcc2ba60c3304e985ecc17665e4f850482f44f38d4e4f85f682972ec9f0cf30f6c5593e1002165d04e9828acbcc95a4f905a82da42d4a0cf31f1282bcac49f17630ef2826942a521f1d06095313e8f1e6f8f2a27d7e3ccb2e215ea227c597417fe541cac27c2004151209d30a9985ecc2e0208490b488a322bf1f248f10af5be3e2f5a1756a7c7dd8d4bc0e1ea52c4e59e3e11d21d40a3c7d2e3cb1166b4735c7c22843aa14b8fb2cb83174a71f1f633b3b8ee442e0d7d8f8f269c63abb1f0cd53cc785bf43dfa557d1649858d4f2f9798f944e8ed6c3aea2ed332e35c63ecb166eb7061a9063eaafa1574bf47c76b42ada0a6d04ab85d5c3b420cd532c59badcd68e557d1d848755ae51f70310f0b54a3e180208810f408552485161deb0bf587fac1036588b0b35875ac2ed608eb057d87fec1a0e16eb05c382fec150e1ec30b6197c445752287339e39ac3c16da0b46b587c2bc43cc6156d0b70885245cad430fae6b9b83c3b5a550f0ae287eb4a5ad550fa2878e0e42c2d450f9c1c9983c198a1ec5056282cdc2e6e284b3268974c46de679f6b707d3ddcdeee5a0f38189983e3e6e17b70adb9065ab41f0cc5048a830543d8a0ac529fb85adc166e64d11b799ffdce81f1d513df19f04c119208652e89859acc0720a5b0fed87b0cbe226c3abffbc7adc3c9a63f7045085d644526543504e9826dc2ba60cd5061a82e2c14e953f7bc6b953dac7ef54f70f5b85cdc166e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15b305d9909442ba60bd3061985abc13a617b30fb98782c11161dcb0ad585c2c16561ef30b7c85c048cca0c5d048ea38853f82b0210b6c879bc15de6565057c823959c4397410f17638862cbaf2210b6e82e6415d21ed9050aba8842fa21e050b8282e1412465dcaf510c2ffc3cde1ff90512a4883e443165d0f3e825f42b5992218544859742ec60bff0b4c85b742baa0ae921ff82124f29e09a305d18758c1826a6c10b8187afc14460abce210c2004181208091d9285c5415527635188085ecc128215d33b276c08613660bb30ae9830cc3c16088b0f7987fe42db217e50bc267f0610025e830b80823a42fa23bd7056c6df0610020bff050087ec4dfdafac10f5f82b354d827e9b0f3797a0d278216af0b7ca27054382a3c1057764f0684a25a513af668f062cbab5c10bd185b7419d20ad9067987bcc2ba60c330bd982ecc98e9b5c1ece0826cc176615d306198222c3de60a450bf285b63b3836203263a826b43f660bd305e5627063cba1fc50472b470616c61d630651a5b034383165d0f2e82ffc11320a990f4c85abc15de16dd0fe282394127a0b630eb1a5b0610c620ab0f1e69b06170e1d6b0efd9362bf5830bff37df8e4342d5e16f94e6083024101217153b1a820c42db279950f3782a643c5e0a250fd297fb415dd9cc185ff826cc2b6615d305e98782c11161dcb0b95856ac2e16a0c1054c9593c15de080513c987f1411ca1e2f73a082a943f4a1e6f0418833a43c09a0c185ff85b6415b20af90bf2828543c5ed3410577820143f8a08e543a0879bd2e831fa573a0c2954c43a40ed0e9d61d062cba17633e0e833a43c4616dd060987cd42b4615ad0b29855f3a683165d0bc2829143ff217a3180c60d0617fe1f7904fc85be43db216d90f1785abc19326faafaa0c2ffc3d6a1da150a0827e42df217f90aff82f5c191e1f1f05af829fc15fe1e2f0b5787eb4f67642511afb96944b56da14185ffb79043e1e0c8f0b4790efbbc83b08167208557c11be633ee720ed9051c8309c304ff90efb6c83e6410bfe87bfc877de641fd208275d8c83083721df619063c9a6138fd20fb104aafa0a2b0f15854ac2ba61fd30b19826cc10e60a330fd682a24764adc4104c48562415524002ee20cbf0448826b4ef620f51041a3e0a9f21df6310615f25128fa20c5f4411d21e04ea20c2a242ec68841067682bb42dda1fbf04bf82e243dc61fad3d2b9ad1c2c7d88418fb1a66043b5af381048982004a8066eb70536856fc19aa6fbf1a24b1c0412ea3b09041a87cfd970217011c8587f4415d209af21ff87b641286171517429fd1c18222c8ee5c0c274c9d0653c6f9c0c79743ec679037ac08580c1a063bc10b8387c1c2cd6096b054d85b6c11927a0346c0c299473a5f581840082a242cbaa88124f1828042daa1e4d1927875d4513a467cccc0f6a042c8289812ac890efb13030c010f2e87d8c3c0609031de085c1c190e0a870b3585dac11d60a6b054d829ec17f6081b052082974618209210aa8831342f921d3f0464830a4ced5da818f2e87d8c3f5af4810bee8580c1a063bc13c8185c1c3e0e0c870b35825ac2ed60a9b0b6d82fec11920a5d0fe48e74cf405f481aac8aa20369030a9d062e827ec17f639210b3585dac73fe1feb4c4076206fa860c00cc40c300478f23920d440d278c10021e4d303e8db8b61030bff0aff877fc17ae1f1f05af829fc15fe16ff4780b04033e031e4d144e7bc061536166b04fd8857b1e031dad3d9d9948df2029b010b6a82ba58e03165d2a019badc2dba1e3504ba66c07f20216d521ff82ffcdd6e3b091f54825d414da1e350f5f9befc3fa21ed90b8a833e41412610d04d9856ccc1fa77ed0ae982f4ccffe09330f9687504181a0c2cfc80c200417fe170104e985f4c2ba61fd304d9821ccec6a0c0905049cd2c14da1ebee080da3fc3f5a7b3b04009e40d48021d5924bf8574c13660b7305c58252dd80272490f26ae8041842720310586e80610020a890b2e85c042fa60a330fe9858cc10e6164b0a959d8d415ea0c09050482ec4869673c932bf8c403d80308010b2e85b5412820ae904ba8282412fa414b3b1a690061002165d05ff9f7fc140216d5375b8ec2412ea0b3f04be90ffd400260fd367e8c804b9f9a001843887c6490fe091d33ff8574c13660cf337fe83022cfff0a890fff87ccc2f66157305c89d8d410921d650a9450ffe14227e54beffc2004cbfe1fc1061098fb4dfda47fcb2ffc20042cba0bff0b808274c3ba617d304198574c17a61fd30619826cc19e608f305e5821cc2d961ed93b1a833e418120a091d92821c4e696676b05cc82b34167e1e7d04be82ab4123a487ebc7fc23a419d22a68b47fddefc3f5a497f0ae9826cc16e60cf304a59ecec10020a890b2e85b6415f21715050482504416217010be987f4c10e6164b1d9299dac1092434b057a995fe2d920ac905f482b54117a0b0ca4bfc274c2f660ccb0ee5828acec6a557d3c819f1fc159a165d05ff9badc75520b3f243f82474a63267191ddb82ba4d4b17c7f84008597419aa5e4f05d9830cc10960975049a878d45ee61700a43fc300418ba09fb1c90912c42cd61f011cff5befe19e6607534a75defe3f5a658b2abe82b6419e61ef30ae9830cc13a617b305d99800a877f1fff319f9377c2e8e08c7048b82c5c15ee160f0b3385ea4b9ae0bf73f5f9bafc3b5a1fad325f5fafe2b8a70310b1b5bafe151254bf05b6858dc3b426b470ffb829b4181e0cd5372f82e2c109615d3061985ecc176676351d929d71aa97f44bf325fce0e42c6d44bf857887684d68e1ff72b17829741512733f372f82e2c109615d3061985ecc176676351d928282410920bd110af8303ae67f0cd5050e8303ac67f08010b2e87ffc3caa09550aaa8209c144e0857052b87bbc3f3e0ce70bd49735c3d3e0a893eef990fce87e0b6d0536832dc173e1da135a38567c3c9a6e5f05c58212c2ba60c330bd982d2c176676353abc9d71ae87f562f2727960fac87f0cc50ae299fd4196d583f85449b77c15e21da135a38567c3c9a) (ReplayFast.packedGroup 6 0x80904d98574c2f6615733b1ab23441092c3e10abc82ddb91a366b339e39d9dc2aee659d0edc643463dea09fb0afd877ec17f6166b04b5875ac2ed616bb055d82eec190e1fd50f6185b0c16ea16b504a182ddc3d060cf91c85ba6442aed9b518fb1b7544aafa17f745a8d98bd4d821ec339e3b2c8413f61fc50b3585a1c14260c632db57754782a21f775ca8998bd4d821ec30581b2c843f8a5923067b821c5278231990f41855db72a317f743208203dd2a34d0b0b3582a6cc2661dfb05fd875ac2ed616eb0ff59302b82a3bd210b51828942fee86410407bd9442cd60a9b181f984cbeca31ef5057587bac3bd61fdb04fd85b8416a20c85052e85f243f4a0c90f528c2ffc3ffea2510eeb85f5c146e0c674928c7b4c199a8de0d128c2ffc3ffef71104338599c3ece0ce70af385f9c3fce0817060b8285c3da6ed910ed083284aaf616e704e98774c2fa6174d0ae982f4c3fa609b30b39875cc10e676350ab69377c3b2a1ef90afc8759c2acee4910fff85eb4a65e0b6755c88d28c3ad61e9b0efd984cc14ba0c5d0f7382fb4123ac3e171f08bd0357231f63045182d8c2b0e0b870b35875ac15360d070efd8221cc2660a5d0f498a1cc1185ed91e8c8aa6443ffeea9126ef87de43b2a1ef90afc8759c2aceb9917cc8c7eb4f675b9918fff85b9dc922e9918bd6bfb8353231fff0ed69962caafa156d0b73746463ffeb29160c882d9b43230a1d0ec970647d522d6910ab6b7a437d2308e516e377a463ffebd2126ef8279c3ef21ef90afc85eb57521d6918fff85b9c3f5af5810fbc87be42bf2ba918eb38559dc3427f6af548c7ffc2c9a174d170fbcc442dcdb2918fffae2442dce174d0ab69377c3b2a1ef90afc8759c2ace4251105a8d7dc15e65a5105e9879cd4922e491d5908279b492308312d279781c3c224f8edc48c7ad51122a8910f26bcc4351232e1f0fd6bd60311231fff0f7c857e43ace15672128882d46bee0cf32d288574cec6a8f112d2785f443f5a7034c788c7eb4672df71185ffb4c442c9a2b33140f8b87c199a1da10aff82f5c191e1f1f05af82bfde621cb118fe287d131623086d2ec77cc463f5a718ed988c25ac5265d3118b69879743ec60bff7aa0ac44542221dad7a8887f0c10461dff061f85fe5cd41f51185ffb378417fea5117af085bfb4a230bff7af085eb43d7ee9111bdca244414d5e911e4888765551c1c911f3709362b1223166b04fd9362b62230bff0f878323c2d1e8de0d088c79743ec60bff5af0822841942b6110fe18208c3bfe0c3f0bfcb5a836c230bff53088275d1bc20bd6d308c2ffddbc2cbe15ef082ffdebc20b5f053f87f7caaf609d30ee985f4c2ba60bd30fe9826cc2ce61d7304399d8d417fea011126088d042cd60afb6a08b1045d1c1d411f3708317414ba61334c087104617fe0a250fe2879bca4960aeecc08c7d8c14261f6304ce82a4c2b26172905b182954493a0b86d008c2a2417fe1d9504fc85be5cdc21e2f0b578317414ba091d05f6b6f850fc2166b054d9362cc266f3e0c3f0c79742b761587657076f863ec61ffb0b358561c5e95cbe185ff8347d3bc1f3e1859f87afd87c2084971f0dac7417a2594ee1f0c5d94176209910a946f7862dfe17f93855677871bc21f1ef6f0c2ffc2adacde1faf087f7b1bc317f921df7d7862ff2c5a0daf0c2ffd5342e2e10fbc8765413f216f90bfc878bc2d5e15ff0eff82f5c3e3e0b5f053f82bfc2dfe1fdf0ab682ffdcdc2d0617f70c2004df7e66b365c0adb842e021fd104ea85da4ad45b6e18b2e87ec411329a60f370c797413f61dfb0b35875ac14d61ffb05dd82e1c6f72cae1847a833d416c61d630ade87df43c79e2e185ffb6684d53af5a10eff87c7c16be0a7f057f85bfc3fbe156d653082ffccb16f9611bdc893044682166b0fad8276c2d76c8e17470c7afd51c3392126c57238610020c010f2e82ffcdf7ecb810b80857043f620a413bf6aad84c2669b610404b198410621719054c8226543821e6f057785abc9bd608e50b5a82df5f94226d2cdb0c26cc6622a360d5b0c30043bf60bfb0eb585dac17761feb2935833d346c3165d05ff8317414ba6133048e82fb4167e0b350ad685ab410fa444f0a9e85cf43a7a1ed52fb682f442c59f961840087d8c17fe0a6b0ab5859ac3ad609fb0ac387a6c18ba0a5d30999362c123a0b3f0f5f9befd970217010fd882cd54382c66104d98574c3b9615ad04d182a4c3cc5c6618b2e8202418120bd10b8aa6986ce9a1f590b9e9dcb394c3080105ff8280530c237b90535859ac13f61587062e829749b16091d05f687afc3fa209d565c0afe841412080932e38585410e240cb0577858b43f8a0c2305b16618617fe3921062e82974123a0bed4830b41869b161ebec830c7f4413aacb81323592475e742bfa18b2e85d8c136615b30ae982f4c2f661dcb04998272c135676350b16874f4889e0c7d043e856b4c21a0a112f8e99e3c3e261d22f9d0c5974141208092e7e9971c2c2a08710bd99032c100a15d30b16bd1043d561d3d06898748beb431e5d0fb1b16843f8608237350830fb8b4343bf0bef9c2adbd4237b8ecd0c2ffc13aec64105eb6a687954217f968d08557c11be43bee8d0e39058342eaa0f0d0d09448ca25cfce0d0f3a85bd4237b9385590efbbd430a6b0b3585c1c778243bee750c79743ec61fc30411b9a83ad43156d14488798bcd43156d0f318561c170e166b0eb5829ac2fd65264f550c30fc2fbe52d6e550c2ffc2bfe1dff05eb87c7c16be0a7f057f85bfdb9421fdefe50c7e943b8ae740ee50c55b410020bff32c5adf05ba420bb1043882bbc3f8aab210f5f9befd9702734b45908e42d068217010b578275411ca4665052e82fb536421e6f6f90828242c2a17152ed8b3883be43165d0bb1826cc2b6615d305e985ecc3ee609cb04d58f7041732162d0508825743a461f132f8e66c86664a08e9367e6ac874d82cb218f9182d8b1643080137dfb2e042db20ad90b8085c54142a1e412f8e984337a43a6c13f4d7748610020bff37f6b10841366))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2b0ad582acc3ce609cb0595827cc45263a930b02aca24eb62390b065785b957d1216090f94796262cba17ff0ef5874ec2ca20a5506088259411ca1d41047782ba42dba16990bd187e1323130a6b0ab5859ac3ad61d3b0f4d8a9f37d13c4895344829542dca08c9054d87a6c2cd61d6b0fed82f6c140a3432d344c74ec2e761f3b0b35875ac2ed60a6b054d87c6c3fd608c9141182c23651317ff068a83054158a08ef0632af22305137be1058ea382379130801060082a25fe1221c1584482125891209d10b989627414820a11206371227d112166b054d8232419ca1d711e4e7a22616361fdb0e9d82c25e1132c33052a6c2262ffe0c29058e8232542120a9b5f48832bbfe130a6b0ab5859ac3ad61d3b0f4d9267414a98f09840085ffc1992dc090662824541a2a0be5060a87b14158a0a6f047782195f4121dad04b6b9bc4157e0c351ff1833541716178b06258574c17a6163304e985ecc2ae615f3050582d2c145615ab055987fcc13960b2b04f988a4c78020b1d570485c053c120c2f5084832bc11ca0a550e9d8de656de1a1098bb1826447a661d8d164985e0d1de19e09c704820e4e439ae098b48829c42a518e098400826447a66328b16499beac2e021f030b0882ae3f413c209111982c6c3e360c9b0b35875ac11d60d070b9d8221c3f0e0a550472b7fc3841321c10535859ac2b0ec170ee04fafc4114221c10fc8829ac3cd60b6b0fb5859ac12d6176b04758566c3fb61d3b0b838561c160e17db0503bdfc59fe209255804c758da0130b630f2e87d8c192617230661878f42c862872eff8c758c16c628732f888330b9fe31dad737889f8befe30c250432874c414aa87f1041469fc63b5ae6f0e3f8c7914587187f18fb18b0e415260a0504a28258bd7e386f10ed6b9bc547e2229313f185814184a08657ef868fc613a615d305c58ff8bfbe317630bff9d3c46a3a9f01061aa19041716178b04b68574c17a60abf0bd98782c11161dcb0515856ac156609cb05958335478021ff91c8582c74195eb6f1052a8259411ca08ef0b3885e142b5af2215778c2e8c59268ef1860985fb45725b6f18f9d85dac3fd63dd2f378c5ffc3dfa16fd18c961bc62ffec9712abe828ac2c561e2b0495854ac124a15d305e987f4c18661633067982c2c17161d330eb9831ac10e61dab0685828cc780222934a78b45c414dd94f18bffb3dc4100af8f17878830bbf1e316a505b49cb5c3c0a0c2304e882d8c67860c88f878c20042ffe17116cb88274416620abf066ab4dc4160a08e90b80858d4175a1674e7b8c5ffc3acaab714bb8a9dc4185d9771857c85a94b45da7718bff85c45b2e209d1059882afc19aad37141b86adc6100208e93c7f85c042c6a3ee2e9b8c308c16c615870b358a10cdcbd83718bb185c14160a0a150b0a87854134a1f59060987614170a1f1d31278794c151a16510b3a877ac2cd62842ecb8c32243e361d6b0bf58f74b92e3092558b8625c6100231e30b806c5c702e2d1719119a45c6193608eb0fc3b05c611460b62c0b8c5ffc14de17ff7d3888a4c13a615d305c5b19c4157e0b310644a59c6193608eb0fc3b2c838ce30cd505d68ec23f4e308010bff89f8c46c60c2f46209bf44416a35f72328833cc15e63c010ae982f4c13220b4b0499ad1c4157e0cd50f3a858d42e02f4718b088892368e30b310644830d4163a374b0f3a87a342f7a09f50afa877d45931e87185ff85ffc3ffe0af10ae2a66c418aa0b950fcaa16c557620b7f0bbf87dfc11fe0cff0f9382b5c2dae0b0f0b878587c3c3e165f0f2f876fc177e0be70b54826a4119264d10bffb32c357630bff0fff85ea43d5215a904338319c2cce1e670fb38239c19ce0ae70af38779c2fce1fe7040b8305c142e1e470464993442e9a16e70ed0baa430b6317ff0fff8251c2f5208a6ccd8c300417fe17ff6f5882e042f0217490fa48229c3d4e15a70fd398354ec061ed321df77ac617fe17ff0fffb6ac43c8e1f470be38309c164e1f2705538269c174e9250c358c7b4c199a43bedd58c2a741099dab185ff85ffc3ffec8b105bf87dfc11fe0cff056b82c3c2e1e161f0f0f8597c3cbe1dbf05df82f9c9206a8b16658c5934119a0b4d0eef824fc3b42f310f258c5cec3ad60b873f4d612c61536f8b18b358561cfd35d8b1841d825ac3b0e7e9ad458c2b4cbef5c8b18fb182ffc3ffea6310fb687bb413da15ed0ef687d5c19ae1e0f06878307c10be0a5f043f831fc2cfe157f0ebf879243bce1ed3066685fe46e6609fb0afd877ec17f6166b04b5875ac2ed60a6b053d87fec14360abb0bbd82e1c3fd60c87769887684dcc9ed318f2ea78c5bc6215df0b6187b0de2620cbf0436b07443c7e22d70521822bc3c7a0cf90b41820bcc4ca52af2abe7c4c618027e9b6098832c41982174105a8704c61802152d132c92bbca4d5de319bdc9933b3c631dad0ab6829b42bbe0cbf60e89befc3c7e9831116b822bb4c630c010f2e82ffc3ffe8fd10b2a8755416aa1755062b8595c2bee09ef0ef78317c3abe175f066f85a043b020ae70f69833342ff29fd17218876b42ada0a6d04cfb10c42f3de431e018ac0c4133dc431e0e89befc3b3ec8310b97a60c7f322540365c08e42b9063094318999b42c14f5b0318fd6be644dd6e864174a88767b80630b7505dd875ac3bf608873b3b67f4611421da104cf855b44f218fd18fb18784c18021e5d05ff87ffdd4a21fa90b34879a412d21569068b85c5c3dee1df704878223c151e1e8f04c782a042b0215dd05ee8799cfc061ed30666b974411421da10bfb855b43ec68b511514939dbcba3fed10ed69962c2ada0a6d0bfb8283d83a2f99137dfb2e04101e390b05bb8250c2d860b791cfe85c1b83a31e4d4588607463d060ac2ff68c7d8d9da21fad0bd685fdd16a20a0ee768dbadccb169b5105079befd9702b2d105fd85dac190e16c3796885fddf322390b432082ddc1286080ef968c7ad521a1b2d1852e83174123a7bcf054482a6c13b60afb30998203d3022169504ca828943f8a1f77067b820c410e2) (ReplayFast.packedGroup 6 0xc4f0aa78793c7072cc192e6b820042c9e1e4d0fe2828942f1e0b8f061a87eb410e227cf11fc9aca4dd6e6fed0b3a85b55c4335b7d0b80688663ec61613460c60866159efc19f438a74a5f851dc198f5a9fcab38331fff04b3ba1c502d1cc19fe14824db18330c010f2e87ffdd4d2d9695774859543aaa0b550baa858f4184e0c570afb827bc18be1d5f066f85a0413ba1ddd057385e7d2bd21729054e8767d37d20a4f743882add64d21f6104cfa49a42bf60bfb0bfd825ac2ed608eb04f587fac1176a668cdf4c2a25e4d2c031108482adc133e7d17045083354dcbe0b8b0bc58212cdd6e15d305e9830cc1a2a0c1504e985ecc3ce60bb315cf821232bd30c5d04fd857ec17f617fb0b35825ac2ed608eb053d8341c13d61feb0643822ed756281e9052a87bd4e3021550c0f4c7bd465c616e50aa882d0d03a20c90d774c30043cba1fff0f7aa83a418ba09fb0afd877ec17f6284b0b35825ac3ad6176b0fd4859a43cd209690fa38345c3bee088f0f4782a0417ba1e67050785e6c13b616bb0fdd829ec13d616db05ad87fac2dea6f555c7482a542aa20c910f41876e371d31e777438878dd64d21f611854855e43ae20b77067b8dadd7ad2080ed074c7ffc2e520a9d0b4e82ca5ded21e677cb47bda618021e5d7cb487ea43cd209690ab487d1c1a2e1df7044787a3c15020bdd05078203c8b02166b04ed828ec1a0e15790ba282ddc16860cf75eb49bd545b9216c2deb4c79ddd0e20ac50f1bac9a43ec208a10bfb8793419aa0bad061a859d4d2428569a76982e2bf2d3284b2e98a19a3b2d30bff0fff82a3c2ebe08175f3485ca5c2d2ba690535bf9a3c2d30bff0467b99a502d3ad297e147f9a64b722a86df34c2ffc18ba09fb05fd8ce642cd6176b043b829ac3fd664d57334c2ffd8cd1a6699c599ac5b8cd3e8710467619a7a4d20a5cfd34ea9a418b9ba698b35877adb1024580f534c857d54d31dfb0eb582e1d9641f2698bb0ac9a67f522fb0e934cf0e43ec59269852e8317417da091d0492b61a4aafa0a2b0a958574c2c660b8b051988a4d88d21d9f054e82324f79e0a9ae234c28742f3ef869866a82eb4dcbdd869f0d48767c3c9a83a948d4830a42e52169d05948bec4186a08a1050e85e7ce78e0cd505d68ec24e9e20b8b0ae985acc16961dcb3d1a820043ec616871c5982a4c2e761f3b0eb585dac170e0c870ab182b0c13460c630ac1856b42b0a1d8d0ee0825c307531f63058a82f943d8a17af48d485ca46f620d130f4982a4c143a173b0f9d85e7c3ad6176b066a82eb4170e0c871d848558c15860b8b04d18560c2ba6bf28c8d4f18a41191e1a98400859743ec61f0d5f1482a74193a08c91b6082a6c1336ef010eb5859ac2ed6179f39e38796c170e1deb056d874ec2e0e0cdb066a82eb415860d1305498564c2b0609430ab1829543aa21551374d85cbc14726b8304d182594168a08a10608833e43b721f090eb48346413a216057794833643db20899058aafca42ba61e3304a587b2c3d561d410b1685c043a4617d30f9eaeca37e5317630ad5821ac94b1ef2985798bee44191cf298fb08de431e5315fb0efd85fec12d61d6b0475820ec3e3608bb7d94fc2243e11bb29858687f4c2c960af4f594c2a242f661573129962ca6124a1f631dcc877ec17f61d6b0bb582e1c190e3aa10f616f4a614ca0a54ee94c2cc42a599d298fb18584d5a530bff4294857842e921f4904638289c2b4e17a70f699c67b0a5338010fffa24a522521f970473824945cb222d8c494c7ffc19ae1de719cc8dccb22530bff0fffb98a4877e0816c094c7bd4d6466b94df14c2c6c3e369e298b35875ac15361dfb3099638a618020aeb058d82b842c421f08f314f08a5b452ba28e314c5a6c12d616fb10a46e8a616dad828ed14c870414d6156b0b35875ac13f61e9b05b68249414ba0c5d0f0ea7f2384530bff394785f5bf8530bff0fff821dc3b6e08b7055b829dd0d620a66fa14c81c46fd20888ea14c2ffc566688290eff87f7c3ec21d6d1c00b60a6124a339912608cd6446720a5cc414c7b4c16da092519cc829757f922fb112608fea4467208c8dfe4c7d84187e3838cfe4c23242e525c60d7e4c2ffc2ffe1fff05bf87dfc11fe0cff0f938229c15ae16d705878587c3c3e165f0f2f876fc177e0be705db876a415a617ff2fbd85934119a0b4d0eef824fd1e12aec92abe85bf41456152b04928574c2c660b8b051988a4d4fe2d9c9053787b159391d9c9fba48870450420c655ca4727279fe2f74910e0afb25cd9208c91989a87261636166b0ffd8341d7c91bec9f364823255e923d315fa46bb27949209256da482a951e92eac94b64c2325cd930a9b0b4d87a6c2cd6096b0eb585c1c2b0e9a48f564c30a45042b8c90b2e85ffc2cca0c650617829bc75260af90f6282da4452616a104e985f4cc2926b1d0ae987f4c19e617f30ef982364780a0b390f81951a41071b8c9860085ffc3dea0bad055fafd242cd61eeb0ef582c6c2ca20c890660822c419223a831ee16fd2614d61ffb0683af9255e930c010bff8ac8b1e9321c17ba4c29ac3cd61f6b0b35825ac11d617070ac382c1c140eb008eda4c79743ec6f5495ca4ab52414aa39e30e9d85cec3e7609530b35875ac2ed6321305c38321c684616bd05b16b5263ec609e50ea989b8bea9321c10535879ad2312166b04b585c1c2b0e0b076ff86e5271c92166b054d87fec1a0e16870464af92411121d290eb88295473c60c630b9d8c88c5135be498f8d8326c3ad608eb044387e1d60118e49858d874ec2e0e15870444829543a5208c90b4d87a6c12d61d6b4d24c2c1c180ed0091a517292610020c010bff876b4504209251ff1825b4186a0b8b0bc58312c157e15d305e9858cc19aa09d30bd98782c11160b4b0515856ac12660ab30f398272c165609f311498ea4c2c0ab2890ffc8e42ceb620caf0fd2a46244382be8904e885cc4148215c10b80b96242cd60a9b0bcd82bec119217ff1ff1825b41716178b062587a74157e0c350ae982f4c2c660cd504e985ecc1696)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d510ef582fac2fd61feb0b35825ac3ad6176b04ad820ec16b61f3b05ec82954192609590b2282a1371f31ef5046482a6c2cd61eeb0ef58556c16a217d904dc8324321f30cc90ff682324161a0a9b0608859ac3bd60b50cfbcc7d8d9702efb90b3582a6c3c760a7b0b43aeac4109a08c9048e8264c3d060c9306648773c8f6ea879563c82bd5daf215510bf587fac3ad6176b05ad82e1c3e760963052aa51e418c5ed7984008304413920b0d6e3c92474ad168979052a82595ccf2d2790ead85c0412d656a30b74820ec3ad2b278c4bcc20041676173b04b5875ac10760b8704b18268c18c690790ac2875a4100a54530bd785a942dd20d050b8082734a631e6798400825942bca947904b18761c12d6083b693c85c04ad461d690b74ac9e6a8a617aee93cc7ec4101209b30ae985eccec6a32c10548baca3b8f308010fe885734e631ac7985258792c2ba60c3304d9831ccf38d947984008268c3a8a15d90eb4a41e43fa2734b0b80824d42b59a8798ee582f2c2ba60bd304d987eccf38d9079840095a8c2e021fb1049ab74e3ff7308310b5292474ad163a24f7dcc77ac14b6155b0fed874ec2b0ee7b90f419b09bcf73c7b90f419ba6b8f736bd1165997c4414aa096335c187514128a15510aec82724150a0b18e9dcc29b554d2ef01052e831742c3a578afedcc30043ffeadb905c0b10e4128dadb9860085ffc3ffedab90fc082b442da216d706408260414920949063387894509636f32e98bc6e43f5acc38f8dcc7bd43e1a1fad2e4582284a9960b51571c85c1c3e0e08870b35825ac3ad609db051d878ec2d761fbb053d87fec13d60c4705ad85bd4c3e60c90ed5cc20041802165d0f2e87d8c2ffe1fff0f7aab4e42ad2170f0f478560417ba1e670f129bd542ab61d5b05ad85d6c2cd6096b0eb585dac15361e3b0b5d87eec14f6083b0bf585cec3bf608870bc385bd43d8616c33b3b876b414dacc39055a8283caf7a09430f21aeac51632091d0464875442aa209930f418324c114209c9052a855dc12c60a8565c08579413461f770ac2820c42d4a491d2b45820143c0a1ee90b7485b742e021e350fd8b74e62b5a080913498772b5a730a890fff87eb598721f0d124787894f06a62cb2e9897dec182e4fd92e458279c114223f92a658274c3ba617d304198574c17a61fd30619826cc1916087306859d8d583b2ae398fb199ef43d8616c30b358250c3c86155b102482f64be22080704c987a4c12c6096b052a82174127617290ea285793a47317ff0fff85c9c19ae0d0f052f82efc18fe1d7f0ef38dccc3c4a567ce61cc30043ffef83905c085e04128e1ea70fd3b10e685161e251b797e0e63ec693d90b09879743ffed0390fee820f5e0731dd757ac87f9ba0731e25701c640e6dfda5b7cf01cc5ffdffb21e5f59ec85e7bffb30c010bffb3f643f0216d714af85d5b9fb317ff0fffb9f6411fe170f32bd82f9bcfb3cbd937aa8283c2ab60a6d0b35be9a554d20afb448c8297397b31fff3c1abcf6613ceb3d98536ba9a3a7b31ffb184864f66151217ff0fff83355e5b20c670f3382b9c17ce1fe7060b8285c3dce62cb0f128a12cba6288d9045088fe4a99609d30ee985f4c106615d305e987f4c186609b30645821cc1a167635436cb07662e0e08870b35875ac3ff60b5b195882f642ece1719043887fc410620bd10ffc821243aca1784c36cc7b0d35b2166b0ffd8bfc335b3155b38258201c12d616fb3d657cb661802dcd90fc0821043bae0a370eab878946de6c8d90ea8773663ec61e250b0985ffd71b2170f37aa8556c16b6166b0eb582bec2e761dfb0443903db71b317ff57ac8797c3b3ef0d9646cc228511b36eb7372f7c3663aa21deb0ff58206c2cd6176b047582bec3e760bfb0543903db3eb3c3e10ecc85e135eb31e5d0fb19e0d42c0642d4dbacd622cd10264d4cbacc2ffc3ffe15ff04d38569c17ae17d7064782a3c3e3e089f05af829fc2cfe0aff040bb85a4afea08776e8c876b43c4a0801054482ffc3dea0a6d0ab687afc3fbe0cd55f4c822844b721e610bd0829ac3cd6156b05b587dac2cd6096b0eb585dac11d61eeb0ef58556c3a7609fb04838561c108e091b0aed858ec12761ebb0b3d87a1c3d3608db063d85f6c140e16f5662c82cfcdcbe0b8b0bc58212cdd6e15d305e9830cc1a2a0be5060aa496613a617b30ab9879cc17662b9f042482ec4163a17f1570499e5398b30bff482c827142d8a1e6f0577aa1642bb22c81052c82a8c156a09635d5887514cb29a8598f7a828642fd24b2904c18312448659059c58c879750732159d064e82a7411921f710f3282955573215d94bcc878f42e4609bd0ec965e67773215e50431b2c4412c61f0506026ee662a86155105bc85c441871ab998f2eb4e643c7a2c81042c85793a7331e5d0f6e85c8c12c61d45063160e663cba085d05f6ab6642bb262815acc6b6663cbad5990f6e82ad56b33bab11b60756662cba1e5d05ff878f42f7a16dd64cc82bbdd33279031b607a6662cba1d3d58cc726663ec6086305498258b63330bff04389dfb42c5a08310f3785fa460424b28df4cc30043cba0bff0f7a893043aa21deb0bf587fac4362166b0eb585dac15de0a6b0f1d87eec14f61ffb0b4382d6c170e1f3b0b62821c42dea17d905ecb6265e9320b3f664c829042c321e3d0bbe833f43f19cc99860085c841099f499860082ffd41322cd305208286410321f990f37b3c643c5dd8998f2e87d8c17fe9719059fa826459a61edd0ede8258c2aa60c62d04cc797417fe1fe90b0c830643c5e1e3d0f37821659e3308310b5285abcb93a1565272565c663cba0c9d054e823243cca0a550af2821645e0216190f1e6ac6614320c19166962c6614561e2b0a958574c3fa6163304d9821cc1466763511fc9793bba331e25428c896e414d6156b0b35875ac13f61e9b052e8787411920c29510c61466498223410b3582bec7242e919852e83174c26689198f12a6043e233e1190f3bba1c5223309250f1b784676902fc19056782b1c199e174f0f8b87e3c2cee) (ReplayFast.packedGroup 6 0xabf066a820c511b25c9d11fc82ec44f619065e94283154bef5a0658bffafe943cbe38017cd26fe962da60bff0fffb3e942ebee3a4e7d2c7ffdb74a97a5159985d342dcd97a58fffb70642feed5a50b7361e97150a1d5121aaaf693b74b0c010f2e87ffc3aaa0b5505738267c199a17a904709a8abc74b08170bd48accd2eb183a599a79d15c4b71bda592dc879842f420a6b0f359d15c2cd6096b0b7d9709bab4b17a915999e0d3cb4b0bff0bff82b4c2da61f7efcd2c2ffc2ffe1fff0fbf82f9c3bbe08cd37cd626961002165d061a821c51d4a88d92a019badd0c820ad50b6a83355cc4a16dd0b8085e8c4a958ea58544859742ec623f904d082a8413a61dd30be9820cc146615d305e987f4c186616330659826cc1716094b0eb9823cc19160bcb0439876ac1a1616cb0a959d8d5538a1ff112a582b342f460ba339ea85b7418260931056a820742e060ac90b86662961512165d0bff823bd4c4a1ecd061aa6494114223f904d089724436209d30ee985f4c106615d305e987f4c1866167305b982c2c17161eab05e5821cc1a1616cb3b1a82014159add25042483325da4a08c9056a833942d523b095c9285cf43a7a0a6f0ee882c13ba4b0b1d05d885ab3da4b17ff06648232419ca16a95c92829bc3ba21ea50f02834142bd2654f0a916e49641a63bc71bd8664961002165d0bb1a2364a8066eb7056a85b550c8216dd7312821f42e021dd30be9820cc17a61fd3061982f2c3b5616cb056682ab41a3a6e4af312c7ec52071a6258bff82afc19aa176d446c823ec19f608a119b96a8961512165d05ff87ffd398a1dff0beb82a3c113e175f0b3f82bfc102ee6690bd4877e42ab28e850b268b87c3c4a16d37f628228447f209a105508274c3ba617d304198574c17a61fd30619826cc2ce60b73058582e2c3d961eab0eb9823cc19160bcb04398342c2d96763552e2829b43d7e0c35066aaa71414ea0aef0402a4e143cde3fc70aad82d6c2cd61d6b054d85ced9b8a0849066482f443fda08c90b16833943a7a1d23106982e94ca9e1e2ee6e2c2ffc18520b1d0464b0f8410ca421d0b5769717938a0bff061aaa7143d7e0acd48c294f543cdda9c5866aa2113938b0bff057782015cd8a0b630451879bc3e461ebf066aa4e13fd8beec505ff829b5260a1ebef762c2ffdd58a0aef736282d8d11b20cd54b62c7c8c3d7de6c58ac385e1c2cd6176b053587fec2eb625b919587ab161002165d061a9badc10e288d943209bfb415aa16d5066a96df450a61701043e8952b398b1fff0f69a291418ce1e67047382b9c3bce17e7050ba1313498b1fff74388259b098bbe450b268b87c2a9afe450aac96b0417f2c9455062ac9143d5215a90bcea5b23418bef450f15854ac3fa616330439828ccb56def45d1a285f4c3fa608733b1a8282413a25afd0fffa2364764acb81046a90d2c13ce0b67053685a8cfd3615870ec3859ac12d6097b0bbd8fee3468bdd45145982e2c2ba617b32d5b775161002165d2d5b85ecc3f6608730ae982f4c3fa60b8b05e582b2d528a17010b1a859d415aa0cd5632285b73528b16d5446c7251613660bb30ae9830cc13a60ccb0ee5828ac109623f977227f917d0e22c1edf22e3a14172a1f9528177b9161002165d0f268a2cd11b20ad50b6a833542dba17016322c2b343f626becfd22c2ffc2ffe1fff0b7f85dfd148a1fe6e522c5ffd25098a458bd4833351d09b2458fff8228447f209a105508274c3ba617d304198574c17a61fd30619826cc2ce60b73058582e2c3ae608f3064582f2c10e60d0b0b659d8d55b0a0cd577c285d9d108b0a890b2e8ec2410e21ff1041882f443ff208493ca782c743aca087d4fac7be163ffe15850402a4e1416ce3fc70aad8756c16b6175b0b35825ac3ad6176b0ffd8311c2e7617870632a2e1614aa0ce51b608228cf6e59385854494cbc10621ff105d8821244f621ea50491857a43c09ad85854487ffc13ce0acd0536a461416ce3b6b58c289724731608c906648587410921f9d048e87994f462c3e10eb36c6163ffe73d50bb364616fd3615870bc3859ac2ed6175b0becaac6417b19e858bff87ffc16fe0ccd0bf363a1617fe17ff0fffb4a142ffa16a70aeb8223c3abe0aff0f7f82dfc2fce17f90f699e0d565098a858ef59680c79e1b285f43885d3ba50b3801714264a17d0e20b4ef142c2ffc2ffe1fff4642877fc2ebe16ff0fbf8205dccd21df94bac632162ffe1fff7182ba1c43a9e084f044b85b1c12ce1f4f05278d744169e0acf0f3b8333c3f5aab050fe2828942f1e0b8f5b828228447f208712e4e89f3c10620c2904a7829b4ac5e39c1297d6dc1610026b47129787934186a6eb7446c821c4b24615750b6a9bfb5c431ab059b799ae3cd68e1e4f59ec8253d260b0cd5446c78c1617f21e5d0fb187ffda472b905061e828f43f8608230fd3828dc142e1e2504b18561c170e166b0eb5829ac2fd664d4dc82c7ffd420a1fc70fcb827dc3bde171f04738789445b21d3b1be497ff3420b1e5d0fffa78143fba083d0f53bc0e33c0b0c010f2e87d8c2ffe1fff7edc82d542eaa163d0b138595c3cbe0cdf0b408760413ba1ddd0573878943f5acc390f86b4ee42f3e0cd557fc827ec2bf61dfb05fd85fec2cd6096b0eb585dac11d60a9b0fad878ec14f616db062382d6c170e1feb0643822ed75621ec30b618232412861e43066487a4c3cca0a550ea8825941142cb81543ca57e4123a084ccffcccb042e3a0c12d7fce07e42e0e1f0704438321c150e166b04b5875ac2ed608eb054d87d6c3c760a7b0b6d8311c16b60b870f9d8206d7562084d309982324123a159d064e833243cca0a5504b2875441142cb81543ca57e412863132cafcc20042e5e0a390af285615a3f21d9346c08228c3b9e17af0418bfee42dd2d2790b80747e63ec61e8306498773d28f20962c0fcc7d8c3d8616c305818250c3c86172f4fbc8228447f209d30be98574c3fa609b304a5821cc2c967635057aaabe4153a3520d57cc7d8d21f232c105d887fc413a208310bd7ae3e410ca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5358bb185ecc2b569ff95f94694d6136617f30bf882ae43f624ac2ec9ac33142c4afd65055b6a4d618020bff0bff87ffd3c6a0b810fa48251c114e15a70fd38552485161ed37332678d617fe1fff1c00abd55beaa086706338599c3cce1f6704738339c2bce1de70bf38205c182e0a170f23b70642dcec0d56deaadf54e1c20c012a65b60d5286a17070443859ac3ad61f1b05ad82f642fb22cd30f6082db4191194358f6185b0da7b2166b0ef5827ec70927676ec1afbf542cd61ffb17f883004110e0a870eb5823ac3e360b5b040d82f642fb2161905208348470920888f7eac79742ab617070bec826f43d85b7d58535879ac2cd6096b0e9d827ec2e0e16fb3440903dbb7ab1fff0533bc994122a0d15058a82f94182a09c50b629934450965d311f2f82d9c2ecec8d50450a37543dcea76579ec637561802bed505518286593aa166b33de87c1c110e096b0eb5820ec2dd60b5b05c3a475393ab0c0105758556c3fb6158748eac576412c61e210aa2833842e821684df6ac30043ffef4d50b358566c3fb617070ac387b0c2d862ca905818560d8a2a5f110ab38b2cc10ba0963068982954123a0a9d04d1825141192bf29064282a14d64615d30eb482744148209b30bf985fc42b824ac3055c7d3563cba1ffb0f0399ef43c7a0887052c8290c10c61d6b3bb185bac16b64795067072356a9963fc70aad82d6c2cd61d6b0ffd8221c5fe1c0d58fff833142c4a8c85053377d563ec61613672aa5d635eab17ff067f85c3c3c3eb75585df97debaeab0c0105ff87ffc3b5aaa55472aa2d5418820cc705478263c3cce1ed3672a62d5617fee3550eff85d7c2da69758f1aac30043cba1fff0f69b15543aaa0b550b138595c3bde0a5f0573b55558062099eeaaaf95543f5a0ab6f2aac58942ec28394e2aac7ffde2aa0947214587fac1036176b047582fec150e7676f8aac7ffddcaa0c6704738779c142edc190b7387eb414ce162514259e3bbdcab1f630b09b3957ab2a8d94c72ac5ffc3ffe0cff045385b5c2e1e1e1f0f2f82efc17ce57f505dbb96943f5af9a4d52ac5ffdaf2ad2556522ac9575f920b4ee92ac7ffd18aa1ed34e2a8589c2cae1def052fb515415cd9c558fffbf06412ce16c747ca6315617fe1dff0bafb85a3a8ab0c010f2ea3e542caa1d5505aa8309c18ae15f704f78317c3abe0cdf056f85a0413ba1ddd0527ba1c4156e8b2967948267d24d209fb0b3582a6c1192cf958492a14531f2bfc190567b5655bb29d795860082ffc2ffe1fff06208331c2e2e09f7068785c3c151e098f0f33879dc3da6d595743885fdc3c6e1f610492a0e570a2af114fecac30a41892f118eecaff0643a9e084f0b278225cb9ad8d95ee0c8255c2feed5a4eacac7ad5d32a15250bcb87bdc183ed9957e0c87e3bb32bb7590f12a1e93d32bb195052b877dcf06afc1906276c657832a1751068b9e0d5f8321f16e0cac30043cbadc150fd4859a43cd209690fa385c5c13ee090f06878223c150215810aee82f75e62a1dad784aa3255612a85154e8abca542cd6ab14f94ac2bedc52a0a5d0b0ebec53c52b1ef50afd825ac157617d5564a878dc10daaa6905076b256429237a17d8a63257612a8515624a823241536166b04fd96f3b892b17110532856e415b616db0b35825ac15f615fb10a483173e12bd095584ac7eb52231d095c28ab02541192ef017d8a702563deaab150b3582a6c12f661330afd877ec12d61d6b055d85dec16b617d537aa879ddd0e2bb150f1b7ec56175a0a0edd8ac5b34175a1e1d6e948283b562b1deb04fd8c08414b9f315d88a879ddd0e21e37049282db50a2acd15052eab4543c3a9d1584649066c1535ad15b9e3ae4539a2b1dfb05fd875ac2ed60b87064387b0cbe220b62e28ac7a4c3ec585158614831254431b9158f0e85994143aaee90edc8232463820adaf88adf0645841b115f08a858942ec22f32f08ac7bd43c6e8c8506628345417ca0c1504e287ddcdeaa155b0ead82d6c2cd6096b0eb582a6c2d761fbb053d820ec2fd61dfb044385bd4ecee0a6d050782ad5c42a080f35c7a9d93c42bbab104648228c18ca155104e49514bb82bcc150aa39e0d5f8320ac6e60af9f95f8320ccf0ba7859dc2a9e1d4f04278225d302a1dad1c1c87eb598319815f80a82bc4539e3e5f10e0ae8a3e02bcc194642833141a2a0be5060a82714c9a236f305c7acf64129e0cd53dde9d03c3c9ea7651d849801447f197e58450a9d93cfcb08010b2e85565bdca08690634829a4162e1e0f5baca0e9412eee5e551f291354acfad6e5216a68f96104a0bc50bbb823dc2d4a1d5112dc829ac3ed6166b047585c1c140e1ec368f285b0bcbcb1deb040da2a142cd608eb041282f143ff60a870bbb823dc3d8616c30b52b47961606158315d4875dc11f215650b9c8884418f1dee5c772876b4f06a23590fd68785b1dcbb6e5046b9e0d36dcb8ae53c1a75b97f5ca297112dc829ac2cd61d3b3d657eb9615f616fb0b35825ac3a769ad90f35896e315cb0c01066882b442da21ed10aeb832041492d4e50f0b858942ec230c1058482c6c1136166b0bb587feca195d4e58578b4a14198a0d1505f283054138a16c504cb8765c6de6af6578728b2a4ed15f0e58b8387c1c110e166b04b5875ac3ff6083b062382e1c11462c3906329edcb5ecb1d570ea8822854eca17570536b62c458722658d3b2c200415120cd5372f82e2c2f16084b0ae982f4c18669258c5b2c300417fe1fff05c08251c3d4e15a742d88dbcc8515fd658f2e82ffc2ffe1fff62b287f743d4e16ff0bbf87f9c3da60ccd6e0cbe9142fbdc565860082ffc2ffe1fff70b2bc994108216d70beb8319c3da60ccd6e0caa89412ade165860082ffc2ffe1fff05c085e0410221f4904a38229c2b4e154942d8983543da615517332c77ac3fd6081b0b3585dac11d60afb0ffd82fec150e1ec310249a2abe4cb0bff0bff87ffd40ca1eb5551282dfc3efe170f0f0f8797c177e0be7483285934169a093f44d287895cb4a98a50477b9b1416c60c230451829bc3e46) (ReplayFast.packedGroup 6 0x1f09064482ca51c5208c9046087a6c2a5a1d6b0abd85b33659b1fff04e887cc411620b674066b73342cd6158765907733618021fff053582a6c3eb609db0eed828ec148208c9060285704185215711725af13411421e210b3285d14b3620c390bb382da52ee26b1d0abc955f449c61d66c066c28743f3a1dfb0eb582e1c4d0def4d85b682495ae99cf4d8fb1832243b922bd10fce75d37ee9228217364a87256a9a0c490664ab535789aab4d7ec6afe33569b0c010fff82b143d8a176705b3888cc3a621f090b1087914168a0a410eb187d0494061d86d6a6c7ffc10cac84d0f6282d9b6a9b0c010f2e87ffc1192944d7d2682a55fc9a17670eb8822243e120c650ba0829043c42c14d0b358306c2b0ed1c10f58705363bb60a3b21407f9363ffe864d05c3875ac18ca37470b3282d9c5c9659b1045082be416d265314bb8955f30c9b384b0fb17e93618021fff5ca482285789a0ce50b72874a42ece1d670f849a4842e8216fd052085704186a6dd6de26c295473c61d3b0b9d87cec2cd61d6b0bb587fec1a0ef70cca26c7ffc158a1ec50bb382d9c19ca0c65052a85cec3ad608a31fef72136189215c97ec683223609b17b304398574c3fa60b8b0be9878acaafa6630dfc6c30043ffe938d04d1a8724191208890598854c4136209e705208335416e21767061ab4e345e8217b304398574c3fa60b8b0be988a4cdcbdd38d858e8bd43271b34a30eb587bec3bf636c11c997f63615121fff0450acc34aafa16fd0515858ac3c56092b0ae982f4c3fa60c330585874cc179608730ed58342dd51a0b674d46a5b2419921d310424a92342b0ac68d6d46bfa33031b08eb15897fa36694639e30eb1875ac2b0e15eb05cd854ec6d82166b0af2a04a43ff61e83504671a363ffeda8d1cf187b954e19da8d84d1b1233351b08654b647aa37711a166b0ac38758c16c609a30611b3234154abc8d62468bd04199296c8de46c2014e5aee6c92cd8829941191cc8d854487ffdcd9208c9066482125891aa48df38685d9b891b0c35058e859c42b59b88d854485d8c3ffe0a9b0464833241092d70d0bb38344c18261f1d4f86682363cba088705238330c3b261643115d67c36186a167105d1856b39e1b0cf90f8c87d63ee1b0b875b86c321da011d70d8f3287ffdce1bdb0d5386c759c13220c3536eb822644c59db0d84728e78c186a0b1d04d19b75c14e215acd986c2a243cba1fff3ad88a274cc620b8b0bc58312c2ba60bd30b19854cc2f661e0b04458332c3b960a2b0ad582acc2e1609cb0595827cc72161d67780682d9dcd9208c90664829941092ac0d0b35829ac3ff61e07430685d9c11ca0a551cf182cec2e76086304b5875ac3c7a0c4705c385c8c3c3a7b72c306c30042cba1e5d44b88759556e216410b6a82b64148217190b4c824842dba093d0f1e8590c15fa09a3061a82c742ce22d50d606c59743ffe1d3b052a823942ece897155b8859043db20ad94714828542d3209d1059885b742e0a092304f37c0362c0a1fa50ffca5b2415121fff0664874c410920c35058ebdfd42ece7a314794878743f39f7f58bb1a25c43aca16710b6a85ab4108a0acd0bd1abbc377eb0bff0bff87ffc2dfe177f066687f9b17eb1e5d05ff85ffc3ffe85f50bee87f74107a1ea70eeb85bfc2efe1fe70f6985ea4778217070b35829ad5eb21f4f743887edc438230c0c2fac5ffd5dea0c5505caa16c563ea0cff0b878787c3cbeb754d8fac2ffc3ffe17a90f54856a418ce1e67047382b9c3bce0817050b953435debd75574bab8dd572eab57541ba87b4dc5eabaf504fb877bdf832084edd7ac7ffd95eab2f50b2ba0bd415cdcaf58fff85c5d05ea1e66d97aff06538320897417a78bd61a1e0a5f7e0c8753b05eb0c0165ba82bc521ea0c410ac0b56550aea1d6d0fb0b93d50a2a0cc57eca793d7faea17c516108ee6413f61dfb05fd859ac3ad6176b0f0d87c6c3fd60b5104e48be4321eb0c010f2ea6dd42caa1d5505aa8309c18ae15f704f78317c3abe0cdf0b40827743bba0a4f67948267db6ea0b6d45948d64524d1db7585b6b3e5336ebd5951c1c875b50ae9cb75d1bab3065d0e20a4f6aca9735d0ae9e375e522b55d346eb1e777438878db06ebcd7506007f5d618020af16abaad5d43da6a57566bac2e042f02fc190b636d5d617fee574eabac5ffc2e1eb254f2bac2a3d18a9a575961082db4f83185758bfbbf0642c9db9758f2e830f4147a8218f4bac30043cba0bff0bff87ffc2ab2a9350b2a82d542eaa163d06138589c18ae16570afb827bc3bde0c5f052f8797c3abe175f066f82b7c2d020ae70f69b64d564ea176105b6a1454f832b8f904648a7043d85b275855bbc994122a0d15058a82f94182a09c50b6285ebc2adef8751a8082f645a02176b0f9d85e1c65662cb32f88829543a8a0962fc3ac228411c2099f75da85c1c3e0e08870643859ac12d61d6b0bb582a6c14f60afb041d8311c16b60b870f9d82fedd2320a6d0bcfa9d943b3ebab10426823242b3a086504518764c1606f2b50ac18c4cbd76b1ec30b6182c0c2b06c9b50aad8756c16b6166b04b5875ac15360a7b041d85fac3bf67677053685e7d4eca0cd50ecfaeac5c42a084d0464875a42fd2091d06648773c2aa20c114f9a82ae3936baeb5428ab7ad41192beb50bcf833554eca1d9f39e38eca5d969beb5d5348e703bd6b0a9b0b35827ececedaeb5853685e7c19aaa7650ecfbb2d42cd60c1b0fed874ec2b0ef2b505588b2cc3ec60a5506498258c128a0a84f95ac332410ca0a550fb18344c19261e8304b18773c13469d350ae9ad4d3d96b1f63054d8776c14f6bab104648344c19261e650f41833243b9eeb350eb585fac2e760a550426824742aa20c1104e4a7cd415721d690aec90dac3a8a083b04b1825ac3b0d9f358bf987fcc181615d305e9858cc13a617b305258772c2b661d4b196082bd4161a0bb16e3c85fc3d66b0c3b05c38258c1346b5350ae985fcd3a6a0a550f9d85dac3fd6e2150eb49b15415719d358ea2825142bb20a850eb4827454a69)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c410ae9858ccb36209d30515827cc4526390b0b578239520ba21c10535859ac9541905d86009df45f93a8f9d04448322416e20a410588854c411923d1d054d63e7616361f1b0b35875ac1536173b5e94823238f3b1585794e966c50b3a08a105d08870414d61e6b0ab5859ac12d61d6b058d874ec13f6091b0b7d87a6c17fe0bad349085abdeb3a08c90b728e2cbeb3b0c490532833c414aa1f090f72877247265859d854482eb4186a77d11d84ac1341716178b06258574c17a6163304e98772c2e1609f31149a5a741992584f0424823a41462c48d0f6c82b64142a0b850f0265a76180208c9054d85a6c2cd6096b060d82c6c12360c89044487ac43e020cf0f94ec2be416d2ec9d11498568413a615d30679991a3f93b0a6b4d0e859ac14ca47d0f64ec200518826fd11afbb2c743e3217010b08828c45b51a49d85ff87de413f216f90f1785abc16d216a54620acc741002831d6b8e82eb5563a3b0930a496d24ee52170104508274c10660c890ae9830cc13a20b0b06858e893ae3b08010f8c8236419e60af30ae982f4c13a609337a3885c05563b0bad1a2472c762c9a2e1f0b1a879d3663b164d58b68b87b263b08890f848228413a25a4ec18ec2ffd7c520b3f0f26ac5b33a3b0bff0fff8799c11ce0ae70ef387f9c102e0a170f6982495d039c51d8ae4b187416b6175b0eb585dac2e761dfb044db3d3414a9f11dc08e87c6c3ad617eb0efd829742f921e50c08ec322440e209c905fd85dac3fd61e50d70ec7d8c18b21f990b2882f242f920a550fce85d4c2bc9c61d860082f642fb20d210f6082903343b0c010535855ac2cd61d6b0ef582c6c3d360c890444823243a5216510660888fb783b0bff0fff85f5df03a0c66d60ec7d8c3dea1d9d0b9485b3414aa38b30b2885a4c19221f310e967e0762ff20ccd45fa76076ec0660d545fa7a077b5daa9ed580e9d80cc1aa8b64d80ef3fb42b2a1f23050e82d8c3b0e0b8704b5875ac188e1dfb50c887d0c14b9cfed8fffa2fd53d0a0ccd140f855342e9a08670b3387d9c19ce0c170f2385b9dee921f63050987c8c143ae6c905b18561c3b0e0b870b35825ac3ad6097b057da40b41436177b0b9dad7b41892099cdaf6c3004119217290b668dec43a5a092d04e0832c45c9670e176168b07b53db17ff0fff823fc3e4e08a7056b82c3c2c3e165f0edf82f9c92065f7b05a682335c6eaf7490eef855644b7291851b15829bdcd92baed05dba1bb6138afaed8fd6bf59375db3e13060076bb7ab5ac86d0578a5db517ea164d4f42a81b42ffe1fff5c7682f9dc6ea0b4d0bb0af135ee92362b0444832242b920c01736488c1c11920b870ab8875ac148217eb7c76c33042ca1b8ed8fff833345c3e174d0aa68219c2cce1f6706738305c3c8e09e70b73af135ee920bad0fb187ffc14261e657364a87256a9a08c904b39c38476d5976d8fff87de46ba27603248185fe43df215f904338599c3ece0ce70af385f9c182e1e4704f38759c2aced96d0aa6bb5b416c615874f1482e1bdadb1e5d0fb18324c2e460a93052e827ec17f6166b0bb587fec190e1e3d05218230bb2db1fff0f73a99b42c9a174d0b738335562db0c3505d6939f476120b8b0bc58312d188215d305e9858cc17ca0c1504e9857cc14160a2b0ff9827cc45268288d336c7d8cf92228217c36a91b42cd60a9b046482ca584da08890f8d8326c3ad608eb0efd87e1c8795c26d845087ffdf0daa46d0b35829ac15363059046485b9c18520cd505d69b97d0ad24590d236c7d8c13f6158721e57e1b61892099d057d878742cd609fb052e721b63ffe906d0bfc82fe5498a0a66c836e2fd500daa06d8bff98354114d806d8fffa4eb4503e2e1f066685d342a9a08670b3387d9c19ce0c170f2385b9c13ce0a675262821b42ab2f265068a82f94182a09c505b3af135351a97e51db564eb62ffe1fff047f87c9c15ae0b0f0b0f8597c3b7e0be771babe694157e0bb70aacabab3ab5b17ff0fff82a543d2a8bf50b26a7a15155a08ff0f938229c15ae0b0f0b0f8597c3b7e0be771babe694157e0b4d0aacbdd244b72362b735682edd5d5b086d7932827142d8a0a6f0477b9b1582e1e6ad86008322411121d294b64827242a620a4106908594441660bd8c556c7ffc503e60d5170f833342e9a154d04338599c3ece0ce7060b8791c2dce09e77e96a1cb415e2c4ad56a4ae525ee9270e17c56712b618921dc96c567e2b6583e0bad77a6762b63cba1f634f96859ac13f617070ac387e743ac60b630ba985c8c19260cc30ebe878f474320806cf96c2bec3ff60d07639687e743bf60bfb0eb585dac170eb70d1a5171cb657a21f62c396c7ffc14cea4c5043685565e4ca09c50b6282d9c2ece0ce50572a5b241146a12d05b18a1242b0dfd2d8fff87bd5025a0a675262821b42ab2f26504e285b1416ce17670672a5b243c3a08a305b18561c3b0e166b04b58776c13d61d9b041d90dac10520c190bf482243425b1e1d0451a80b3025baa2d7516831241802a1c9064487c242c42962d1b60875ac1a3651aecb16c30043f3afc2d0afd859ac12d60a6b0ecd9ac8c1481ea2df364b00b3545b0c010fb1876742e52175350e4832243e1216214b648a125f85b0c010acd9ac8dee920a40f616c7ffd605a0ac50f6285d9c16ce08b1425885a8dc962d8b1741682a54150aa1c90f2287c23d05b0a5504328232543921d710f846c0b76f9abfcd4816c28743e46a02d981f87e73805b08c90e94a87243e11bfcd8fb185ca42ea6099d0f9182bec2cd6158705b16df37939a0c490b0e82cc5db9a1f9d4de6826743cca2dc7057d66f363ec6155305a98d28c3ad6088771e6859ac2b0e1d62f1e6c25ec2d9a1d6306618761cbe22096b0bbd874b3db9b0c010f2e87bd413f615fb0efd859ac12d61d6b04bd82aec2ef61f1b0b66854b43a5a0c8904608e163939bb2cd4f66b87342cd609fb48e6c28743f39e1cd84bd85b34143a1f231ba3874b43ad61f7acf66c7675cd9a166b054d87fec1a0e08c90594af9243e11e6cd860082c6c16f6) (ReplayFast.packedGroup 6 0x1d6b04f58766c1076173b6b81821947c3a1d31052a820a58fe20b08eb81e0c0c11920ce51f698834c6ea58703f334bec0e16dacc18dd81c2ffc3ffe0a8f7c0e8799b560716d3688172c0e3ffe8303062a82e543f2a17a945fa87f9c2f3abd02c181c5ffd28061e5ede81c2ffc3ffec50364fe8b87c2f521ea90ad487c343cce08e70ef3a5b24102dc50385ff85ffc3ffe1f7f067f85c3c3c3e0bbf05f382d342d5209a94b647440e17fe17ff7b0185dfc3efe0cff0b6b85c3c3c3e1e5f05df9240dc6ea1e25740e7d80e17fed81d5e0eb27f52806840306628765517eabbf5140fb280df03a167f69017280e3ffe9d1d053396b05fc89d20385ffbe074566615ff04d382f5c191e0a8f0f8f8227c16be0aff6a01821dc2c4a9dbd04677500e3c4ae668ca01c2ffc3ffe175f7c0e82b9b08070bff0fffb200c3cce08e70ef387f9d43f9c80385ffbe0742bfe09a705eb8323c151e1f1f044f82d7c14fe167f057f85bfd53fafbfd043bb99a42ab21df912dc823843ed61fdf04758281d61f9fbfd85ff82bc42ec21f6110e08233c3fbe0a6b0ab5b1ef4158a1ec50b35875ac122a0aef0f3782c6c3fb61d3b04fd87a6d27badb3d0f5f8793419aaf9fd42fe874c410cafb28c2fec3195fe11f9fd85ff827e42df21e2f58b685abb53fbef7d68fe727f617fe1fff0effbe074142dd1fd85ff87ffd83faa1fdf40e8205b83fb0bff7c0e857fc134e0bd7064787c7c16be0a7f043bb99a42ab21df945fa8accd05fadafd046482a6c5f0e1e9aed7ec2ffc550e3d87067282bbc2d8a30477eb282e1c10da1d6b0f5f877ed239982fd86248300417fef0fd0b35877ac2ab61d3b04fd8561c17b217d905b18758c425608070503825ac11d6093b0fb5ab87414820c194376879bbe1fb1ffb587efebb43cba0bff04e285b143cde0aef736282d8c3ac60aa339b97bdf617fe0af14e8ebe0742bfe1dff04d382f5c191e0a8f0f8f82d7c2ebe0a7f057fa69f418920cc9788e859345c3e1d4d1599bd5f4583eb97d63de955f42eb21ec50515879bc2ba693dd05c5be1a43d7df57d8efc8d8ac1912088904e48b4742cd60a6b057db147372fb0a8905ff8b07d8f7a0ac50f6282bbc3cde22330432a4f743e361ebf0eb5833542e760c3505d6829d5609a0b8b0bc5821242ba60bd3058e82d2c2b560ab304e582cad421216af0b7c9087334fb0bff6e3ea17d46ba2c7bd056287b1415de1e6f7e3e823243ae2917104447f1f61536166b5236771f617fe164d170f87d345666c07d0b3582c6c2ab60c890444bfef411921e9b0eb5855ad50fa35d1630e8233b50fb0c0105ffa76f4158a1ec50577879bc16e217310520701f6153608c97fdec2ffc186a97bd4ede87b143cde93dd0f5f83354175a4e7d3be865ef617fe35d11a158233b8f7b1f6305ffa76f43fbed429159987d8410aa1d9561deb9b8414ba0c5d7a148326c1526818ce1dec2a6c3d36166b0eb58301d0fc19dbd85ff87ad5567a557d0b69828ac2a5609250ae9858cc19e60b0b05c5828cc45268f3d10e0adaf41892e1bd0f5fbe1a45c3e0b3f5f14a0473c37b1e5d0b0e82cc5db9a0c89052e82c6c6e961d4d0b3587b7415f621a3456e6daf63ec60bff4e5ea2fd45c3e1d4d7c3487afd797a08c9054d85a6c2cd6096b058d827ec2b0e16fb06448758c16c68add0f168554c3f39bcbd97258bbed96419cbd85ff87a5413f216f90f1785abda17a166b054d82325917af8690f5fa4f7586ba1e6f0eb882da59e1a0aeee45ec2ffc5c3e0b3f054e8839ba17b0bff058d8561c19120b6304e88308ce8d61e6f3f4d87afd48daf869170f63cf617fe0a6b0ab5859ac3ad609fb0ac387a6c16c6db3d7c34a5b13b67b0bff170f984cc167dab3d85ffa77743cde0c250b6982ffd27ba1ebf066aa78f411420ba110e0829ac3cd6156b0b35825ac3ad60b1b056d87f6c3a7609fb048d87a6c11b60bad709e831243a6208650f84833c458660a5504fc82944c26674f0f09ec2324185245910ea6829443f22ca5d3ad8678f610020c0105ffa80f4b69e08891119827442e6209b105d69df4411920a9b0f4d859ac3ad61eeb0ef5874ec2ad60a410ae082dc415de883d04fc87e9517ea0a550b28859345c3e09650608830d476120b8b0bc58574c17a609d30f058222c126622930b8087fe43a820845057485e8c5925883d85ff87bd43c5e0c914620b4f743ca1a03d858d85c6c3e36166b04b5875ac15361d9b05d69df4411921d310432b6f7517ea2e1f1d84a3104b36217111b60820a3b7bb0bff0fbc827e42df21e2f0b57a3105063ad3dd9d848b87b27bb08b16eee8870419120c9b047587e1cfd35ddddfc58829ab3bbb16050b698249584ba835d796ea2fd43a9ad1dd0598832241636171b0f8d859ac12d61d6b04bd82aec2ef617eb0b668874d22b9d1dde36eb5b7411120b1b0b8d87c6c2cd6096b0eb5825ec13d6177b0bf585cec3bf6ac1d48e675b763ec60b290ab8874a47d8dc6dd8fb1823241536169b0b35825ac13f616fb0509a2b76133a91ccf96ec2ffc3ef2159504fc85be43c5e16af05b4a31050ebab4dd046482a6c2cd60b1b0444826c5f1b9b4dd8598858741912edcd052e85c6c10a2b310fc6ec300417fe1ef5046482a6c3d36166b0eb587bac3bd60b1b0ab5832243e620a41064882dc43ca20aef0b268b87c3e321565061a8236419e615d304e99a52c45260ad50f3a61d7617fe0c2961ae826c43ae20aef0f8c8559411b20cf30ae98274cd29622930f819081b86bb9671044460d761142166110e0829ac2ad60b6b0b35875ac2ed60b1b056d874ec19760b7b04fd87a6c11b61d7b0b66a45741192c95d05288857b92bb8bf50b268b87c3f220c355f2e645763dea0b310b0e874b42a5a0ca30bea6f9761852ae5d0e9482ca46e8dae5d840082ffd94ba1e2f4620a4c74416a6fd11afb9081c3cea0cf30ab287c0c2daa15d314549a52b94bb1f631c5982a542dca1729051c87e743d260bb8e12ec2ffc3d7e0cd5524ea2fd42c9a2e1f0ea6b1e7415de0bad1d8482e2c1896))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xf6238bffa0c0df03a08ff0f9382b5c161e161f0f0f8597c3b7e0bbf05dbbf594119216c512e4823bb644717ff4181859243c920cc97fe1be07411fe1f27056b82c3c2c3e165f0edf82eddfaca09c50b62829bc11de086573628ff1c2ab61d5b05ad859ac12d61d6b0ffd820ec188e173b6811c2954114609633db9825143b922c38ffe1c2ffc2ffe83030aff8269c17ae0c8f0f8f82d7c14fe1f7f043bbf5945c3e2b3305368345417ca0c1504e285b143d7e1e6f0577a9d947f8e23f90550826842ab60b5b0ee98c4042cd61d6b05e982a6c2e761d7366e26370e17fe17ff72e187dfc16daab02f2e1c5ffd0606f81d05a68787c177ee5a5740e825b5e5860a6b0f35855ac3ed6166b04b5875ac11d61eeb0ef58306c1636155b0e9d85c1c1236093b058387a6c140e17d905ecb120d0d86db83046461b0e3dea0c494561b2b0c16121eb10bf48a84b95871d29109962b0e79a60c00f961c3005060694430624a8d0c1482d8c30ef585fac3fd6081b0b35875ac2ed608eb0ffd87c6c16b60b870f9d82a1c2fb21ec10b0c82c243a52d0c2ec61fad0c180290c305848226c2ed6175b1e6985f63a187ab43052a6430e18021f634181874a42ca20ac10b6085f644ea6155b0ead82d6c2eb60a550b35825ac3ad6176b0ffd8581c110e178755a182a0c2d260bbcf5a1fe3b41801ab438f2e87d8d06061e3d165985a4c19861d7d04b168d0e180283030f80855c52a860b094ca18972511060ce5062c87ac5829a166b060d6550f0606171b0f8d8e9cc12d61d6b04f585fac6ea59943c8a182fac2fd6096b0eb58286c16b69c830f586450e2ca2e64305ec8556c3ab6166b04b58776c13d60a1b041d828146ea61eb11f1987e9411460c84f321e0c0d448617d90aad8756c2cd6096b0eed8b34c13d60a1b041d828146ea61eb10fd282a8c1909a2438f7aa0c0de886166b16698286410321eb106488586c3ad615eafa21c7bac18363e330f586510e180283036fc1823241536169b12e4859ac12d60c1b058d8556c123617d905eca720d80861f0106908f52380870c0141818290419e2dc82efc1e0c0d0306b383058d87c6c11363b730b35875ac2ed61e1b0f1d85fac2e76175b05ecb6e0f57060cf11b988594357071f990b2882f2545060a54d9c1c30050606b9830ef585fac3fd621b10b35875ac2ed61e1b0f1d82d6c3e760bd952c1834843f320b0951418a8434b070c0141818290419e23f88dcc1e860d05060bd90aad82d6c2cd61d6b0fad8276c3c761ffb0b9dbea0b43070c01418188f4b03070c01418185f644ea6155b05ad85d6c2cd61d6b0bb587d6c13b61e3b0ffd85fac113634b37d41e0c0d050629d305b8859442e2217c905e4830e414aaa28305bc85d0d4119a2838fb18284c2bc9828386008c74c1a420b08ee41c7b0416119c838f7aa0c0c2fb20bd9050c85fa418322cd30b3587bac3bd62a12e241c79743ec68303052c85e643c7a09bd06618284c16858883c181886c47f8e38010ead82d6c12d6) (ReplayFast.packedGroup 4 0x1e4765818b87d5606174d05ce876b42dce8ba30aac82db414cefd65068a82f94182a09c50b62829b416ce176704f3a9d94114223f90550857c47f8e25c904e985f4c2ab61d5b05ad85d6c2ba61fd30b35825ac3ad6176b0b39821cc3ff60c470b9d85e1d170a08650fd282324b3620c29314e62e8f3346f3a3ff22bec0b674799a35cd1bf68dc6eacb037c0ea1c0d5605fda385ff85ffd0606a9a34cd1ae68c2ab289a3062a85ea43b5216a904d4831457a061f7f0ed6bd88b734717ff5e0e85b5b334717ff5d8185c3b534717ff64fe833fb134717ff4181b9695a2061dad54518228411c2176112dc829ac2ad61f6b0b35875ac11d61fdb0e9d8561c108e1e9b050388b65b946f81d047f87c9c15ae0b0f0b0f8597c3b7e0bbf05dbbf594138a16c50537823bd794608c90432b408b79470c4942fe7728e17fe17ff0aff8269c17ae0c8f0f8f82d7c14fe1f7f043b87f7dfaca2e1f05368345417ca0c1553b287afb51470bff0bffa0c0d1b86b2235c9187524169283230aff8269c17ae0c8f0f8f82d7c14fe1f7f043bbff0dfaca2e1f1599829b415520be5060a827142d8a1ebf0f3782bbc3fda0bd153b28339447f220d304e9966c42ba61e110b399653b064717ff4181be07411fe1f27056b82c3c2c3e165f0edf82eddfaca09c50b62829bc11de21b10672ae49372470bff4181b440c3b5ab2237b11857fc134e0bd7064787c7c113e0b5f053f859fc10eefd650464827142d8a0a9b0f378c09c15dd)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8bf55dfaa81b5f4c60cc505ca85e55a2061dad54b1bce8dc6e9a9638bffaa68c2ab216256f31823fc3e4e0ad705878587c2cbe1dbf7eb282edbbcc70bff140fa398df03ad403043b6398e3ffea9a304338599c3ece0ce7060b8791dfaca0a66fd31c2ffc2ffe1fff4181aa68d3346b9a359d18219c2cce1f6704738339c2bce1de705f38205c182e) (ReplayFast.packedGroup 1 0xfffad58c3f2a08551ae89240da2061559743897c7c17feb5630fca821546ba24903688185565d0e2f81d18e36d58f3346))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 116 ||| neg 124 ||| neg 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 116 ||| neg 124 ||| neg 126) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 116 ||| neg 124 ||| neg 126)) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b116 : f 116 = false) (b124 : f 124 = true) (b126 : f 126 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 77, 87, 120, 142, 155, 193, 214, 232, 249, 253] := by
    by_contra hno
    have : (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 116 ||| neg 124 ||| neg 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 120 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 214 ||| 2 ^ 232 ||| 2 ^ 249 ||| 2 ^ 253).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h232 : (2 ^ 232 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h253 : (2 ^ 253 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h77, h87, h120, h142, h155, h193, h214, h232, h249, h253]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 253/2=126 by decide, show 253%2=1 by decide] at ek; simp [b126] at ek

end Packed313Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L1Proof : Packed313Bank.R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L1Data.last (assign p) (Packed313Bank.L1Data.link m extraU0 extraU1 extraU2 extraU3)
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b116 : assign p 116 = false := by
    rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b126 : assign p 126 = true := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L1Data.block (assign p) result b32 b38 b43 b60 b71 b77 b96 b107 b116 b124 b126


namespace Packed313Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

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
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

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

end Packed313Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L2Proof : Packed313Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L2Data.last (assign p) (Packed313Bank.L2Data.link m extraU0 extraU1 extraU2 extraU3)
  have b32 : assign p 32 = false := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L2Data.block (assign p) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  (Packed313Bank.R0.main (Packed313Bank.R1.main Packed313Bank.L0Proof Packed313Bank.L1Proof) Packed313Bank.L2Proof)
