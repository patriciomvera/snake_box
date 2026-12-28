import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(44,true,true),(53,true,false),(60,true,true),(45,false,false),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(44,true,false),(53,true,false),(60,true,true),(45,false,false),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (44 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (∀ z ∈ ([(35,true,true),(44,true,false),(53,true,false),(60,true,true),(45,false,false),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,true,false),(44,true,false),(53,true,false),(60,true,true),(45,false,false),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H2 := by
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

end Packed33Bank.R1

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 2)) (.fork (leaf 130) (.fork (leaf 469803011) (leaf 738238467)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621))) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697)))) (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 118482109776547054372307076))))) (.fork (.fork (.fork (leaf 118482109776551452418818180) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 1187857)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97316511015053) (leaf 97316511015049)) (.fork (leaf 97316510998665) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 87421443301511))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 100615985488007)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))))) (.fork (.fork (.fork (leaf 31337759301653) (.fork (leaf 31337759301641) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 119309428007063)))))) (.fork (.fork (.fork (.fork (leaf 119307280490633) (leaf 119309428007061)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987))) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 14698127515))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768))))) (.fork (.fork (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 55528894341157)) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88253503491431971867082756)))) (.fork (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))) (.fork (leaf 99517413499013) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 30239724199943) (leaf 56628540203047))) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)))) (.fork (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))))) (.fork (.fork (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458746023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460757))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 112713432342661) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 127007486189767) (leaf 127007486173319))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 44535120437257))) (.fork (leaf 57730333810761) (.fork (leaf 48933703852041) (leaf 57729796874249)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 42336231399437))) (.fork (leaf 51132727140421) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724033677) (leaf 130306155323533))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 61028197523471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 131406606508239)) (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))) (.fork (leaf 62127843385361) (.fork (leaf 123709085573325) (leaf 123709085573321)))))) (.fork (.fork (.fork (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 123709085556881))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 51132995624981) (leaf 46734814781461))) (.fork (leaf 64327135158293) (.fork (leaf 51132995510293) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 134704470319253) (.fork (leaf 119311307415701) (leaf 134704738771093)))) (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 65427317923927)) (.fork (leaf 47834326425623) (.fork (leaf 65426780905495) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 105181121531399715726983244))) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 1826911) (.fork (leaf 52232641437727) (leaf 69825364418591))) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 123710025179297)))) (.fork (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328477483107))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 1892455))))) (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 66528037642341) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338227769512))) (.fork (leaf 1925227) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 139104127590605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856913489) (leaf 70926084153425))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 64328208916533) (leaf 112434676557187077582389300))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672215)))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729562424653919393857718) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 66528440393785) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775325369)))) (.fork (.fork (leaf 136905641107641) (.fork (leaf 136904835801273) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003))) (.fork (leaf 17114816731) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4276487))))) (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))))) (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227361) (leaf 4292897)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4210987) (leaf 4292907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4243773))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4243813))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4473223)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4424081) (leaf 4456849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4522397) (.fork (leaf 4538781) (leaf 4407711)))))) (.fork (.fork (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4473289) (.fork (leaf 4407755) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))))) (.fork (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))) (.fork (leaf 4506063) (.fork (leaf 4407763) (leaf 4440531)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4506093) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4522495) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1138723) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1138755)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 876555))))) (.fork (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9663832080))) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))))) (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 14698020880))))) (.fork (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 12080021523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 13691412556) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 1794067) (leaf 1794195))))) (.fork (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096))) (.fork (leaf 116558433779736) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 1794083) (leaf 1794211)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 14698217512)))))) (.fork (.fork (.fork (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 11543601196) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 13087653934)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 14698266670))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 16308879406))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 116560312827956)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 12080537652) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 15033172027) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 876611))))) (.fork (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561923440716))) (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 136353133035596)) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))))) (.fork (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))) (.fork (leaf 15033262176) (.fork (leaf 15033327712) (leaf 136354475212896)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048)))))) (.fork (.fork (.fork (.fork (leaf 97) (leaf 20341837570051)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 110511187370119)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118480929112868742923075716))) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 120294539230241169366663302) (.fork (leaf 9346855575561) (leaf 46732801187861))) (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 30238650327047)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 18144022454295) (leaf 52228882915351))) (.fork (leaf 106113677861009) (.fork (leaf 29140078338053) (leaf 125905692565637))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 24741897609229)) (.fork (leaf 33538124898317) (.fork (leaf 129363770408741611182047396) (leaf 34637770743823)))) (.fork (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585039))) (.fork (leaf 131404458746027) (.fork (leaf 33538661834773) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 64324987412501) (.fork (leaf 64325524299813) (leaf 65425170161715))) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 65424633159703)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104703966975552176150) (leaf 93696104730988573316399126))) (.fork (leaf 35738221977629) (.fork (leaf 96114251522628260181950494) (leaf 12953575585)))))) (.fork (.fork (.fork (.fork (leaf 12953559201) (.fork (leaf 12953460897) (leaf 1597507))) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127008023109831))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 61028197556239) (leaf 113813078204559))) (.fork (leaf 101553310987325458780586000) (.fork (leaf 123709085524113) (leaf 65426781003799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804116164759)) (.fork (leaf 135804653068487) (.fork (leaf 66526426882073) (leaf 66526426865689)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 123709622493385) (leaf 123709622395033))) (.fork (leaf 68725718491165) (.fork (leaf 69825364418639) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 61029942616163) (.fork (leaf 136904835915977) (leaf 136904835899593)))) (.fork (.fork (leaf 147498100659037338362216616) (.fork (leaf 68727329169461) (leaf 139104664330421))) (.fork (leaf 66528440295481) (.fork (leaf 66528306077753) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 16846315755) (.fork (leaf 2089087) (leaf 69827243728959))) (.fork (leaf 4325659) (.fork (leaf 4342047) (leaf 4309291)))) (.fork (.fork (leaf 4358443) (.fork (leaf 4358445) (leaf 4243763))) (.fork (leaf 4276535) (.fork (leaf 4211007) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4211015) (.fork (leaf 4342091) (leaf 4342093))) (.fork (leaf 4292945) (.fork (leaf 4309347) (leaf 4292991)))) (.fork (.fork (leaf 4358527) (.fork (leaf 4407695) (leaf 4522393))) (.fork (leaf 4424137) (.fork (leaf 4506057) (leaf 4456919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1531915)) (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 1794059))) (.fork (leaf 94567664025616) (.fork (leaf 109960827043856) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11678146606) (.fork (leaf 1532051) (leaf 1204291))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 109961363914776)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 1531939))) (.fork (leaf 1335363) (.fork (leaf 13691543628) (leaf 109962437656616)))))) (.fork (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 15772057652) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 15772074038) (leaf 1531971))) (.fork (leaf 13422362683) (.fork (leaf 15033917536) (leaf 942139))))) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 1990723) (leaf 112163608428616)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 14698479688) (leaf 13422649416))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 16309125196))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨extraU1, (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x0).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 20 ||| neg 45 ||| pos 84 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 45 ||| pos 84) := by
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
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 45 ||| pos 84)) (b20 : f 20 = false) (b45 : f 45 = true) (b84 : f 84 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 91, 168] := by
    by_contra hno
    have : (pos 20 ||| neg 45 ||| pos 84).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 91 ||| 2 ^ 168).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h91 : (2 ^ 91 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, h40, h91, h168]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 91/2=45 by decide, show 91%2=1 by decide] at ek; simp [b45] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek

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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (44, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 44 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b45 b84


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x4e0f8e83c740e38363a0b1d80c7074741a3a051c191dc1238023a1e1d070e030ec3438143a021d0e0e060ef020e040e800743fd81fda07ed86fb02fb407da1dec0dedc0bd833da09ed00f60f76c1dd80dda1aed05760176f873b033b409da18ec08ed0076c3ed81eda076d0db605b6e036c1d6d06b6815b065b6096c016d0f36839b019b7869b029b404da1c6c0c6d0236c10d800da1fad07d603d6e1bac0bad01d6876b036b605ac19ad04d6806b07ab7e0eac06ad0d5682ab00ab4395b06560256862b41158015b87cb03cb40e5a1b2c0b2d80cb074b41a5a052c192de092c012d0f16838b018b4345b05160116870b41858085b820b000b43f9a0fcc07cd86f302f34079a1dcc0dcdf02e60ce68273403983d9a0ecd81b306b34159a02cc1ccdc1998099a18cd04660066c3e981e9a074d0da605a6f01a60ea6835340a98329b04a600a6879341c980c9b869302934049a1c4c0c4d811302134009a1f8c0f8dfc0f18371a0b8d01c60ec683636058c198d04c6806307a370746034686a341518051b0e460646812341118011bc3e181e1a070d0d86058680c361d0c0d0d028686430243700860f06838340c18341b05060106870341818081be080c000d0ffa83fd01fd437eb05fa01fa877d41be80beb867d027d403ea1ef40ef581bd06bd415ea02f41cf5e0cf404f50c7a823d003d61f740f7503ba86dd02dd701ba0eba835d40ae832eb04ba00ba879d41ce80cebf0d3a053a809d438e818ea0475821d001d43f6a0fb407b5c3768176a03b50eda06dac0b68336a09b500da0f5af075a035a86ad41568056a1cb5832d012d4316a08b400b5c3e681e6a07350d9a059ac06683a6a0d35029a0c9af824d004d43c6a0e3406350d1ac1468046a1c35061a021ae083400350fea83f501f561bd40bd501ea87750375781750675413aa01d41ed583b501b5435aa0ad402d5c39a819aa04d50c6a046ac01a83eaa0f5503aa0daaff05aa01aa875541aa80aaa19558255005543caa0e540655c34a814aa02550e2a062ac08a810aa00550fca07caf03ca0dca82e5407283b2a0d95816506654132a01941e95c1d280d2a1a95054a014ac3928192a0495044a004af87c503c540e2a1b140b15018ac3a281a2a05150c8a048ae01141e15070a8185068560a1402150e0a8305010578205000543fca0fe407e586f902f9407ca1de40de5c0bc833ca09e500f20f72c1dc80dca1ae505720172fc39c819ca04e50c720472803961f640f6503b286d902d9701b20eb2835940ac832cb04b200b2879941cc80ccbc34c814ca02650e32063281196086400650fd283e901e970dd205d280e943b481b4b02d20cd28269403483d4be0ea406a50d5282a900a94394b065202528229401483e4b83c901c94364a0b2403258749034940a4a19240925e01241e2507128189068960a2402250e128309010970412001287f141f880f8b0de205e280f143b881b8bf817106714138a01c41ec50762c0d88358a0ac501620e62e0cc404c50c628231003161f440f4503a286d102d1780d1075141a8a0544194504a2c02883c8a0e4503220d22e0a4402450e22831101116084400450fc283e101e17c3708170a03850ec206c2816161984098500c287a103a1703420d4282a140508390b064202428221401083e0bc1e080e0a1b0505820182c3a081a0a05050c820482e01041e0507028181068160a0402050e02830101017e080400050ffc83fe01fe437f305fc01fc877e41bf00bf3867e027e403f21ef80ef981be06be415f202f81cf9e0cf804f90c7c823e003e43ef307bc03bc86de416f006f3875e035e40af219780979805e079e41cf206781a79f053c013c871e418f008f20879801e07ee41f7207b81bb9c177007721db906dc02dcc3370137201b90f5c075cf035c0d5c82ae405703973065c025c862e41170017387ce03ce40e721b380b3980ce074e41a7205381939ff049c009c878e41c700c721a39828e008e438720c380439c107000721fd907ec03ecc37b017b203d90eec06ecf02ec0cec8276403b03db20ed981b606b6415b202d81cd9c19b009b218d9046c006cc3eb01eb207590dac05acf80d6075641ab20558195904acc02b03cb20e59032c0d2ce0a5802590e2c831601166085800590fcc83e601e6786e602e6407321d980d99816606664133201981e99c1d300d321a99054c014cc393019320499044c004cfc3e301e3207190d8c058c80c661d180d19028c864602467008c0f0c838640c303433050c010c8706418300833c103000321fe907f403f486fa60be803e90ef4837a017a70cf404f4807a43dd01dd303740d7482ba405d039d3e0ce804e90c74823a003a43ed307b403b486da416d006d3875a035a40ad219680969805a079a41cd206681a69e0a6802690e34831a011a6086800690fd483ea01ea70dd405d480ea43b501b5302d40cd4826a403503d53f83aa01aa435520aa802a90e54c1950095208a900540f94e0f2807290d9482ca00ca61d280d290294864a024a7804a078a41c5206281a290514c045038520c2902140414e00281fc907e481f206f260bc803c90ee4837201727c3390139201c90f64076481b261ac80ac9016487320332702640c648232401903e9307a403a486d2416900693c3a901a9205490ca404a4c02903c920e4903240d24e0a4802490e24831201126084800490fc483e201e27e1b880b8901c48762036240b130cc404c4806243d101d1381a206a24151202881c89832201224111200881f09e0f0807090d8482c200c243a130684028486424121002138782038240c121a080a09808207024181204080809f00040ff883fc40fe037e20bf180fc077c41be205f019f1c13e003e21ef107780378c35e015e202f10e780678f02780c78823c401e03ee307b803b886dc416e006e3875c035c40ae219700971805c079c41ce206701a71fe0a7002710e38831c011c410e300380fd883ec40f60376382ec00ec43b620db005b1866c026c403621eb00eb1e06b01ab1055880ac072c4196302580c58822c401603e6383cc01cc436620b300331874c034c40a6219300931f00980f18838c40c6034620a31808c070c4186204300831c00603fa20fd103e80de8c17a007a21dd106e802e8f0ce804e8807443da01da303680d6882b4405a039a383340134431a208d000d187d403d440ea21b500b51f80d4075441aa20550195104a8c02a03ca20e5103280d28e0a5002510e28831401146085000510fc883e401e4786e402e4407221d900d9102c8c3320132201910f480748e06901a91054880a4072460c9004910448802407c47c1e200e221b1105880188874460d1005110c888244004470f080708818443420142301080e088304408201023c00203fc20fe103f00df0c17c007c21de106f002f0e19e009e100f087b803b8606e01ae1057080b807387f067002708638411c001c21f6183d801d8436c20b600361c3ac01ac205610cb004b0c02c03cc20e6103300d30f053001308718418c008c20861801807e841f4207a01ba1c174007421da106d002d0c3340134201a10f500750f81a806a84154202a01ca10650c0940114200a10f900790e07201b21059080c8074860d2005210c908248004878788038840c421a200a21808807084184204200821c00403f820fc103e00de0c178007821dc106e002e0fc3380138201c10f60076081b061ac00ac1016087300330702600c608230401803e8307a003a086d0416800683c3a801a8205410ca004a0805061e400e41032086900290701200e20831040880108300200fc083e040f003703e0b8003810ec0836001604330304c000c087a041d000d0386a002a0405021c800c8181200220401021f000f01e07001b01058080c0074060d0005010c808240004070f000700818043400140301000e008300408001003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba89514c200413ba0b6304be835f46b9222f11d648c5242d0216a105ba833ac2dd61eeb048587c2c191615db0f2d87b6c5d9135c98f0585c2c12161f0b052d8336c17b62ec98f5187b4c2ee61eb29d64c9d2412160bcb0aed8bbc43d6615c904e58772c3e16168b0f2d8276c3d4617730f6949d262d960a5b066d857243d461ed3177885dcc10561eb30b4585f6a6293284919c485a6411e21dc90b658272c12161f0b0aed85dac3cb61eb3054a833cc3d4528498b948785467120b690fb4877242d821ecb05858262a671339890485833ac19b60b75063687b4a7313172905e58e7c2631308010b94827743e7a169b04cd8366c12161f0b0b4585b2c1ad608eb067582d6c19b61fcb05458274c5de222f10ae4877244fe20ba90bf483224152a16810639822143de215e29884c7d942c460cf91578826aa6c13084d0486498262ca2087b06384a82614a21e689904c788c3e9a1da29e04c277417961fcb04158242c3e16168b052d8336c133617db133849fc6100208f1057885a04106a16a105ba4b7c67ae20c2318f8497c63e261eb29cf8c5a24175129f1864987b4a63e309cb0f858fbc63cb61ea29778c5ca42d320c9905d44ebc617962af184858cbc614b61ea29178c200416c208e10b404d3c613ba1e0b0b8582a2c12161f0b0b458296c19b60bdb06cd899c256e30b6319b8c7a8c2c461eb29eb8c27742d9609cb0ee58242c3e16168b0b4d8576c3cb609db1338c7cf43d4609d30b11889c616c61eb29e38c272c3e16176a9a38c577462420d2319a84a1c62bba1efd1a98481c6100209610bb085a026f6315cb064587baa77630abf04db82ffc175e0bdf0aff8593c3dee29d10b4f4a6c6133216cd067082e8c2b9223510f2d49ac613ba0bed0fba833ac3dd6090b064585a6c3db638b18f9e8238c13a530b18aee878cc426217950b02856e44a620a7d17e885ecc2d86170d1a98c57f416e525318aee82c8c1a9a09830bfc484c62bba0955151882c8c1a9a098305fc4a8c6180215dd0f19829f45fa217b318e8831943c6a15b90b20821843df12fd1860085c8c1a9a1df30630835b43b6923d184858782c2d012dd18521827ba6ba30a9d0574497462e721ec49ce8c281418ed29d18b668db4263a31e3306b985c327da3169b0f9e4bb46105a1eac9b68cad04498236c11568c352c1196090b0b458576c1ab637c09268c7cf471a3090b0b4d4a3463d4630d19df085b6a41a30c930f9e4fd462ec609d297a8c20042e1609cb0b4082624139133518b41877ca46a31f0b04e54f54613320ce10b66832c24aa30d230ef94e546139629518f8585d2a62a33e51056d4854612160cda9f28c2c2c2c352e518f198228c524126518ae182dca74a30c3504da823d264a3167b045d82d9c3db92c5186008e64471021edd0b9d8259c16ce0b3b057d834ec11761ffb0b3d827a42fe216410b7085ec44b231fa106944e64618022e910b70827847a2216409748c7ca4612234410b6e834a43cce0b670f1d822ec3df6167b1c48c79a42c3217b09848c7ca45e223f119108879a25e231f29058c824642f620d29053d88c462e760afa9e88c2cec5a23173b1c404d4462bba0b030681877ca52230c010b6e8799c16ce1e3b045d8581c2cf61f190ed0821c244231efb1e08c78ec3cce1edc9a08c7ca42e3209551408c271c3dba0abb0bb34ff862eea2fe18f2d87c2c2dd527e184ae87c6277c31f0b0f2d4af867d021e6899f0c79742f6523e1841f859442fdd2de18bdf859442c3d25e18628829443fdd29e18b638255263c31f290f19821ec2cf61e3b045d87bec2d2e0b670f3485ecc1aba16dc9a70c27942f6524e186008577411aa0ad5041f87b744142090c9bb0c34ec164d27618af985eca76c323610f944ad862e760d6699b0c35742f6523618f3382d9c2ece1e3b045d82aec3df6167b04e3879a43f620d1904aa499862bba0ce7064b829f444c30c330581858ca58c31e3b06c34d1862c1620609230c7ca414f615fb150087ec240c30c010aee87b743cce096706b3878ec1a76173b0fb385e9c192e1633061982c0c14fa08d50b6a87ab25d4308010b9485a0417520ca1054c832c245430c7705b7821645b0134a18aea82032494308010b9485f843fc21f309050cf704164d3f218585856ac3ef13721853e876e412f209fd0b3c4cc8613361f0b05ed4f4863caa2c01046e894862d2e39218f1d8799a52431e730ee14c4863cba0d2306a64f8863c6617c30b11835343d662a218f2e87ecc2f65222184ee8782c504224c09a10c277417962b411410c242c1a8623009010c57743efa16fd0b194df06670239c093e0c20046802172895e0c7c2c2e1533c18400835846b013dc1869d8259a5b830d3b05234d7063c7625c18b1d85902738309dd04d18350c728121c18ff987aca7d8309dd06a18a5026d8308010b948bd042d0208d106b0832c464821e9905d4493063c16170b1460c242c3e160a5b05ed895025e8317290fb08f10464820ba895a0c2f2c1056090b0b458296c2fb6254199c08e50657021eb294a0c308c3e79314184ae879a2428317290b3782ea25c830c5d0b6e4d9063e520b990bcc879a2548337810b944c90615320ad106584f1063d320d1105584d10611f60afb0f1d85cec2d2e0d671fc0cb0042db92f818ff1829f26f030ab305d449e062e5215a90f594ae063fe60ba299c0c5fcc2c461da29ec0c28242c812d818f6687b726b031f610b4049606100216b50536834842ee9218185858596a7d031e3b0f7d4ba063e7a36818b4089a061b363a818b4582a2a5503087b0b3d878ec1176169705b38b0043db9388184cb8b0044e013081860082cec15f616410624834a24e030d670f6e4ec0612161dea9580c2b943cd133018f1d858ea46030a5b04d14f4062d4a15c5054a4d40618020b3b057d834a416520c491f00c30242c812e01840285de26c0309a5063c498062bf608711500c28c43cd132018f3485f442c813c01860282ee2580330010f194d0062d020ba90b8587c2c3f95300186058282c2f65) (ReplayFast.packedGroup 6 0x1e4106048a59416de2f559daa82f643c6a16209daac300415ba084d04868d65416192d55847187cf26aab1e330fd98e5562f6629558f2e82b7262ab1f291cca828c43cd21ff1192a85cec100e09e8992ac3004167616470b208790452ca0b6f04f487fec180e0d3b045d8259c3e4e0817056e82134121a0b0d0f1a8d65614422e510b224e65618021f290bd8821ec18f60a7b0f1d834ec2e76163b0ffd82bec2c820c090b1487e245bd13895860087ca418e2087b063d829ec3c760d3b0b9d858ec3df61ffb057d85904181216290fc4879a42f4a09e8908ac30043e521e050b188339410e2087b053d859ec3c76173b045d858ec3df61697057d87b1c2c822c0104aa830242f4a22e495f2c30043e5209111672821bc3c0a16310438821ec14f61e3b0b9d858ec3df60afb0b20830242f2222e58b148f3963f121e689672c30043e52080515328d5942c82093b059d88e941a76173b04ca87ac43c0e15fb0f3487e244fc135658f208214416de2965866682754174625390f2d85ad43e1616eb04ba4a99614a20b6f06668275417460a5b0b2d8242c161609eb05f58fe963dea080c97d2c8d64174537a59a02827724f4b17290f4c82a64175133a584ae85b72474b1f290b1d82cec3c76173b043d89802534b344106944c696100209dd04d585a6c3e7a3ec10ba18a46419f132a584ee8350c3d453ca5847185cb2594b085d04b64d296100215c90ee482624624930a584ed85a2c3b953f2586718236475b137259ff082e8a4e4b16cb0ee44ec9618021dc11992c59042c761e3b0edd82f826a4b1e5b0f8585bac16e929258f018c1a2624b25190b40484961802169704cb878ec2e76087b059d831c4444b08510b204f0964e8a0999040a8b3143dae20249412c7b744a4217b29012c27745de20bcb0fe5820ac12161f0b0b458296c19b6099b0bed8274c638a0bdd15b84c7163d46096f1f604fb163e521e33057285b943cd217b305fd82aec172d3cc58f1d85a5a598b080104ee829642cb20ad705808e5a45de21e231f9085f2a4e8b080104ee8d5143c020b01041e878f44af1354584ee8ce14708a398506a185d0c17ba0c3d0f518801414b61e5b048587c2c139615c90ee4823c463f13845840085ca43fc208110b00834046272257906118a3446f513385840082774120217010fee858f440f13985840085ca45be215c90ee48cc1411e20cf106b482da46272200506118f6a42d020aa10f9089ca43d46090b0b2d826ac161608f90b95857646c09330584008ffe4580a3a79108c87acc55f20b63123c87d0419822df91b02c32ac2d361eb91f608c81618f21ea31e02c86043d552c059bfc85ca2680b3b590f9e87a8c46b2169a9802c7c842d0120059fbc8f2e27ff3172913fc8dfe66bd239f093fcce9e442321eb3157c82d8c63f22df98485835ac4e520a950bb28f36263f3172905e5826ac2d360ba91f6085d945c512af984e98336c15b616db048582c2c3e160bcb041d85dac58d20a949fbcc200413ba0b010b808d5e41a861ea30f2d87c2c139633189abccb7c4663125798fe7881e272f30c470523878ec1a761efb0b4b82b1c6c8233689d3cc5ca42bb617db048585a2c1ad6082b199c491e62ec60c730fb1882e417e12079840085ca413ba22b9044087f8410221737055487cf45be231090b4d8266c3b92090b0f858332c19b60bdb04e987acc2ec61f6305f848ae612de3cb98400827742d021e0b1a788242c1a8632f0905cc5ca419960acb048582c2c17960b6b199cc2ea42eca0a949e9cc7c4c3da52d398ee4835a4156125398400888842d0129398ae68355a627309dd0eee82f742fba1fdd041e8c5647ae234f10ae48262410021ed70b40490e62e0a0ac49c1cc58ec16761e3b0b9d8799c132e3f809beccf4a43d6527d98f7d857ec3c76173b05d38569c5da12dd984008274c75b209db066085a2c69b121d98416826b27db30bad1d4c82e9c7d0236409d6cc274c2efa0adb058582e6a79b317291e0482ea269b31dcb0ee44936616160bea9c6cc7d3464122fe10fba4836610da172c9facc7ffc17e21e9d0b52859ca76b316231f608cd6666421eb291acc242c14b53d59866d8276c1216168b05e58772c78b13159840085ca4190216710f38856a4131e1f8f17544c96675e231f11e2ccbbc43b912c59840082b0411821dc91ca882ac260b309dd04be8274c5f3330d105d14de663eea27998b758ee663e161e5b05d14ce667a32080091ccc30047102173b059d8590410a22a8106384c66612760d3b0bbd4fa662c921e68974cc21c418e20a3115044ea6671020bad0b9d87e9a45330c010f948294410a222e90572879a43df615fb0f1d85cec10f60b3b04388ac6610621640998cc26242b912319848585b2a7a330c6d0b40827244a331ef10b788578a523308a10fbc4c46612d20ba8908cc7d942c461ea3052d8256c12160c8b05e587dac5de20a94960cc7d8c3d6534198f1d821ea48331e330f7d82fec3c760abb0bcb82e5c580227e985b985eca77d30c71063d834ec164e170c9ef4cdd8418f52de984f4879a26bd30bcb04158242c2d160a5b066d85f6c3d4609d30b11831cc3d652ae98f518cba661a209d29174c30043e522b690f1d821ec18e208710428828c410621e691bb4c59042bf63b698b9d82cea56d323690f944cda65802095491b4c7bec2c0e1e691ab4c257414621f189cb4c205419322ef10be582c2c3c9615ab0ae88b80274d30a4b051587aac15d217b904c84b1a62e52176505f282ea42ed216729834c5ca411f21f790ff4857426f5309dd0f698580c11f22da904d548ea615e61eb29ed4c782c5b53090b13944d6a613ba1fa30fc78274c45e20cdb1f54c242c3c152ea996f8827226d5309dd1c5487ff43da60cdb04ed8242c2d160bcb0ee58c2a271533af118f88c2a65de215c89054c7acc2e260af29794c5a0419120ba89394c277414b60cdb0f5187ff43da53d2984858576a5a530a5b0f2d8242c3e1615db0b6d87acc2e261ed29714c2fa419f136298b4085a2411e2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d7d1dbe4eb0e1002172912818d20c4c86094f0f6785d3c52860ceb0b758242c3e161e0b05e585d2c4f4a0ba9065882ac43ea21681058882d3c2c0a37fc94a1c20043eea17751dbe85f546c8716b51b404990e1002172904cc8d60c12160d4b066585b2c19d63d51055887dd42eea0ca1046085a044f820a8b05f485a2c2d920d9b1dbe82fc26b0717290f0582f2c17523cbd040085ca47aa20ab10fa882fa42d0208c10fa087dd46f6216c89a41c27741a86087f04d18296c3cb60d5b048587c2c2d161e0b05e585bac11961f750bba85f545d4125039481833bc5af92903840085ca42d36099b06cd8242c3e16168b06a585b2c3f960a8b13d282ea419620ab105f487d442d021f410b648353a6ffb325d04aa49ff616f22bfc9dfec5f542d012bfd86778cff67efa0999187e8cef44dfa36d112508352c2e96090b0f8585a6c2dd63b7c937ec20042e5216710f3885b242d9615cb04858322c2d361eeb1dbe4c3f618861f831d3e4fdf611ae09f71bbecdb4467ba2d7c9dbec27743eea177505ea8f5f6156a1f3c96bec277418861f830f9e4e5f62d6a09d1050c835d43f3a162d0bc9879b24cfb1f5105d44e9f61002172904ee87cf42d36099b06cd8242c3e16168b06a585b2c3f960a8b12508db042ce21e710b644cef63e1e1e370b8f8db443eed35bd8b9485a6c13360d9b048587c2c2d1616cb0fe582a2c17522ef1117885a242d913cbd86a58232c1216168b0aed8356c74d930bd8bf182dca417b0c010aee8255472f20cc70563878ec1a76163b0fb387fec527a0d590bac8f3b2527b0c010aee859043c1209e90be085914102617e30ae98833414f93c3d8ffc8301412aa1faf04178c972507b236d06b78bb72407b09d5152687dd4749a27dd9e94833aa77bb1ecd041f4af762da20cb099eec5a6c13360d9b048587c2c2d160d4b0fe582a2c6d8121dd862e879227dbb295105584bb76623a0c010aee878cc76ba095906ac85d647e5a17491bb685cec1ace0997066e8f3b43c760c471fb68211276bb0c010f198b1743e2e0897064b878ec1a76173b0b1d85a5c3ff60a4706b38590419ba1e091876827a264bb0c0106638ebb4158d2c5d8f19827347f3a0c33051985f8c1826359c9fcec577411461653198e829f42fc61f670b19878ec2bce16429acecda742e760d6704cb8c67667c20cdc90cecaf0417b53e9d86a582ac25d3b235905e54da762bba1e330fbd8351c2b4e0c6706738d4043f9a0a7d0f8185c0c3d8a1e4905b6829742f6616970f1d8799c5ed9331d8aee878cc18a616531a8ec5ecc14fa09970b9d8339a623b15dd0f5e8204c743a0c3306298a072743b0c010f8b8225c3c760d3b0b1d8291c2c821e091b364a076180215dd0f19858cc40420afd14f6859043c12164506238591c3c76173b0b4b8215c4fd129ed8f19858ec16761e3b0b9d85e5c132e27e89d76c78ec1a76163b0ffd893b279db1e4714a68794c198924ed8b20878243ca209e89876c5f042c8a3f6d8bf18cf825edb0c5d066e4ddb63ef60d470462833143ca61e4891b6c30042bba216d06ac85d647e5a17ad0ba48e53242db0d6f16d68314c54d9366d85ec859124cdb0c890ae44e9b6749a0ba29536c577471021edd0b9d8799c3ef60d4706738325c6a021e3b0619828cc2cae0813053e87c0c6a221ec5052e879225b5b1e331c4087b74455a173b0f338259c10260c970f1d834ec404216970fcb89fa2455b1e331c4087b742e761e671330878ec2fc616970bd94fcb6129e1ff105948f9345b820cfa9596c30043c6608a315e685cec167616470b20878242f2209e90bfd87fec180e0a070f1d834ec11760abb0b4b831ec12ce1f27040b8295c2f6617b1063885f8c16e609051daa82f0a579b0c010f198228c100e16c70b9387f9c132e08571c40825542f661e1d050e824142fc60b7305e182944791a09e90f04859041a6a163b0f1d8571a419b15dd0f1982dec3c8e16970b2b879243d8a17b30541877ca5a9b0c530bd94d5362e7609970bd94e5367822294d85bd8791c3c9208c49f26c30042bba09590bac87e12749b17f310e04a936199a09d51bcc489363c7608a70b264b136191216809a26c7dd46f621dc89c26c26243de227c09826c32642d120a190b15878ac12160b0b0b658342c45e215c89ec6c32d42d012d8d8f34830c410e1258d845182c9c2fce3a0c98c6c5ca42bb617db048585a2c1856082b05d48bbc415e20ae89e46c294412192c8d9e128347a691b0a5d0bd9492363e52091d11088d83416520d290ff88f3926e1b1fa519f049c367a1a09551f6287d142fc60c329e86c78cc3f4a17850bd98314c1865290d8f7985eca621b095505c2823127c1b16db0f694b8361652360d91888e2024c1b1f6f15064e8363b861e0c9506c29bc144a340c9106c576c18f2090b0b554d0363dde09ef04058afd2501b0d030f264c036474a16409006c30043e52163b0f7d89fd62c8217910f344afd63cde39f499fac300412760a470b2085f0417821f849cfac30045e6a1e8106248a3d43e520831063785ec410f60a7b0f1d85cec3df60afb0b1487fc442e928f5848882bbc66ea1655160085a5c3c76087b0418821c266eb1f290418831bc756a3e750438821ec3c761efb10bacac0456d13e758f9485774132a179504828ada43c7617bb0f3385e5c16a23eb50b9d856ec19ce25b5053e8f6d43d2e0b97069d82aec3c0e0bfb135a4f6d63c660add14da8cf824b6b08b90ada85982536b16130b6182dca436b095d056e4fad63e5215fb048389ad64fc21e689d5ac7ca42dd21629057d85cec14f608710ffc8b74412de1ed706778a9942edd2f3585218a0d418dd2735860087ca418e2087b063d859ec3c760d3b045d858ec3df616070b4b87fec16ce164116008f0d43cd20ae50fc48d5a2786b17f1161ac78cc13d20add05328cf82506b0c0104b787b5c2fee1fcf0b37833bc2dde0aef0bb78af94422a086f04028e2542caa179504828c5543df615fb0f1d85cec2d76087b06238349c3cce0be7059d85ec42c82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x160504aa8e5e4158e3e4d0422834ec1826097b04c382c242dd216789d1dc990c15da3880991dc2004797a0ab10b8885a0448771e0b0b858242c3e160a5b1fedc2f6c74d92fdb8f948bb6c12aa3979066387b1c3c7608bb0f7d859ec3cd233b30f94821dc7c9a16e906384bb6e3ff2215b1ecd49b6e18021f290aee878cc12b2175904a7824747e5a1e690f7d827ec17f61e3b069d82aec11f60c470f3385dec172e0d29042285b74169217e31a464a56e12d227c098adc34842d01215b8f6b87f3c2fee16ef0537885ac12de166f04178259450b6345b86a78e86c123a2faa942dc5d243b8a0c7706778241457361fae93cdc782c12161f8a95cdc8bc455661e7517354f66e18021f29120d87b5c3f9e17f70b77829bc42d6096f0b378259474361dc50417859041676173b0afd879a412d2211b061c8fc6a4137231911394fc6e18ee0cef048287ebc71020aed050e8e7ac7d56176f0f788310c1b122273118c82722423738810576828742ede0d891c754e86e18020d4f048e8f444105e1640960dc2f2c1751341b86c48251248370c0106c0879042cde1ed70fe785fdc2dde0a6f10b5825bc12ca2deb0ee2897aa5bd72fab1af5c24741a9d25eb97d58e7ae15da0a1d177585dba43d717b70f0285d3a5dd7080115758e3ac66d63e6a9575c20043d120a890b4089f043c16169910654e3ae72d6090b0b658a1ac7ed717cb0fe582c2c3e161e6b05d58c5aa66d71e0b0b858242c3e1616cb0fe58c2a272d71dab0b358c5ae1a0a094490b5c8ccc18ed3e6b841c85a025cd71e0b0b858242c3e160d6b052d87f2c17b62ef11d268eeca48d70a8913e04e1ae461608009435c27242b920af1064c885025f571f291c4087b742e761e6704b38211c3c760d3b0f8287bec3ff633f50f348782413d13eab84ee829bc2fee1fcf0b77833bc12de176f0ee28d32c3e7934ab860087ca43c8a3f0b0f3487bec13f615fb05fd878ec1a76173b055d821ec11f60c4706638349c3cce0be70bcb85dec128e0b3b067382e5c12aa1ff911458590455161edd057682874103a1e491c658cb2c18ee1fcf0b77833bc2cde096f0bb7824146b161faf05b78333413aa3eb3101e82a44193a2d7d06068ec042d353acb8ee482bc474e532cb91c5859bc12de0ccd13594d32e7b6624cb8b4c8a32a71970b3117a54a32e2d363db31065c242c15e2272497a5c57742d9a1ed706a785fdc3f9e16ef0677859bc12de176f04cc833846716160517c587ebc14fa081305ec859143ee2284b16be85a6c6b7a244b848587c447d39284b93218a50c3e223edd0b754be2e2ca625d09bc5c57743b6a16530b81820ca671733fd043748e2e18ee090505b78d62e10a217b10600878cc15ba1e5d042685ecc121a29b506108ed525517091d060482ca245170c010aee878cc12b20d590bac82114198a17e316a64fc2e12d2283d1e1e82bb4123a0a1d168588eca46171e0b18d285a025a1716cd06668dfca4a172273118c8e9ca52173e210f514c42e100209dd0b8585e2c163616810b5a82dd417aa092d0b1687cf42bb21e6d051c8d8043d2609a10f5982744631937f38600831dc105e0b6f1bc982944120a34f30b208782413d21ffb04038301c1a76173b045d831ec12ce1ebb0b2387c9c102e2f550bd84d3ce3c66163b059d878ec2e76087b0f3385e5c132e17b1056e821343cba2b2d14da85eca5ae708010fff826243e9216810bea82dd410da2e73869685cb410e60d9c9d39c57243b9216891c26489ce2e520bcb0aed82ea45de23a4d0b4485d942b9209cb0f8585dac3cb63bb3854a8269466e133b39bc9831da476725931f594f6ce2e52169b04cd8242c3e1616cb0fe58b64a43670d9b0f9e4face7a66166f04b789ace3f9e16ef1559c5fdc3dae09dd10598310c3f060d4f067787cf44d0222f09059c353c11c20b610f6b831dc105e3793129c88cce3c0a086e9e99c7f3c2fee1ed71499494ce2d3628c104cd4a4ce1a9e166f04008277467a60c95177882f2c3f96082b048587c2c2d160ceb052d8266c2fb616ef13e988b4c1aaa0b5506ba49f4e13ba0d430ad14af4e2faa1f7499e9c5bbc5ba523d38f7885f5468992dd384b785ca479a60ba905e587f2c1056090b0f8585a2c14b6099b0bed833bc45a72d7d1d364f34e2d120cef15298242c2d960ceb0ae485b242fca0801041785dbc18ee379314a187bc43c0a2d7d0fc1821bc3d360d9b058585a2c3c560d1b046d82a2c72fa16809529c5a6c2bb62d7d041785dbc18ee29430b7587c2c3cb637930f028df0410dd379384aa8331c3d8e1e3b045d880342cf60c7096c9c2ea45de2319292c9c2cc443261fcf11894c64e2d1215c890c9c20042e5209dd06aa82d543eaa0c37068782d7c199e09990670835d419d616eb048587c2c1796091b0ba582ea4196216891989c206414d923139689833841a9d2d13840085ca413ba3b630fd18218c18c60ab3065b87e3c1a661dcf053f8266467c60d4b0ba58242c3e161e0b05e58246c13960ba90b4485b243cda1ef115f1c5ad42d0133e3840085ca47aa20ab118718242c1436171b1e5188b8c2d0227c1068582fa410320b0b068d859b245c709890b5a87d443cda2a41068d82c2c2f9530e38b9482f2c12360ba905f4820642cd93b63840085ca46b8636630b38879c4131e09f70f87826642d9226fd1f31c5b2c71a22d7c9b31c828c18861f8318518b5f42d361e9b06cd8242c1616168b06a58286c2e360b5b068d82a6c11b60a8b040085ca43ffe3dc304d485ccc11661f4f056f8278c2f2609991ea882ac47946168104c485ad419a22ca49e51c20043ffe1711046087d041b3a1f2c9851c5acc7b8520a3979185acc69052f23840085ca47b8609a9045987d3c5b860999067585bac3dd6090b0f858322c3c16091b064d87d6c2e961e5b0ae582ac47aa228230b4087d043b9238238b8a82e8a504709dd0fff826242d6a0cd10ae4821742e2a096d0ed187ff42f253dc393fe8eb0a5b872943056f4d70e2e6e1e3712508352c2e96090b0f8585a6c2dd6) (ReplayFast.packedGroup 6 0x9d30f698338c2e261f3c9517c78cc2d8e099713a782552585f1e3b066382552485f17b30af282552505f2be106634c0be628216dc9017c7ca444221e690f728d044466d3bcf8600821c418e21fd111124f73e2bb62dcf91ac8768a6b9f2e8f0aed4973e17463c050bdc4a73e2e520cdb1eac8242c19e22c1a9b67c242c1a960cb09d67c320c3e452acf841888892659f17230bd948b3e18020871101b87f442c8124cf8f72830c412aa253704384833e13a61ed30bb1897c26e9f1df30bd949d3e18ca17b29da7c34c47d692b4f8bf8827a412221e51061782a9478021eab10c082e8a629f1f710ff8878bc3f8a284e9b27c3004183a3d111beb85902649f15b50f9c8f13e126216609627c7ca414f615fb16c64e13e18621e689427c2b8c13a609851fc7c2b6c1616086a9bc7c300410c21fa105fc4ae3e2b721df899c7c30043e520871063887f44186227f49cc7c300410e20c710fd082f042c812e8f848587eaa6d1f0a5b05d149a3e180215cd0438831c4106217910b204b23e18020d29059485e247c01288f8f94878641a523f0f857d8bc3e2e76370f86b3833724e1f16b30b9b8263c654a087f0f2d8903c3e161f610bea85bac3ee9310f85d18843e3cb63df71707c7c2c3e263e0c9307c7ff43e793a0f84008336c2db61edb048587c2c19162bb69207c200414b61e5b06ad8242c3e16168b0f0582f2c2dd608cb16db4cfde3d6633210f9e4f7de14b61e5b048587c2c2bb616db1fa887aca43ef15db05ed8242c3e160ceb0b858f5da55ef0a5b0f2d8242c3e161e0b0b758f5da49ef09dd175b87b4c13a60c93047187cf46eef169b06cd8242c2d160ceb05458f5de6782294296bbc31dc2d9a3a770ecf87a7c5d6e21b690bbc57743f120ac5046287a0c12a53a778fe28eedc15be287710db87b4c14be0b130fc482b1250ef0cdb0b6d8242c3e16169b0aed8796c45a53bb785718c6da576f1e0b05e585d2c3dd62db78b408cf044f4a17750650832c2636f2eb704e9486de178a16930f694bade19b61edb04858322c3c16169b0f758cf0476f92cb79630821ea696f085105868f7a418e128b78b5c87be2616f2021105bc344c4cc13f378f948e2042e760afb0694824643c3223378b6e825542ece0abb04e3494de3d8e08bb0b3d4a4de13de1fc50637484de2bba0af5151b87df414f926378edc8f0da746f09190b6e4a8de2bba08f50b8182bd2786f3fd706004b0de3d661623067c490de7822163a9c1bc78cc2be60adc981bca74418ed20378fc8831c27faf0bc10410859e26faf17f1170649f5e120a1fae9debc7ca42c760b3b0f1d85cec10f615fb0638831443cd129d78482831da63af1729059282f7c10160a949b6bc36242d2615c9185287b4a65af1f531a558bf6c140a38d7136d8d16a71af174904cc85bbc76ad20d7840085ca43c160bcb13abc99f42d013b578537877142cde17f70f6b8d55a5aaf0b650f594d55e3f9e2de7060a8259416ca0d651acb8338412de0c010b9487ca4105e16cd06778ae5c3c820b110b2082ac416760d4b0b9d8242c2bf60bcb188c879a2572f2917040085a044f82244b0f054d65e77ce37e70670825bc2d9a0c010b9487ca4412e1e410b2082cec2e7615fb0f34825a417521fcb0f858266c5afa3a3a904bc2004522e16810f0585c2c1516090b0f8585a2c14b60bdb06cd87acc5afa2b80948bc7a242e523c1704858352c199616cb05588572415920d6918e34f05e2d362d7d0ef68a6c2482f0c010f94858ec3df616410f348790452b537e786008c29c2bb93be7860087ca4135e089f1a5d8307a5bcf29e70677825bc2d9a377c94f3c20bc19de16cd04b788d9c40e209610f058342c2e16088b048582c2c3e160c8b052d822ac3cd60bdb0bd58e9341a0a0ba31a0d827742ffa0d3891b3c3004494e3ea70b2087904500e23bb163387c443d4a0ab11b33c352c3e96090b06458576c3ed63a4d054a4b19e1002172904ee8a01c2ffa27870f448228419620d4b0ba58242c3e160bcb0b15876ac2cd609cb05d4834142b920a190fd6835127d4f1f29059d85cec2bf61e6904b485b347ef62d7d1e8882bb4520524a7860085774764e30a784ac82d642eb20d810b1788cec145d3b27860087ca4610e26270f208590416763d110b9d8b5f42d9a0aed0afd879a412d229029313c20042e5209dd1ec385ff44f0e1e8904508871c19620d4b05a585d2c3e96090b058587c2c191615db05658272c3ed63a4d0ae482b24152a0b6918e3c27b417e121c78b9482774159a0aa31c238242c1796162b0ed5859ac2d360d050f9e835143cfa36470b9882d2c2e961f4b058587c2c19160acb04b587c6c107609cb0fb58572415920a9505b48769413da3f589b23c5ca4488e0b9105d48292c14320b0b0f6587eb42b9124479e0385ca2708f172906258352c1ad61731054a87da417212787840085a041a720d0b0585822aa7b0f0801140382b34119a0aa3134385a043c16090b06a5835ac6e0d26878b9487a2472d6090b06258352c2d960d6b056482a5416d220869843c5b347ef5208785c885cc43ea22dfa9b83c20042e521681068585c2c11160b0b0f858322c3c961e6b0fe582f6c2f563a4d068282a54128a0a8905e882ea43ed217309e03c7da41ad20a951e3882b22700f09230f514a01e2e5235fb0f448e5ac12160d4b0b6582ac419620ac90fa8835a45bf73f6b05d44d7ee100217290b408782c1a16170b04458242c16161f0b06458352c1ad61e6b05ed85eac15623a4d068282a54128a1f6912354fdee18021f291abd879042c820b3b0b9d857ec3cd209691d1d4d5ee1002172911dd8e1ec15121e890b4089f043c16170b048587c2c1a960d6b05ed82ac4749a1f69054a4e1ee2e52396b04858352c199616cb055885724159217ed06b482fc24777080112dd822846b773cbd0658496ee100209dd0b408782c1a16170b048582c2c3e160a5b045582f6c1a723a4d06018768a6977160504aa8e5e4198e1e3b0b1d87bec3f0e16410f3487c143bb21e090fc248cee3e52)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f290b7482ca43dba746195b082beaa8c35ca1052a87a54172a6ea10bd785f3c2c3e16bf0f129468497420c510638831ec2cf60d3b045d87fec16ce1edd0514827a297437da1041488e94e802341915b45f6863e5227010b9d82cec1af60afb25508300410e220370b2087c243f421e28a8d0c58744e02173b059d8c944e8016ea186928353a9d4315dd0f1985ecc3cba2d2f069185c8c6e416aa18610824329543087b0b3d878ec11761efb05b38c0bab94315dd0f1998284aa4216630f3182f3c2ffe160b048e89c04e1430c330b9d8325ac1431f290aee85ef43f7a1dff0ae78582c123a27010b9d82cec15f60d2905948e63cde82087b0b3d878ec11761efb05b38e8dc3cd155218f949af04d0426121056785afc147e160b3c109ff02c24352210b058b0042f9e1e7f0b4b8265c2c3a1e3b0b9d8b83410f608fb059d8e63c1a515221b61085f3c3cfe7c218b0e9ed02b8430afb1c3f5b086f04238810b9d82cec15f6387f06a75e086143a091d0f675a0863e5217af04578253c2c16161d3fe0ce2045c1a173b040482bec64a222110694821c42c321e68b5e0c3004185a39ff38e0836043f0217af04a78582c123a3881170685cecde820d7b0f848fcdc491a26dab8e0dd3041a9d51c18ada82c8c3c9941c18600857743c661db90ef2859e412f23c370ae1827f43ce6164104fa829f42ca615b51406820caf9830c010418858c44c6e1640ba60c7ca4ee8216bf0b058247471022811170685cec12aa0afb0694878647e226f418f9485ba443dd7741a9a08587c2c16091d3da0ce2045c1a173b059d82bec50fd5341860087ca4c2822c010b4b8265c172e1e3b0b9d82aec10f60b3b05fd821c418e2203706288c802c2830c010f94878cca90217a904b48314477ae0c71043d831ec2cf61e3b069d822ec13760c870ba38289c114e1f670b4b87fec130e0b270f6382d9c12aa4c8104d987ecc15ba09e90f6e82e742f921ff10bf8824742c82164f05ef82ffc2bfe09b716e8820c4e5020b7906728357ceb0217bf06669a602eb0315dd0afa8570c2e1a2d9f0efe835e2d30317bf04fa82754bd0217350b3085be43c995e818b94825d419d6090b05e58246c2bb60ba90f5982e241b26096cb940c57743b721de50b3c825e465de09fd053e532063c6638370bd95520618021f290f199e004123a41012a80821c4406e5b010bd993c0412aa30bf066353c063e521e33068c857cc3cd228ef0f7d56c063e52169705cb878ec15760cc705fd825541a321e68b680c78cc7bbe34e1191f554063e521e33043d859ec3c7608bb0f7d85a5c3d8e242f0f34504063e5215dd0f198228c1366440111d29d00410f61e3b0f7d8289c114e0c170f34827d4499e095d051882534759e164cba00c300410e22037158c510062bea3bfebc00c7ca471022e0d1f9b85cec3cd23bd7057d87bec1a5237ff8f1d821ec731d3bff8f948b78418e23b61043d878ec3df625ff90da879a273ff1f95177f85ebc2c3e16bf165f4bbfe40fe081d1c408bf7c7a22173b06bd82bec2b4e0c6711bf883fc159e1fcd18bf483fe18021f2917068e1fc3dd20b810bf782e943e11237f860083604145e094f043282e943e122e0c98bfc30043c66387f05a78319410ca17b318f08214c14ba0871101b87db43f4216409c3fcb83450ff0d2919288e63a40ff0c010f948cafc123a388114088bf7c5c1a173b0f74835ec3ef60afb064b834a464a208710638858643f420bc105a489c343e1132bf85a782b3c129e2cbf8632892fa697f09c3053e492fe3c66366f1bf78e552617f1e3b105fc58ec3df63200979fc58242c3a2e0c939fc576c17b6090b0f85833ac2e1622f10bba4d4fe13ba25cf05d1835f449a20a5a909fccc7c3b453e3f84ee87e8c10c60bff0b698202c5f31323f9267825546f261ec70fe8822ec67dd383f8aee87c0c2d71303f869d824ea407f3b5f0f6e4ff7e7b821f9697efcf0442d2d37df84ee8957c13ba08430bc187cf247bf3aaf04fb4f77e2d2e099705cb878ec2e760abb043d82cec17f6338e976fc58c410e2087b0b3d878ec1176169705b38b00462bd34df8f198be7c6cde37ef16008e55241bf08011eac85724539e16f116264ed7e3cce0b670f1d822ec3df6167b19c74d57e4c1215ee92afc274c3da60ce310684c57e72aa1e3290afccc7c55e23a5e972fc79742e46094c932fc299416e53a5f8b94827741796169b0aed830ec17521f3d0f59823942e260af31fcfc2e7415b92f9f8600857741ab20b590b17858c410e22cb70afc4b67e3c66366f1bf78b0042f663a9f0438831c42c620831107782c7a753f1f29043d831ec3c760d3b0f7d87fec3c2e1f970f34897843dba0b73161a82ab41225271f853d8b13c14a20c70998fc27747c3e1eb30aed82f6c12161f0b066d8266c4c1e1ed29f0fc27743f8617730f9e89dbc3da52a1f84d58576c3d6616230fb2833e2683f169b0aed8bcba703f08010b94859c412e21e849ff7c274c7f1e1e849bf7c2d9c47de08bb04188cfbe2cf6087091f7c799c16ce1e3b045d859ec10e20c7105188803243df325106384fbbe2bfe1fc51db74dbbe2db61f0b069585dac40dd32ef863889cd410f60c490418878ec137625b49477c78ec3cce0adc9077c300410a20a5118064ddbe3f8a1ed293b7c85442d353b6f84ee8350c2bfe087f04058290c15c62ae892b7c30045c1a38810b9d8c2043d020bc1139a4d9be3e52169704cb82e5c3c76173b055d821ec16760bfb043889a3c5401306f8b0e8a83240df17290fff85c942d5209a906cc8c75a575f17290f9282c12475f17290fff821743bd20c19054a4e6be2f9a1e6c94d7c27743b9631f10b4587ff413b61ed29357cc944779d3aaf840085ca42ce21e710f644f2be1b121ec89657c86743d6534af84ee85a6c2bb6212e9457c20042e52167104b882a125e5f3e2f0f594dcbe2dba39210f7d4ecbe13ba0b63130787a8a465f0a6f0612831ba5a5f1e330b4b8595c6e9d392f93808eda4459d312f856087722425f22710f9e4f8be13ba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15cd1bf785b72d6931e0b2fc485c2ae6930b9306af54d2613ba0c2d2e589ce24fc9279491d2682e8c6e4a0a5b055a89342f29309dd0aed82f6c12161f0b06758266c7afa1774bf24c200494923a4d0aed82f6c12161f0b067585c2c3eea40490bba5292610020ba31b928de6414b61fd504858782c57c54c4984008277410160ba31b928de6414b6090b0f0585a6c156a1f3d2024c7f5457c57f89a97882772bf13090b0f858296c17b64b88abc4c33ac2dd6090b0f858576c3cb64b899d268768ae71372092e8485ebc3bfe17ff0f7b91624749a0bdb0f8585c2cc5114589a54482e8af3131f290638821ec18f6167b0f1d834ec11761efb0b4b87fec164e0b670b8682b743dba095d06569aa26586a1e68a544c296c12161e0b3144c8bc42f9e161d2e44c5734f6816c8984009a2243f6a1721045a85a043dea094104065a2261002172904ba85d042d020d21049082c8414da23af207885e7417ea1df505d48d80410f216730aec826e4190a0af9040a82ba2ba1309dd04059c4248a121ffd17cc87b4a8a131da33c84c796c3e1616db14f8524265a52213eb884db944bc126608b084c7cf4663e2dcf0b4d5782617462e0f0f2d538262e521fff067482672cc131eb31b478242c695e09d318688ae02e4130b150b8a85f94142a44b12178831dc100209dd05d18296c2cb61e5b048582c2c3e160bcb04f587fac1236169b051582fac3e360b9b0b7585f34d1e209410ba08350416820975055a87cf42efa0b6304698d2bc1a9e161d24f8859b42b9a08892cf8c9c0446220d28a4f8c5ca43ffe1f9d05d482ba42d3a080d044687bd29de3097513ee87acaade30ceb0f758242c191615db0f6d87acc2ee60cd2a978c7cf45f4a169aa178c5ebc3bfe17ff0f7b85f3c2c3a15cd12b78bcfc1abe15c50fcf5a3c6b6e217af0f7b85f3cc1e3161d23b8503c610021da3052d8242c3c1617eb0b40824842d1947718ae69edc66fde1edcadb8c20042e5209dd0fff87f146d1e090b0f0582f2c2c560cab04d5827ac2fd61feb048d8326c2d36179b0aed85a042f9a17210690824841642097529d88768c15f2165b0f2d826e416161f0b056585cac3e36083b0b6d877c4d76216d923d88575412fa16f5066985a34ff621eb30b4e87dcc74d20a1905d45fec62e521fff0499859cc3d3a25810454821728f6309dd0f9e96ec619260902b5d8dcec42bb225ceb9d8d8ec413b953b1a1d88353ac7630b7d12e750ec613ba161d26d887ff43cd94db18f94827743ffe1f3d0aea825f41746165b0f2d82c2c3e161f1b041d85b6c19a617730f59859cc4b021e9d05ce825a419ba1e6706b3878ec2e761efb0f34820bcd9c15cb185988a744efa278b13998992c61a9e44b18412827baf1631729040585c54192a3a4d0be78576c17b617db139f8338412161f0b0b459d0c41a9616cb0b85820ac5a722ea0b998d70c42f9e6331b81887d846d1e090b05e589e9413ba169b271887dd42dd61eeb0f858322c3cb61edb0ed187b4c13a617730ffe8d2ba9c63080104ee8c16411821f3d055885d2c11961f0b0b4585bac1ab6177504018768ab863099906709c0c4e8632c590fba833ac2dd6090b0f858d60c2e963c40b818c903c17455031866d85b6c12161f0b0aed8796c9fa37a110ed15df463e5215dd0b0e9dc4493a2087d0bff82a7c10166dd10f3487b94a9221f8934e85b7463df615fb0f1d85cec11f60b2905048c204d3a3749104af52746dda2082f2f689b3842e760d6719d257b467e221f28b768c30043e5278910b0482824aca216952f88879a43df609fb0afd82fec3c760d3b0b9d82aec11f61e670af385e5c170e1ee7058b82cec19ce0b97069494e4413ca0ce5041785904149208610fd0831841aa60cdd0aee878cc11461e8d0afc82b0c2f664e51053e9b5463c860d82a6a8c2774dca21eb306c9985443e7a1e9b0585822ac3cd60d3905a2585462baa0ba31bcc87d84481d6e5197d28576a9ca30a13143889f62aca30c010f9485774bb221e690f7d827ec2bf61dfb05fd878ec1a76173b045d82aec11f60cc705c382cec2d0e0b97069482554a7226f9106ac82d6413f20d8d0f7c5be46180215dd0f19859046f1e08610fd08230c3df215b906328cb3aa7233bb10b178202c61025690aec8d2a447762162f04059b3842e7609073b48834a411f61e3b0fc38791c1a2e17053348835742cba21772b485da463f125691ba488247acd230c01069487c6411f61e311ae052a4685226ce10b9d8359c9e2142918bd78202ca9221f8906979d24650ee21b6aa48c34a415f6173b1da75e2463e520b29047d82bec3c76173b0f7d902461ace7f11a788879a2be231f290b8c8a23a9e23095d066e5dc4610120b29047d833ec15f61e3b069d85cec3d4e1ffb0ee385e9c3c2e0d670f6e9e4442bba1e330b318258c2b597911b4888bdb4105969118600857742b5a09ad0afe9384413d21fc10506824d29c231e3304b985e943c256611957b82e8a8c23091d04f75e84614463940ad08d8f843e516a11860087ca42bba4011066a82b54197e16bf06928e2042e760afb0694888443cd209190b0c85b74449a1e66a808c7fac123639aea008dbf84ffc30d2504f757f862c6a09acb7f0d6784105e09ef0f94917847102173b059d835ec15f60b2921f098f86d9c23f10a1f0c30043e5222110f348b23c7e6e1f0905e09c7828bc315dd3870878cab3c31f290f8b9838457c171e18f9485a5418ca0ba53d708fc42bdc315dd0f19858cc18660b030f3187bcc2ea57ae18aee878ccc1c278e1367085cec710216630f31830cc2ffd6ce1860082cec15f60d29059485e247b0178e184f7857743c6647613870c598c3cc60c32b070c7ca4192e0a970b9d82aec1ace16fb0b6e824641a514761860087ca42bba1e331c4085cec1af60afb04438245c192e30b7069482ca42f1209190fc4858643e1216dd04108799c12ce1e3b069d8321c1b0e169704c385ecc3cf21db92530830cc146608fd0689529863c661f930b7985ae417f142618ba9830caf8c3) (ReplayFast.packedGroup 6 0x4ca90feb921e2bef308010602828141aae0a770fbb85ddc19c60bd513588274c75b20b41066d82b6c12160b0b04f58292c17d61ef50b488d2828af30c011408890dc3dba388104aa859043cce09670b9d8d8343c760d3b05e38309c19ce09171840834a4190e0d870ba38229c2d2e1f970fd083184e2727879068a82f148f52085f2e545e1e6a0f21fd70b07921e63cee24f7056f541e673a217f72e54501e610020c010b9485d34502224370f6e8e204de8209550b208799c12ce0b670b9d879946c1a1e3b069d822ec178e0c2706738279c3bce09170b8b8c2041a521efb06438361c2e8e08a70b4b87e5c2cf608890524821843f420c612a5c924e4178a169310db8336c1216166b06a287c9412e239d1305c552e62bba167d053e9c4e4114631210ef28354c16466d50b05cdfce42d9a0d56bf9cc5ca413ba493905e285a4c436e0cdb0b6d8242c3e160bcb0ed5859ac1236169b0aed85dac17520d4505a287cf41a0a1e0304b6877a43f3a3d010f59524e62d9a64e8b89cc57743c6608f5067a950e419fa0b350adc988e43b7156398b2782f7c17fe0baf055f908e42e9a7239b7a085b343ded623984f299d2284735c19050287bdcd87315cd37a0530e6591e1f0516bb550e62bba08f5067a833f414fa312106819bf62e0731e3306b38265c66c20cdcbfecd2424bd515fd98b21828cadfb30c010624821842bf21de4b3ecc30042c760b7b0b2083124c2b21de4b9ecc30042bba1e330594834a42fe21ff10404859043dba388106248799c2e761e3b0fbd8245c192e73a90f7d8361c2e8e0a3322ac8340cc2b209b30ef251b6618026cd91c4085cec1af60afb346c82ca498b21e812d0887c22d9b31f290f748b832e9b37159057d8245c192e0b293acc830cad1b30c010aee878cc16760afb048b8325ce75216410594830cc117a09732bf451d663e5263590b9d82bec1a521e19048c93562c6b31f290b638359c12aa1719066e5356612aa09c7055d85d9c19b945598aee92564186608bd068952566e75271598b9d95062a2b333c115e95856618020b290694985a4b7d256590fd0857e2acb30c01043082d228cb31f2904ae827342dba1e6706b3878ec2e7608a7057d825342c320d28a62cc7ca416521785061987c5c3c7658598b1d87bec591e1e68b82cc2c4c98d20aef34cc5016618021f29066382b1c2d8e1e3b069d85cec2c761efb0f0b82bec192e0b290694830ccafd216410bc4879a43fe2759984048344aab330d29047d878ec3f0e1e47121c5a666bc320d950f7790662a3330b293b8c834a2833365690fb7830042bba1fff3e4c835642eb216af0b058b0042f5e1e970b49834ec1a5e094706625f26613ba471937f48582c5802169704cb82e5c3c76173b055d823ec17f60b2906949dc64de32516906af5bc662d260c932b8c5dc66ce321f28ab8cd8864bd516719a4b48c2028e331fff3f0c823bc13ba160b1600858742eba09b70f3f94bc4100209dd0ffe8280c90321da32bc4825d42d02240f04ea878843dee21250bdf5f86619267f88af0cc7bbc8c321f6f0fff823bc123a5c18a30cc7dbc105e6c1904ee9f064a5e17219857d948662e765e68b10cc29bc6a022936be0cc324c13dd5c1985da972a2d8331f5332b49c5a4fbd154198f1985b1c1ace099704aa89d8419b948198400827743ffa0a032bc4825d42e821774b7f4c7ffc11dd4fe98594985a41a5157e98504830241a2547e98f1d9efa63cce0cdcadf4c30043e521e6905a485fc42ef6303f0b205f7a6180209dd39b482ff43ffa0a0339d48768caf12173b053d857ec1ace5769307482ca41a5252e9337485904189217d7397459ba63e521e410bf8879a43f1217d712075cba667821774a974c30043e521fff3274859042fe26e690f3487e242cbd64e9860087ca43f4217890624879a42cee16e905d8583a62bba08fb0b7d878ec15761f67054b90ea2aed315dd0b1d832ec3c760abb0f8b82b9c8751736984ee87cf42d361e9b048582c2c14b608db0ed185dcc2f25656984ee82a2cd692168b0ffe886ca92d31f8935345c5a613ba516985c994bc2c2d30c010f9482924f4d15e6984e68e202dcd31f290594834a42fe21e69048c83372f4d3164104249a9a62fe21e68a534c334411a20922a934c20043ec217750fba82a3411821f30a634c27141a4a0a250f12961a4bd5209eeac34c27743ffa1da3052d8796c12161f0b0aed85b6ce6920a930b898274c58321e9ea3d4c2f143f8a0a0f1a808303a97530a490b205cea62bba0ce7064b90ea614fa0a33047e830cadb531e6726d4c29f43c761f66aad4c31748b5165a98f1d823ea8b53372f0f9483174534a0a4904248d93c3cd161a98670826642d917ea9855a879b2bd5354a904999b2a29d530ab504ba5daa6f95254a91e9c8336c2db6090b0f858246c3cb61da3047985dcc2cd97ca9bc8482e8ab9531e6f26545b2a6c21209dca654c7b5ce9530d6f2254552a6dca26608b254c2f6c3d6544a984ee9172412860d4305a185d0c135e1eff05ee830f4166615ff04d18202c14b6165b0f2d8356c12160b0b0f8585a2c3c16164b05e587cac1356175b04e585bac2db608cb351487f146ede3eef04e9978a445e233c104e7983c419ed5e298fba85dd4b4520cf70ae685ad467327c2104e7568a6b8520800b514c2004173e50290fba85dd43e6a74292e14c9e94481e08c105585d0a610020cf70ae699f24436e7029065087a8411f17029859c8c1a2a05333c1067b9df243e6a080104ba85d0481e177c98ae69cf24cf93089f176f87e94647e0ce510db8797ae793080126e4825d42e821681049082c8411f14dc9840085c8460d221b7059c51726a69209ef040592722d3930d210f365272648760ba3052d8596c3cb6090b058587c2c2d36179b0aed82e6c2dd616db262485dbc100209dd2c64825d42faa0bd50b4087cf416425bb10fe187ff43d661763066956326100209dd0fda85c842d020b411ebe8238c2ef95f4999e087d842e16240f0f858ff6ace9317b3048989942f693))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd290bf887fc410126cd535d2831843f4245d4aaeac26dc3dda1e36a2eac5774bdaa09cd1c4085cec178e0c2730eac33d411ea0cfd059a57b563b9a38810f6e85cec3cce096705e38309c19ce09170f1d834ec190e0d870ba38229c3f2e7138b66ad486461014cd58aff87bb410fd54d58f598ed647b9d44d58adc857e2f1ab09dd0fd18218c15a548d585ff82fb414fd50d585ef82fb415bd40d58aff82fb410fd5f55bcaa9bfa2deab0c010b1d87a9c10ce16410fe68292411d95b558fb38339c15ce1e3b0b9d82aec11f615fb065d93fa2daab09f505a6535563c660afb307485cec13e629e0bcaac30042bba1e332d0a85d34c72a1e810bf882ca411f60cfb057d85bec3c760d3b0b9d82aec3e0e0c8706c385d1c3ece16970ffd8291c3f2e16c706b382a5c12aa5ce50bd99c79413d20cdd053e85e443ca26e651ce8856e417c676e5270a9b854131a1e8d30f28339419de1ed70b3785bbc606e086eb1cac78ccce4a699504d9990943f2640593a6c825543fe215f31f8782ca2d32b0c01248a96a548cca15cd05da93a54bc2a0a053b4a53a563d9a4894bb4ad3854dc2a5e15294a85bb43e5d5a958aee834a4cb4a4da9047d54a563e1a1ecd04e692254ce2a591505b79a454892a16ed0f1b5125653a24f15398a878848e294895840482f8c16520cfb069d8771c2f4e093505d653c56487633c1298a55c562dda1d9eb38ac5bb414fd4715860085904d74a163b06728b0bae62b16ed0b8f54c5610027d150b4050c562dda1ebebe8acf2f42e22323b0f9882a644f4a0bd10be59e45616161e4aac8ac5bb415bd69158b76821fa922b1e330bd991194132e50650b9d8c202bc2b16ed0fbb5b8562dda0c3ea70ac5bb43e1d7615b7229bfa4942a0a053d0ada854b42b37d724125a8562b9a0c76a50ac300499ca1e810bf882ca411f60cfb057d85bec3c760d3b0b9d82aec3e0e0c8706c385d1c3ece16970ffd8291c3f2e16c706b382a5c12aa360d0ba69db94b9ca16ef0aee878cc2f660cdd04f4880343ca215b938f2829f4dcca0be304c687a349e4a61e5067287b5ccac971e58ef18808416e561e58aee877942bf21e831c1f828ca9dcb1f030b625db9610020c0104ee878cc18b216592e7285ecc13d22b4f0be0878bcf9cb17e30b22573963c6609b32a0c533963c6648250ba699c9481ca09b3321287e4ce9b21ff105949c56415f540e5b55282ff4cb4a08890fe787b5c2dde0c0134b28c2041892173b0b2085b1c2c7609550f1d8339411f60b290404857349e4a65658bfb821bc12de166f181b5a596a0ca44650fd9833bc2fee166f273294e9418bd6e659130857729ccb0c010f6685734e4ca46658524831742c826a65866e8e4842c757265b5d287884a8ca0a6f05b7831dc606e6e5116ab93542a8cb0a6f0ae2831ba88cb1e333da285ecc1012169732d482ca2a0cb1e330ff882ca411f60cfb0f1d834ec3f0e1697052387c142f6617e306225ae961802164118cc82d22a74b080104ee8355416aa5da584ba97a0419d6578904798df62cb4b0c010694823ec15f61e3b0b9d858ec137617470b638359c2c820955066e856d4131a166112da87ce43bc95aa58ada8f13ad54b0c010aee8228c14fa1f6704738339c15ce1e3b069d85cec157608fb0af387c5c162e15fb065d82ca41a525e6930b485904189217532fec53c9613ba093d1387833dace4b15dd045e99094da8a1de3211282554fc4a0c3330749cea43e2e0d290b9d878ec2bf60a870bc38231c1ace0857066e8997c3d1a1ec30adc99f62fc4b70c5101082dcc53da17970fcb8215c3c760d3b0b9d87bec1a2e0cfb28cc9a31416514225856385b1c1a76173b0fcb8325c4042265eb212c78cc1366495904f987bcc9ab148258600857743c667c611408890dc12aa16411b0682ca41a521ff1040487e8418920a491c4087b742e761e6704b385c1c19ce09170b8b878ec1a760c8706c385d1c130e61c5045e9cea413e61752b0e2c57743c660a7d133087f64416e1e7306bc826cc2b726fd904419cf62d58b0c010f8b8325c152e1e3b0b9d82aec2c760a7b0b7d859044b220bb0b262c5c2cd6921f0b0511992a2d18b0d2930b485d4ae18b0c010f8b82a5c3c760abb0b1d8345c2df6164106948292418921752bda2c57743c6617b336a285a5c132e08bd0f1d85cec2c2e20b6b6a2c30043c6617b30b4b87a5c132e1e3b069d85cec11f60b17059d8c204e7520d2925d485d4adc8b1fff368282ca411f60cfb057d878ec1a76173b0fb387fec148e17a70fcb961141a2a08ef1b0685d342cde16ef0fe79e11612de42f8ac22c7f3c830a6fe91b0685d34ef0a0c050502827a43f5e0c51063b5de16100209dd29c28355416aa175505af824fc3e7e7284a9c2cf8fc85f217290592822942bbe09e92a0c8be6413a60d63244282dcc133e16450fac829e44b9e0beea0c2c7ffc2c9e0bdf05ff85bfc157e360d0ba697064180a0a050b0f9ec143ded7285a64287f7c13d209113e42c2e8c101a24d90b2d5321613d2541904ba858343f66265f2bc48358cade1488584ee857741ac60ae3067182b7c175a0ba314388296c14fa090b05fe8fb42f60b0c5104f456c1613ba169b0aed830ec41521f3cb182c274c3da60ce3382c5741612a209e8b682c7dc42fe21ff104049bfa4100209dd2b1c9cfe4b7f21fc5380299814bbf20d550faa830fc15c6760584e98c5442e59660584ee87ffc3f460c630531834cc14fe09d3056d85b6c16161f0b04358586c3e361e5b0f4285cb4165a161506ce85fd41745700584ee8350c10fe0ae304e985b6c3e161e5b195285a8c140a174d37a0833dab7f3179f05cf8567cbbf173f984008277418b21e5918a787cbabbf34079361c87c348af21ecd04e6947e41a2a1fc504cf8303c17ae74a8a8fcc2774c9f27cf9217c8281414ee1f770bbb82b8c13aa09d3066d87b6c12160c8b0b4d87bac9d521f3ca17cc5fdcb8317cf98b9482c943e4a0adf04cf82b8c7fdd64f984ee87774100217292fbc903e43ce20d710ad49daa281f3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x594ca78ec7ca4a63a16090594823ec15f61e3b0b9d87becba3a1e68a98ed0c74ec6a5c18a18ed722473a17d1d97cc98c12ba3b70390fd291d629a3b0d150b379e112aa3b09dd059e87e8c10c60cb30559832dc3f1e0a3d0f998334c19b616db0f6d8242c3e160c8b0f0582f2c3f36174b0f2d87bacc43a5c890b7b58876140a36c11d078768ca4d20922a60ec200413ba17f732f682cf42e7a1fa304318318c15660cb7053f9235419a60cdb056d87b6c12160b0b06458782c2c361eeb3af685bdc98da0bbf04ea85cb412ea1f750b90835042d0175ed850294564741d65edb3d687f3cc4da08050602828142c2a096f2fea96bb43eee171f0ae688e94407d76ed84e987b4c6fbe1f633d76c7c4c66b15aedb50a9edb2d5db0ae304e98336c15b61edb048582c2c19161e0b0ed5859ac2d36086b042587bac1b0a1e8505829ddb410023b7d0b4982d042d020d21059082d12eedb08010b008340415c23b7cbdb6ce2042e760b3b06bd82bec16520d290fb89d5b4cada0d57101f8575aeadb70cd1bff831dacadb080104ee87c243c82726d05718274c19b60adb0f6d8242c16160c8b0f0585cac10d61eeb0b408361413b20b7d0b5a825d2e4db0c77101f8787ac4db746d2fea932a4127e310f061f531b6179a7b40ba36c7f5c16be15df286a82b7c49ee1e770ae68e204b3e22e0d0b9d87dc416760afb3e7c8e63c683270ccb3d6c7ca41a2a1fc505e287f3ceb5a099f042f8d4042e7615fb0b63879a415ca55acbad6c25bc8b5955ad84aa87e94e07145adafea972a2f35b17f704ee9c2b43f460863063182ffc101676ad04e68e2042e765a10bb56c29fc180209cd1c4085cec3dda0b3b057d82f1c184e0ce70b8b8334c16520d2938e68336c111264cd048583084123608f50b9a879b2e15b09cd1c4085cec16760afb05e38309c19ce17170594834a43ee25a1138e6830042bba64cd0f408790417820c0906108a4dc546e08f52ad4829f42e6a554d0b3e9b8b473a2612d2466990b2c25b7e2d0405958b2fc5b17bf056687bdadc5b7b49139a82574d699562d8f9495d34905a6b4d048c9ed24f7d21e3b0513827d48cb217c33a1687afc159a1f76ba16c7bb4421e1ea2b216c27bca19a574d0fe79c0b4905b22113b8c5c0b610021f2904ee9ad34123216193df4878ec144e08a704fa825342f861da335a48296c3cb6090b0f8585a6c2f3616db0f9e9e734152669cd0f69957542d0179cd852f87bb4421d69cd8549858e4120571cd860087ca4ab5222110f349466412321e190bc48fcdc2dba16410f338259c17820c211d28878ec1a762137047a82d4c164e0d0d18e885e345a5d64cd8600857742c820c6130ea5a336178a0a6ea466c202c13dd70cdac2c87ca2a19b080104ee835543eaa0c3f0acf82b8c3dda7604aba6c21fc654a0b9f266a82b8c65d16b4d860087ca43cd21efb04fd878ec1a761e7b0bbd87c243d020b48aaa6c2f7c15be080b0f769f3e2b29b1ed310db8274c16260c93042f8d4fc3f120bef05d2956629c9b1f290bd4825a49a6a17f30ff98202c122a1715044a83254e66a6fe904f792cd4d76a4c7521c693e34f09a0cb72e465e136100217292e4685f843fc21da90f598576c12160d4b04588a4e29f1b0801064082a043f1e278106078576c17b6090b0f8587eac1336458ca1c6c7fc4165208fb057d95a343c76173b0b4b9c0328b1b1f2904ee85774515e381f06b1835f43e7a0bfd053e95a34165217f10f7499c92ad1b08fb067d82bec2df61e3b069d85cec157616970fcb8359c152e7ff4ae46d6fd4165208fb067d82bec2df61e3b069d85cec157616970fcb8359c152e7ff506b19c0342dde1e33338682f8c6339670dad069b83418de4b0d3586c59bc74994b0d8400827742bb60bdb048587c2c19d6170b22868355416aa6e1504ba514361002176f0b76857c443ee1681063b85ad4179a097504ea82dbadc1b080104ee831643cb20b2f0f179c2d42d095a0d840082774f81a0c590597878bce16a0d84be06c200413ba440d06aa82d5416be6e152778510362cde1eb30bb785bb443ee6a14b806c78cc2f4a17e32e7285ecaffeb15dd0f199b99418660a7d3d9a880849aaa265f0bd956fd62e521f2904ee857743ee217f10ff8820243dd216e93392829f417fa5e75237a87c94165e0b5f04cf82b7cb22a56f506b187b8cdcca1f3d35628dddc3ced56f58f4285734a16946f58600878ccbcea1eb30aed8776c17b6090b058587c2c3f560a5b042d85c2c1756099b39ba9b5d41ac62661373285cec3e2e08c70b63950643c76095504d9858ecb52a16410f868268c1892092305bc87792e6eb1e2f0acf8767cae2a21f70ae6829dadaeb080104ee836143d0a0c5915d787914a96a1f3d056c82df42d02176f0b7685ad4bb495e7584ee87ffc3f460c63053185e7c14fe67150f42831ac14d61f0b0b458226c3c360b2d0b96827541b394c7584ee824f41a7a0d430b5985cdc131e09a3052d8356c1216168b0f058232cdf695fb599e08af72df6b15cd0f66833dc2b7e33c10558832c42e2220d6b5dac30043e521e330fb38239c19ce0ae72daa878ec1a76173b055d823ec1a0e1e8706638799c3e2e0b870fa382c5c150e0cbb0594834a42fe21ff10f7485ba42c826725066e9506412aa0c490fd0857ccbdc21e730f469bf642b721fd906bc552d6100209dd06aa82d5416be6e152ed28317ae16b35cf0f59542d63f56086b048582c2c3c1615db05758e93415be1e772c8a8f5daf66b1e3305328a43419b94b35b66c96852e66b174d219a9bfa2c66b17e30bd950cd6d9b25a151b069c8e416514d358f94878ccc46a1ee9053282ca411f60afb0f1d85cec2d2e0d670bd9938d4dfd15e358afe9b8d619fa1632a71ac797419b97635840085ca43ce2098f0b27820042e520d71060787f14ed516235bb0a97d542f5a6fe927ea97f5410120b291706823ec19f61e3b069d87a9c3ff61dc70bd38785c105a6910afeac57b42dda1e7ea7eac273450221edd04aa8799c3c76169706009c8641652) (ReplayFast.packedGroup 6 0xa5b0b2d8242c161609eb05f59d20aa24727d710b5894cc684262433711c2454441a3a4cbb11c33ac121615db0b378e9344f315a238b3794bf4487622f1063b87fdc13ae1e6f0fb787bbc15de082f06b78353c10b24dc3296196f0ce0b22fa50400827743fd6091b0b4d87cf4156a097504ea877542f9a69c9248156f0e42d627d7129982e8c14b6165b048582c2c13561eab30c15370e100209dd05f98202c749a09ef0eed82f6c123a0d25058587c2c1a36081b04cd87cf417fa0ab504ba827543baa176f0be69240cedba0d212b6e54b0e100274c30b408775412ea09dd055a94bc2e987080104ee85c841a42097504ea85dbcba12161d04f78582c1a4a0ba3052d8242c2d361f3d05fe9db7416265010bda1c2004fa86166f121d89e643eea17750eea8af8afa8717f30ff99f90c2cde080104ee87acc487615db05ed8242c3e160ceb04cd87dd4d5fa1774bf21c57543eea0ceb04858576cd61956438495835ac40dd46438b0e926f414165202b521c57342c626ffcb921c281419c251dcb121c9e6417460a5b0b2d8256c12160b0b0645832ac135609eb0ff58246c19360a2b0b9587aac17d61f1b041d87dacc3067b8304ea92c0c3dea4282bdc1c27742f9a6d830aea91a0c7d821f3d05f287d94d91254d4b6c1c200412ea42830b9087bd4191a490304a082d04181a360127048c812c30708010bf2828548d0609750b909240c12820b41063c51a0e100215d50eea8e1ac7d824903051c8248415f142838400825d4f90a09410b909240ae9071f351fd25520e2b9a32511c975120e13ba22f104708782c1516243b048585a2c180a0c4b0675877ac14b60d9b3181857543e7a08230b5156c0e4f320d1523de52c0e180a27990f9a825d2c60709752e8182772fa07550304ba5740e116a1f3d2bbe832342d45550384ee87cd4156a1ef52bbe87cf2d20708e31d6c5240e10020ae113cd85a02c20722f104708782c2e16797d048587c2c2baa4a7d0625877ac2bd61ef52bbe5280e2c3a41bcb901cf31410f552038600857745802169704cb82e5c3c76173b055d823ec174e161705fd82ca4105e73dd0b04823542daa16bd0f0987ab2dffb1f290b1d824ec16761e3b069d85cec10f60ca70afd8789c3f6209f506288b97cb8795dfd84ea87dd419d61eeb04858322c3c160bcb0ae597bf2d3fb15c90ee49c7f610021729067885bc45e517efd85f182eb2bdfb56fd0ae45bbf61002172904c48d8a2adfb08010b948772415e223d317945abf63baa1f3d0f5a85a02a5fb08010502890ec678278fd13cc9adf43eea17750eea913f619421680bc7ec3254749a15db0bed8242c2d160d4b0675820ac15621775044885c445d41577d8b9487fd4694208e90b4856df63d9a170eb5becd6ec96fb4c3d13d25cdf63d9a16cea9bec3254749a15db05ed8242c3e160d4b0b858cf041961657da6de85c8412e9797d84ee8782c1516090b0b458296c19b60d9b0f69976f43e796e7d921d88bc4df79767d867585bacaf12090b0f858576c3cb67a10a53ec27743bba587d0485833ac14b60cdb04e982d8c12fa16a30fba8288c595e22f0ac3ec782c45e26fbd0b7587bac3e160c8b0f2d87b6cb3b96fbd840087dd42eea1fd51ec659ef6be7a0a32a3dec33ac2dd61eeb048587c2c19161e5b0f6d87b4cb3ba5dbd84ee87ff42d454dbd84009dbb4d5da0cdb0af888f42f37b4e4d3e2e566f6116a2e80b4dec5944c37949bda72696672e37b165128dec21ecc37b16310fd8506f6e7ba0b28bf5ec30042dc276bcb75ecd184146a3ed8bb5ec27842c8156bd8f6694374e97946bd8f6694374d5795abd8ae68e202d57b0c5d0b6e8799c1ace1e3b0b9d85a5c192e6cbd8519942f42c6574bd96c08e2043cce173b0f1d8325c2d2e0a332f9e858caa17b15dd0f198214c14a66b5caf9ec57743c661fe305f1829f43f2617b2a39ec577419ce0c970519858cc14a62f80a99ec2f8c2f65633d84c494d72867b1e3305328a092ba7b0d9b1ed9934f62d16753d854588bc2aa7b1e330f6e8799c12ce1e3b069d85a5c3f2e17b3053282f8ce3ca2660af1ec5b3418ed6e3d8f94878cc3cd21f0905fd82aec172e17b305f187ab2947b1f290afd85e1c3cd21ee50618877e2b87b2a2f0f72879a2987b2fa505e55d0f63c6615fb05fd85cec1576266105cb98cd2907b1ecd05b75c0f612ba0a3114d28d1042f120b290600857342dba383905b38590411760bc10b3d85ec297bb15cd1b375cf763e526ce10404879a287bb1e05063b5f7767102173b36eec2becd9b94ddd84cc82b22ebbb0d6717b6557762b4e1fa70416876b2f3bb15a10f8c567763da609d31a5785dcc2d4551dd84fb97b749dba7edd8b8a96372bdbb16c9058a827229dbb3b9904e55db76aed266dcab6ec2c4c3cd966dd860087ca4e75260e90b9d834a4165215fb040482824f9bb1e690bc485902d9bb0b29040496842e9bb1fff0f36829b43ee6085cbc6ec324cfd5158dd864a8e9342bb6231911ef543765a220ce6b06ecdffc3df540dd8b5985cdc131e32a5174e8bbc2eebb1ee10af085902cebb09dd0f698274c19262d54b5aec29f43bc617b2b9aec27c4795d535d8f7885a02c6bb0999103885722fabb1f292cf08e2042e760b3b06bd82bec2e2e0b29069496844ff3a0c010f94878cc8db25ed104248b23c3f1209190f8485b7417820967069d82d1c84ba09b304b99b9942ea5425da3b085992f8bb1f293cd69e6742e9a38810b9d82cec15f6084706a3834a4eb3a080b2ece98f84873a6f9cbfcec25547e6e282eb7cece1fcbfaa1f290b66833dc2dee0d7706ab876dc3f6e22110f34946649871439d85028e1fc18ed5d9d8f94878647e214d9d866685ddaeb3b0ccd0b6685efc98da1ef6bccec27bcb33b080b260e87f3c2bda551d268e8200413ba4a9d06aa82d5412ea16eb0f858796c17460a052e44835da953b1729278e82c94114a15df264e82814b9121e76a64ec7ca4fe3a1e690f7d857ec3c76173b047d82ca414123081042f8be64436d7f1da3ac85a545f32))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x169b04c58292c3d56096b0b0d85dac3dd60b75344587ae4f1161f3d364582ea41b2217650b6082a541afa0ad90ed2829cc3e596c8b8b94822a42ba22a1f054e85b8c3e59788b84ee8200c5249688b84ee82ad44a161f3d0f528324419b20c78af85c20042e5209dd04379abcc3f5e720b050087bc42faa23d30ee487d342d961ecb04e58572c12160b0b0f858322c2c960bcb065585a6c3f361eab0f2d87bac3ba209b905ba82ad43e7a3807066c87ee43d4617b90fb49682e11e60cf3182682ea2e4170c013d7987a0410a215c104e0877047596080104ee857742d9609cb0ae58242c3e160c8b0f0585a6c2ed61eeb0b40858c43f62087b063d859ec3c760d3b045d87c1c190e0d870fb385a5c148e0b270f63856e42d6a0b7505ea87cf417fa0a7d38f987a542c4a28b6b8f9c78ccede60a950f32877e412aa172318e885ecaede70ca50552831bc10261644bd79c2004a2e60c00b579c5944b1e64e731d6582004180216cb04858782c2d0216310f1087ec42c823301043d563ce13ba15dd0f19879043de217d50ee485b2c2b96090b0645858c42d361eeb0fd882dd410f60c7b0b9a878ec1a7608a70fb385a5c3b8e0b27055a87cf42cfa0a7d069a8c484f32617b2b4b9c200418024e7328b9ceb2c2d96090b0f0585a043c423324a739c30043b823acb0400827742bba16cb0ae58242c19161e0b0b4d87bac2d0216310fd8821ec18f61e3b069d87d9c164e16b530d982dd290e7080104ee85774105e1eef0fd7821bc2ca2271f063885cec10f60c7b059d856ec3ef60ce70f1d834ec4d5e0d8705938207451966333275985a04131216b50ae48572c19161eeb05ba87b54c3670bd50f9e82ff414fa09c30b8653ace180209dd0aee879043de217d50b20877243fa215cb064587bac16ea0ab50f9e859f414fa1f392d5282c8c17f21ee5067282522d16716310fd8829ec2cf6173b045d8599c16ce75530f6e53cce14f6173b0b339edc42f5a0d1cbd99c5a5c7bbe1e3b1aaf52cce3e9a0cb50bba54cce2d0263338f0585c2c12161f0b0b6587f2c94a575338638821c4ca6708311077514ce16de0ccd2efe9284c192a1f15206e544ce103a2e40b099c20042e520c951d268576c17b617db048587c2c2d1616cb0b85820ac3b926ed30ae4548ce103a1edcb119c5ad4e9ba162d05ba570ce2c8233010edd530ce12b20d5905ac858bc145e165124199dd4c3df548338f949a6f410f60c7b0f1d834ec1b0e09870b3c85a5410ca384f0f7c51f4e100217293ce98274c19b609db1eac8242c2d161ef105788782c17961dcb0b4082ea45de2266cbce9c20042e52176304718cc7c63123da9192c8ebc46d526ed38f7882bc45e5176d38fa69534cd8a566d3b77e857228da7163b059d8f4443c76173b043d85fec1a4e0a670f33857ec132e2c0132a99d54aa9a71f4d28185934efea644d3866d8276c7ab2090b0b458782c17961dcb377e8c2a2fea709d30f698324c54523188bba9c78eca3795753a0a99664c13a63e2f0fb187acc683e735385ed85f6c12161f0b0b4585b2c2e16082b34fe5d54e1a3a0c5d056e5954e15ba1f2904ae879a414a21fb1161a82134195a3c8ca0a9c336c13b629cf048585a2c19321e0b0ee58837a8ca70bfb110882aec172e2c00a529cbbc4759572538f94878cc2bf60d671b2082c743eb96c5384e985d8c11c67fd8aa29c576cf42164539e088229a88a715f904ca85fe2b0a77a1135a45a14e3f320d4ea429cf0441b0d705385ed85f6c3e16168b0b85820acd7256f9385589ae4c1961779384cd8366c3e16168b0fe582a2cd72708010b9487c4416222756b1c9c20042e52099b06cd87c2c2d161fcb05459964e17523c410b405e64e2b86170cacc9c5a6c13360d9b048587c2c2d1616cb0fe582a2cd3f96e938558832c43e220b11106b59a4e2bba1e330ff182f8c6a396a938f19858cc14660be3148658a4e2bba1f17044b878ec1a761ea70fb385e9c105a0a7d0ff19624e146a1eacb449c5c34c1260d271e628b002c1271edd105085c32fe2708010ee485724e3fa1f211b6782f2ace273005056451c4e2e5208e906b4834b2d627775d060052c4e2e520bcb0be58242c16160d4b0b658792c19624e130ae45544e113a1ff4b289c20042e520cb1055885c4411222756b889c7ffc165e0b5f25098277afc27096f0fe79d84adc273cbd05585384e17d20bd0bb09d284cdfd156139f548296acc277ebd2309c2cec2e765abcad09c23ec17f64a02a509da28c3ff208050602828143e2a08950ff2858541a2a39d10bfb87fdc2cde09d70f3787dbc3dde0aef0417835bc3f5e086f042c99e8c3cc25d63052a87a54ebc60d4f06928789413de0c6f23de9520c1002161d0bb782754caf975e384ee878ccc20622f122418238413de1e0b068585c2c15166a150b128242c16161f0b0b458d9bc2c620a6f0625877ac147615eb05ed8366c10e21ef5043d831ec3c760d3b0be38289c114e1f670fcb827d45cbe17b30fd987accbec61f3d0aea95df2bec70c010aee82ff413261fc3053e82bcc3d861de305ce8997cf692164d15b48207418c21db4aeb1de98cc20622f10470827bc3c16170b05459a8542c16090b0f8585a2cd4860c4b0675877ac2bd60d9b101f828742ede09d53e815e98e13ba0d4f343195e8c13de47bd232185dbc13aa0975055a87cf42d36099b048587c2c19b60bdb10675a18e2baa57a30400827bc8f7a464304ba85dbc2e42690305a09240aaf471f532a9159e8ebd46167d0aea87dd419d61eeb2d818242c191609ef0f0582f2c2b96160b2151857243b925dfd38fe85dbc18de0a1d04928304c4cc2173b350a8e202bd474ca3067587bacb606090b0645827bc3c160bcb0ae58582c854652a38ae49bbf43b9142a386a783494aa466a433f5e5328e100209dd0fba85dd43baa0ab51b2187cf2d14717f704009ed0c3cc276232d118575412ea1721040087fdc2cde09d70f3787dbca5fa243b063b88bc42d02085904a082d04a246652304059b88caa476a152a305948e1746) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc170bd382eec2cf65a7b3f3d879bc84f57e7b86008577411aa0ad50b6a85cfc2d7a1ead05f189632b4f70c010f94830441422178105f085ec284f70c010aee878cc90f61fbd04618330c1766178f0b20820c48d761e4ca43dc30043e521e3304519aeec163a1f1d054782abc3b6616410418825342c9a15b50f915aeee3fee73baa5ddd70ac42d573bb850e8b6043cce0d6705b3878ec2e7608bb0b1d87bec114e0c17064b859ec8bc2082f38ddc30043e5256bd0b20820c4e57646bb06a6825743cba553d0f3451aee18020c610bd08ada495770a510bd85caee2bba1e3304518340c833673a8ae5dd934c13dd6cbbbd1d836542c160c0b0505998ec2bea48bb326985f7a91770c010f94878cc8e767b3b0608828442cd208b70f5b87ec4e40617b2a39dd934c2d7d7b3bad1d92cecc9a608fea59dd4cecc9a61e4ea99dd934c18021f290f1985ebc2ffe5a2b0bd985a5c3d2e099705cb878ec1a76173b055d821ec3c0e0b3b05fd8590410621da10fd8829444d69663bbdad9934c2f7d7a3b85779a8eab47764d30eff5a8ee18021f293eed8290418220a110f08829a42cd21eb70fd8821ec18f6167b0f1d834ec117608a70b4b8771c164e0b673bed857d4afb664d30adb5df6ef6b61636abedc57d43c661edd050e824dcb8561dd7172f85ecc161a73eb04865f76e85b62ef105e58242c19b6475b0afa9f72c3cde1ff724ed5a76e54521f3ca4edc35bcc3b67f5304f75876e2bba1e330fb791b6c2cc61e63055e856f4dd36167ea36dc20bcb5b57adb860982912b5b7176f356dc28748ee22d8129f595facf2d542dbbeb587fdc18021f290f1995d6c163a1f1d0557878fc15ba1e6705b3878ec1176163b0453859ec2c820831043885e842c99575b8f3796d6c8eb70b6f3dadc3334fc255b5b8600857742bea539b046a82b542daa0cbf0b5e9d56c8d5616bebaadc228cacb60a3f050e8b604710209670b9d834ec3f4e0b270bf387ab4121a1e0d05f19d96e2ca21dc2ab2dc27743de217d523c5877241a3e16cb0f658272c2b961631048582c2c3e160c8b0b2582f2c2d361f9b04c58796c3dd61dd105ba82ad43e7a754b11f097e6e3f620c7b069d82c9c1219579b8f6e8e204c8a649ab0b9d859343ef6095d10ee54e6e18025e9b0ed787e049b364bcb04575366e3e527e9b050e87b747102221105b385cec11760bbb0b3d82f845d31419b8b7987c8afd3746ab0bd757a6e3dde6a9ab74dc228c143a1edd06b385cec3bce0c970b2187f4ad537711b05bc858c4d93678eb2e4d904acaad55c9bb61585dbad9370c013a998dfbc97ba271f043d831ec3dba173b0f1d834ec16760d7b05e38599c19ce1efb064387fec3f2e1641248d9d54cb6371f290aee878cc15ba095d0f2e879a42f660a51161a829942e1217e314da8994414fa0d350adc984aa92370c2d22755c46e3e521e33280d9d4cc6fde4bdd043d831ec3dba1e3b069d87bec3ff6481b061682874aad60add13a2825743cba1e690bd9825a414a22c353cc487dc42b861dc9104d8587a9037086f2e1585dbaa0374feb2ff585c7cd856412aaff5c30b4a7d6556aa7f5d9fac4e8a09eeabf5defac180167ebae1594fac2edd7beb8418828c42c823b252fe55cfae2d860d34a9f5c30043e5215dd0451828747a2250dd0f6e88844c8a616410f3382d9c10621da10bd0878ec11760c170b3d87ec414a21e6915b4825743d2a15e506a69d2f41a061f22a575c7ca43dba23990f3382d9c3c7608bb0f7d859ec10e20c710be88a82289d70a1d2ab55e3ae18021f290616955ac143a3d11242987b742c821e6705b382e842b421e3b045d87bec190e167b0fd88594414a2536b8adc879a43dca1ef8beb5c20043e9a4edd3b3e8c4bc3ee9556bb3559d9ac13dd456b8528945aaf2d70c010f33926ac3c761da112e0545ae18021f2904ae87974c0d61e6905d08dda2ecd70c0123698590417421da10ad085dbc10de1f2924d582b7412ba1e5d303587ec410f60c7b0f1d834ec3df616970ffd879a4586a1f711eac9fd4ac0d71f290aee878cc2ca20a510f3487bec13f615fb0efd82fec3c760d3b0b9d822ec15760d2705c38339c2d0e0b970adc85ecc2bf21f8d0591829f4146a69ab8b618783293571f290f3382d9c3c7608bb0f7d859ec3f620a510f3487b9456d166aba5ee9f2aa8d577f53066d8276c7ab2090b0b458782c17961dcb33695f2ae180237ef3a9987b7410f60c7b0f1d834ec2c761efb064387d9c3ff6164104189ccac3e521e33056e825743cba1e690bd9825a43f66215f151487f545bb1732b8f94857743c661e7f0b4f82b7412ba1e5d0f3485ecc14a22c353cc4832b42b8616c30adc829f4c2571f392615504ae185a23d3066691f4c2d7e17df0bdf85ebcf8564f333a99568ae3c66160b06058282c2f5e17ff1b3785ecaf8576c2b04f7570aefb96478ab615c582cd2954c2b852887ec410f60c7b0b3d878ec1a7608bb06c382c9c16ce15f91e4687e3415b95fcb8f94858ec16761e3b0b9d821ec1a4e1e670afd9af2ec6961e68a5e5c200414021ef10bea9272cfb971699177882f2c3f96090b0f8585b2c19d60a1b0b8d85c2cd89549cb8ee488f4c8f1616cb0f658272c2b961f4d048582c2c3e160c8b0b2582f2c2d361f9b04c58796c3dd61dd105ba8300413ba15dd055a87cf42cfa754b36a5859042c760b3b065d878ec2e760abb043d8571c1a4e1e67054382b9c1a6a634b29a58287c2bde15b9053e82c8c9479534b8b2889182c6970a511e4687ec4109a0adcb6a5c3004986615dcbaa5c5ca419b238070b6087a8c19225a0ab4a5c20bc1002744b064c85a645de20bcb0be587f2c12160b0b0f8585b2c19d60a1b0b8d8346c1536170b362585a0496662f510fa4988cad8971ef116b982722e8971eef2f8591e2c88970801146598ccc2d0209890b5a85724139615cb0f858322c3cb61eeb05ba95e2e17aa678b9f6087a8a8f1708010b948277414021ef10bea8772471b216cb0f658272c2b96090b058587c2c1916164b05e5832ac1356) (ReplayFast.packedGroup 6 0x59d784ee87b4c13a60ae30bb1898341526089319fb57b5e3e9e564305ef858741216080b056f85a6c6dde675cb56bc5d242cde1fcf06779835ac5af080b206e8ca9414b6165b0f2d8242c16161f0b0f0585d6c139616db11788d29413a550d7ab098268ac1af1ed7278b5035e2f6630bd0f3985b0c2fb21644bbabc26c414620831196b51d5e3f4a7ce4bdabc7ca42c6247973aab878ec2c761efb3a8b82b74df2e095d15049a2caeaaf0c010f94821ec1a4e17970fd88214414a2165127c382e84b4ae1e9706cb82e5c1a7608bb055d82e1c2d0e0bfb29b55695e3e5215dd0f1982b743cba095d0bd9879a413f615fb0efd834ec2e7608bb05c38339c2d0e15b90afc87be43f1a0b230b4a829f450e269aab7cbc7bec190e0d870fb385a5ce72d479785b39e5ac117608510b3d87ec2e72f1f29056e825743cd20a510fd8831ec14f60d3b0b9d87fec3b8e0b270fcb8325c8d2d4997860087ca4146208313299879a42c8271fb04f4830846c120adcb34bc58c48d2f0c010f94857743c660add0f2e825742f661e6905328294413d27447053e82c8cb12e170d0610834d2b12f15dd0f19879cc2b8615b93623877e43e061e830f4a820ca9e2f16ef238b5dc5e101678d51ad49134a8e2f46e7380b5ec5e14ce16670f1d85cec14f653178438831c410a20a512e8bc3004417e1f28a68bc299413d175178b189a45c3f62085122b59e5ac15b96917860087ca42bba1e33043d831ec2cf61e3b069d822ec3df61f670b4b87fec164e1f9705b382b7412ba1e5d0f3485ecc14ca0a51161a9d11c12120aad053e859044ca20b230f9c9b11a902f65e732695c05ebbce0b61047085fdc12de08010b408782c2e160a8b048587c2c2d160cdb05ed8366c749a09ef04ee8f6a4d3b609d2aef3d979c2fee096f04f78202cc9a565e78afa9ed6a8bcf08010b9482774150216710f388593cfdba5edd0b658772c535e090b0b4585a6c13b638b0a373c7d4c143a081d0bfb825bcb04e1e613eb390b9e2e5222f105b0823843c160d0b0b8582a2c42d627d70bb78242c16161f0b0b45894e41ad60a1b052d8792c2b561fcb055582f6c1b361f4d17788e93486ce0ba90ae882bc49acd43678bb28b9aafacf1e6f0ffb835bcfccd4d67929c831d4e2ce1f650f5982a743e5a1ea30b718fb02e2cf0a950f52856943d722c36bf33c7dbcecce6e6785b79399e199a4a12bb33c8bc416c208e10f058342c2e16090b058587c2c2d960d6b052d8792c3f960bdb17788e934b94e7867379385dbaf0cf082f0600857743c6653a70fa18330c197a7533043d831ec3c760d3b0b1d8771c164e4ba70f40834d43c194ba786008d2dc2c8153a79bf792f74ea66087b063d829ec2cf61e3b069d85cec1176163b05bd87bec190e0d870fc38791c2e8e17c7045387d9c2cae097b0ffd8771c164e1f97064b87b1cc54e20ef0f779b29ac54f08310bb79589cc14d5ca78fa69614ad94f0c010b209929c2c625b06b253d6c1c16f277070ee8879943dca24171fcf8c132c14f0c010f4087bbcce4e6f2784928589418de735d053759c9e3e525b1b04379e49cc64e095535039c7ec7d3163278b9487ca42d2a0ae50f34825a4175209e90b4487dc43d9179278b9487ca414de0d8904b287b24152a0af1065282ea412aa15e92303879a2ac4f1f29052885944ca660871043d878ec3df61e690af489f0415e21ec904448362445d222990f32877bc3d4a0a94ac13c30043e521e330f379a71c163a1f1d054782abc3c7e1fbf056e984ccc6667c4735238799c12ce3b7d0f1d834ec199a163b0593826fcc58e50c70f1085ad42c820b75042887b54121969c78aee878ccd68e17bd0fde8230c19860ac30bc7831fcc66676fb34239f11cd48e61331dbe833343b7e42c73163d2eecc68d42c784ee9431c131216b505ba82f543e7a48c70ba8858c413420a39064f5231efe8e678b064f5431e100216810f209e8eafe8f0c010f1085ad416ea1ed52fcd8214414a216411db4928f2d68f61fb31a387bbc1ade5a46b1a3c5dbcc2660801319985a041312216b13eb8a594f88e7147048582f2c5de2444ab8a3c312c2d960b2b0b55833acbdba15c9252982bc413e21e150fe587a44ff0d5a478ffb97e1ad48f0ceb0f758242c19160bcb0ae59294af88f24cb2e9e5711e1a760896b623c321c1b0e44d4ba23ca1c42d86170cb223c7d34ecfa4b32bc23c5ecc13063120b423c362c1716090b058585b2c2f964a52bfc3c7c2c62155f87841799e1cef0d4f87999283002ef0f45333dad87afacf0f15f5060087ca42bba1e330bb7984ccf85675331bf792f7410f60c7b053d859ec3c760d3b0b9d822ec2c760b7b0f7d87c1c190e0d870fc38791c2e8e17c7045387d9c2dce165704bd87fec3b8e0b270fcb8325c3d8e720723838590441de5b070b189dc1c2d2a0ce50f729b4043cd22c3506108efa43ce616c30ae1829f42b724c2b1c1f9cbeaee0f6a070f248257442614707840087884a6655b07860087a0410a24e073e839a81c436a1e48be83c30043e5215dd0f1982b942dca1e690f2485ecc586a1e09061085c1477d21e730b61829f42ca64ee504195381e3e520d493503897fc8c0f1f290bd48a5543bc96a0784aa9c7ec56d172078400830042bba1e330f4a82e542c4a0bd30ee985f4cd7f663330b40878842c8220ef06a4832e456d209e9056e830843cba3c8d1df485ecc3f1a0b8d0b618360c14f96bfb8600858c4c7f65b1b0b2058fee18021e330f40821441a922b6904f482b7418421e5d1e4685ecc3f1a265115c75c7ee3e521ee9161a587ee10020a010f209d3eabdf7165516009c80c3f6176fb852d8796c12161f0b05e58272c94a56afb869a87bf4161972fb8f41820caa5f70a51127058bee2d36099b048587c2c2d961fcb1e2c5d3ee176a6f7b064a8e9342bb60bdb0bed8242c3e16168b0b6585c2c105652a2afbdc58c4af356f7bb65d85954132a08550f02824148eb615f52e5d92eec2ede0a1d0f6e8799c12ce0d6705b3878ec1a76173b045d858ec114e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x751f8f19927bc3bee1e0f05878363c109e164f0bd985a5c132e0b970f1d85cec1576087b0bfd82cec17f675333f5e827dc62b245e7040787c3c2c625efb3af7915acbfdd6c1f8f3382d9c3c7608bb0b1d859ece3dd781f8b4b82e5c3c760abb043d82fecc61d601f845182434ecb61e0caff7c30043e521e330bd985a5c3d2e0b970f1d834ec157617fb0f0382fecebde4f87041887684bdf61f1915045d7be18021f29042882704bdf609e915005a7be101209e8a4f7c79bca3dd71efa95b83002a3df0d6f04179ebbc9dde09ef32698353a9ddf1e333f5e82cec3dde0aef1aa65ebbe15de4bdd3577c7bbc58014aef8b1897beae5df596f0f309e5bc3cde0c010aee9b9bc15de17f7041787bbc7a2238810b9d8325c3dba4653322991dc43cce096705b3826542f2a08550f02824143c760d3b045d9f1bc182e1ffb0bf3859ec1a9e22f10b8587c2c17b63a4d2e9b827bc885e42e6bcb7dab5c82ed596fb02785fdc88de1e6f2308830042bba243733379b9be19aa0ad50b9f832fcd89d666f84179783c2f2a08553137949bc15de7c6ea937d17842ffd626f864b85cec4e017c6f8f948f4448ca62c513f5e82944e07a1e68a237c79bcd49e438f3e9783254749a15db05ed85f6c12161f0b0b458332c2d96170b041582bbcc15e4baf29d7827ba975f0d4f309985dbaa75f0c2d16c08799c12ce0d6705b3878ec1a76173b045d858ec3df608a70fb38305c2d2e1ffb059385e9c2fce0c970b3d9f2bc179e52af05bc9cabc132a1795042a82414c25d72afb6a791dc2a55f174f10f59ba3c4d5d7caf840087ca4c3f615c90ee49c7f42d02088905f887a2412d21e6915b482b9414dd60af86008577412b217590ed78253c2f5e38813099857243b9271fd0b9d822bc3ee2092f0b2382494f5b57d2faf67826542f2a08550f0282414105e5e2f06a75e4be2b6260933497c30042bba1dc12f1a834d2c25f71bb221782144b39d5e2fb0fd82bbccf9e634716c08799c12ce0d6705b3878ec1a76173b045d858ec3df608a7060b87fec2fce0c970b3d827bc885f45e13be79c6ec10a20c010f9485ec4146208310f348590413d20c2134495df3e40422e51133059f3e2b62634716c08799c12ce0d6705b3878ec1a76173b045d858ec3df608a7060b85f9c192e167b04f79673e180245e138dd87704138260931f6c880845ca15ecf857783004f99e1daf06c087e04710246530f6e85cec16ce0bbb045d859ec17c2630ebe67c57743c66477138678598c3cc60abd0ade82f3c2ffe6e9b3e15859fae19f3881286e9194c3dba173b0f338259c16ce6e8f0fd3878ec1a7608bb0b4b87fec164e17e70b3d8353c13de6d4f3e1585dbada9f0c010f9485774114653eb0428858d4138260930fd8824347db27efd0b7e828c4109a0c4d2f9e8b4bc3b861e690b4a97412f49f0801262782772d49f0c010aee8335415aa173f065f82b3cd5ae6c4fa97d9e13a989f1f4d3b3e9911cdcfa59bd0bba5e13e3e5246533229879a41462095d0b265813e180215dd0405974dcad1e4e8f21c79f63c19aa0ad5058785cfc197e084105678b2343c0a5f7aa1c7dab5c1a9d7d8fa6c7877dcc9a6094ea6c7d163c2fee216b1e128353a8b1f518f23b85e63e3cce0b670f1d822ec2cf65316a8c7c7b742fee0d4f1e12821bcdd1f163123cb53a3e3c1e64d3046755a3e2e921e6f05779823af51f1edd0f338259c1ace0b670f1d834ec2e7608bb0b1d87bec164e0afb0b3d9faf43c1a0b0d2501858d414a208552e8b821c2c11f610f0b0e87b743cce096706b3878ec1a76173b0b1d87bec164e17a70bf382becea1e430eb187cba643e51430f84179faf4940608550f7792baaea1f0c010aee8235415aa16d50b5e87834121a1ead0b288b942c21f460f33fb835bcdc1d5e0fbf5e91dc2dc1f082f3db89d83efd7a1eef1e885983e2fb20844a307c5fdc100209dd10b589f5c2ede77b7066d82b6c3db6090b05858322c2d36179b05cd87bacffee1f3d1f608324c156a090305ba828e477f97ff784008238c17aa177d05ba8336457c567f7bdfb91fde3dae475abdfbc20bcc7ed5bf78aee9abec12194bf78aee82944d5f63c8cb1fbc7bbc1a9e0d6f2efbc30043e5215dd0f199bddcea6637ef25ee821ec18f6167b0f1d834ec1176163b04dd87bec2e8e1f670ffd82c9c3f2e1ec7056e96edc3cba095d053e85ecc3cd20a6505288b0d42f920a290bf88cbbc12aa1641192787792b1ef15dd0f1982b74b76e1e5d053e85ecc17fa1fb31bd25bdde3e527ebd0614858ec16761e3b0b9d821ec2ff61e670afd8265cbaee0a310b589aa22baef1f290fd8829444bfd7577860093e1c106217a10fd8821ec3c7608a70b4b8a42aa2ef164f048e827da82ef1e610f6b8d7acbdae48cd333b82bbc80ed6677840085ca413ba16710f38835c43d52164f04fb858743e1e76d33bdb8336c15b6090b05858246c1936169b0b0d9e374e9ba1f3d0fda8f29280ef082f0f77835bc3cde1ff73ddb5dede13a61ed333ae85d8cf5d97bb7b6db827bab76f1f290f1982b743cba095d0bd9879a414a271fb3a235b6de1a9e161d0bb79db4c100242b7047182f54ba6e09d3066d8242c3b56166b0fb7932dc42d627d706a78fc9475b2260d068282d042d26096518ad83512a56f08711567831c2856f1f6f265b885acdbae0d4ea65bc7c346fde4bdd06a785874d86e167d3733857742bea7533043d831ec3c760d3b0f7d87d9c3ff60a7d249b85dbc11c609d3066d85b6c12161f0b0aed8796c6aaa3370ae9bc782c1516090b0b458296c19b60d9b0f698274c765e35c8a49bc7ca43ffe176f05ea8238c13a60adb05858586c3e36086f059182b7469be095d0fd9879a412d20a5106ce8b0d43ee21f2cae1bda45ceaa56c378b0e9775cc06e090b05ad8336c13a659d70f199dbb415ba2a210af1580de100209dd0f9585a6c2f3615db0f9e8d554ffb2331f0f5990f5c10ea171305b28240c16421e38a1ebccc7c7f3e5b04aeebc5dbcdbaf59d7066d85b6c12161f0b0b4d8796ccf15) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e810616b990414a217b1043d831ec3c760d3b045385a5c3b8e0b2725fb82e345215e4c186008577418a616535ba0a7d0412ba34ab492087a05cc820a510bd8821ec18f61e3b069d87bec3ece16970ffd82c9c3f2e4fdecfa0c57743c66f8410bd9a2604db520adcdba0c287445420c1331498e2047a22465332298799c16ce6ebd0b9d878ec11760d09060b859ece375d341c1a085dbc143a0c1338508e20306830c010aee878cc185ab24104ae87974695692410f40b990412d20a510bd8821ec18f61e3b069d826ec3df608a70fb385a5c3ff61dc7059387e5cb76e17b3161a92fdc14fa1fb30fb882e344b6a35bd0444b2e04bdba090b04e58576c3e163e211f78799063e521e330f3487bec17f61e3b055d879ec1a0e0c470bcb82e5c161240d6d920e710415ba92418f948799c16ce1e3b045d87bec2cf64abb0f346710618021f290bd482b743cce0b670f1d822ec2c762b690b3d85924444a17b0fc20ca3bc2d2db84194778b4bbb0831f290f30856c532020a1d0bb7bce042e7615fb040382a9c1ace099712ff830042e521e3304b4827a415ba1f7104e0879746b7a4f870bd985e843f66cb81048582f2c2bb60ba91f1085a24fa7e1ea2e5c0c296caf166d3ef9c0c30042bba1e33045182eec3ef608870b238351c104e0ce7064ba32052d02095d58c08574c18a61653053ea26042f661e97069d8781c194e0a170f8c87c8c3b42378b06a66260615ba3fdf14da6c606180215dd0f19be4049f0e09c10ae0859148eae0813053e82b743cce1e3b045385a5c2cae34710bd965a0618021f290aee878cc3cd209fb05fd834ec15760ca705cba0a05f2024f870f24827042b821ec523ab9e11c157182818aee878cc2ba60c530b29890642f6616c3053e6320610020c010f94827742bba17a904b4a7c043c7617fb04f487dc4138235bd05f087885f2021653053e859f43e7a3ec1055ab7c042faa168115788782bbe0335250f5167c062bba1e330b4bbb40416260c530b2985ecc14fa1fb30b3e8a6d42d863b590fcb8315c14ae0d3b045d82aec12ce1f27050382b742e1a09e905ce87b543ee26d3f04858576c187623a8f680c30043c66f90127c387924138215c10f6291d5c157217b30f2e88333f2030c010ed082e843d8999019c408f4448ca664530f6e85cec3cce096705b382f1c192e1e3b069d822ec182e1ffb0bf3859ecc13dae018aee820744e021e53062e91af4c8a6173b39d48340c2e060d4cfd00d3ffc13ae38811e88943742e760bc70fd38325c8ca61edd0f338259c16ce1e3b069d822ec190e16970ffd8261c164e17e70b3d98c3d000209ef041787ca4dd1e0a6f06379cabcd25ed0010f34829442f4a1fb10b86827a4f98277cee800c2b941462095d14889fc7c3f61800186008577419aa0ad5362753ffe1ade47ff0417859bcebfd47ff860087ca418220a110f08826042b6e1fb1050e831ec1a761dc7059396fdaebff17f738ff829bc18de09ef0f3082874103a493eb8ffc300414de0c6f04f782874103a176f249f9ed5c10de777f0ed093e1c10a209c10ae09b3fc3d2e6e7f069d828c42ef61e48b67fc7ca43c664dbf21df91d5c2f661e5d247f85ea49f7d48ff923085cec3ef61e49051887ec42cf608bb05b382b72eeff1f292d3f8214414a216510b589b9fc92fe16950b7282b947d8a1e690bf187bec48321e3b0b61879ec1a0e0c470bec82c24877d497f8f198ada43c760cc70f33825546e1a0adcb73fc5a5c172e1e3b055d821ec3cce0bfb2ebb569fe18021f293d5f9a6fc3f6215a1051893e1c3b8215c1243f85a5c172e1e3b055d8349c3cce0bfb35e5521fe3c664dbf21df91d5c2f661e5d06299defc9f7f17a5105e5defe3e5224610f3485cec13f6088706a3834ec3d8a1e5712a882ae2877f1e330b4a85b94c66a1644a6dfc291c2c8e0d3b0b9d8259c100e2c3512305a6fe3e52087b063d859ec3c760d3b045d87bec2d2e1ffb0f6382d9cd40e2c3515805eafe180217290f1987dc413824f87041882e843f62087b063d859ec3c760d3b045d87bec3c8e1f670b4b825ec3ff60b270fcb87b1c16ce0b091886825a42dca58f70bd982f543f666d3f048582f2c2bb60ba93abb85a24fa7f1e5b11a897b72da7f1fff0b65833ac1436171b0b6482dd41b3a086d0696524fe180215dd3cc79d4ccf03e087b063d829ec2cf61e3b069d85cec1176163b04dd82dec3df60c8706c387e1c3c8e174705138229c3ece1ffb05838261c148e1dc7059387e5c192e1ec724cb99a5cb60e16413bef896d49fbf5bb7053e5df7e3e521e330b24879a414a22c350bd282b74b76e09550f2e85d142f6641c10bf19983a9bbf5df71e889783aabbf1ed73cef5977e2caa781f16005e77e13ae1ff738ef5a77e1a4a0928a4efcd834125171df860085774e13e1ff90402830143e2a0895356f8235415aa0d1f11f0858c4bf356adf841799a7c15de445f232f879bc180217f70437859bc3dde1faf0b2892bbcdebe09ef38af8790413c20d4f34b985dbc143a6e8f0f6e5bd7e1802495f04f0857041a9e5753063782e94c37a1e33043d831ec2cf61e3b069d822ec2d2e09870f63835e42b8617b304f2825546dae232ea4afc3004e2bf71bd0f1d858ecfd7a16410fe887ec42cf608bb05b39ed5c3db9465f8f3787bbcf666798f16009967c3ea654610bfb859bc3f5e17490b28887bc143a48730bb75117e3cc24d9f0b0587bbc3cde7b333cc7821bc3f5e271f0b2885cec18e221ef05e38339c192e087b063d828743c760d3b0f7d8321c1b0e1ffb059387e5ccd2d4d9fb60f87bbc3cde659fbd8b9ecccea662c010f6e821ec18f65df70f1d834ec2c761efb0ffd82c9c932e5c37043759a7e3e521e33058e87c7416fe1f7f0f8f8207c2ca215dd0b1887ec410f60c7b0f1d834ec114e1f67059382534161a0b231a5f5c27e3ede166f238f5827ec25e77cf3c975fc7e10a24f86af8fc577414ba085305b6828cc2e0673a8a38fdcbbc17e60d950fca859542c160c0b05059d47c3cc21e6f3c0f82bbcd5dd) (ReplayFast.packedGroup 6 0x15ed0eff7ec463fda8e20dd88c359ca465db118aee878cc114615a706338779c192e0a33047e8590c137a17030476833b43f9a0a5d05f18a0933a230d572f0ab60435a230c010f9485fc417823890da88c30043e52163b0f7d9f3734a23e6e1121d8cf030a2317b70ff687bdb7223174d6888859545802160b0b66a80443fda0bed7e08744462d9a0ccd6f0882155fc2281118ef6a0843fc230b6f26ef831dbbc231ded7b0887d4d6422179565088353bec230c775b08fe8441a9dd6118af68593b2c2315ed05ef798463f9627a548b0718462e760d6716c07e8468ee208550ae696af42e766ddd2fea72846fbba43153e379785364238211710883495d821e211bcdeb988584237ddd2f0a608468ee217b6fe08c5b3497baf410ee08c7ca42bf64090f608d1dc43dedac11e170890ec40e2ede0fa08c7ddc2f6ed411852a8b0042d2e099705cb878ec2e760abb2d0976047d7c20bf30b2a8b004132e173b059db00442d9ae010c808e788473a1e011cf10831db40235a2b0f7b700462dde17f76ff07ff8613329fe105d177f8619deafe0cff0c209440e2fea0d7f0edf84140a0bb547108e7436fc3dbe173f0a5f873c420b76f3f0c20bd77c2fbe13589831dbf7c38e21063b6ef8697ba0c76edf0c59bcbe92cce0f5f0ff885ecc217490b77978f41ade082f5970a2b842d660cf70502bed83fbc31e3b0bdd6f78763c2c2e16cd0bb7861002b9210658833442da2a9e104858296c3b467a110eed85f6c1616168b121d8792c105696e0d4f0c20043c16164b05e5a5b8363c308010ff983254749a64c55c908576c3bb617db048582c2c2d160d4b0f25820ac19620cd10b68a5b875e421680f370c90ed95c20c951d268576c2fb6090b0b458352c10566512e570d2df51b418ae185da9979c9079b2e19ce8bfd843cc280e14e70831db85c30d4b04658242c2d160d5b6750673862fee166f6470b3386797aada16a7089e9531c1d4e185e587f2c1056090b0f8585a2c14b6099b0bed88b4b31c327990fbabc5842ee9c8e1864a8e9342bb60bdb048587c2c1a960ceb0b85b428301c316b37db07fd87cec209c5042a834943c4a0cef7bb08202d7c41f7618bfb827bc18de166f3e8e79d862cde8760d3b0df5742d2a202ec3b0ef585f6c309dd06a18263c19ee09a3052d8796c1ab6240f048587c2c2d161f6105e585bac11965a290fba6f5862fee7ddd063b85dbc55ee21f71d366358610166330fab0da4bcc12677cf0ae18c2dbcac315a51ae86958611ca1f9d050c615862f661e5d0b9182933b2c31f89057282313d2c309510432827a392c31faf0b02821bbe2c308010558bfc841961916184008252c2e961fcb062d8796c196236c104d1929a4124616812fdaabc83ecc3bc6104e285bbc73a25e3d04eebc9841a86098f067b8273c1346e46104cc8296c7d52fea0f930c59bc2fee0c7706a782664b86293a11038886747499bc61e35085d3560c217f77230ad1843cee0ce10fa76d187b0c216f706708773bc8c309dd06a1833dc139e0a05286b881c3b0c3c8610502ac68550c3243b1038721862f6e39d1121d88bc360c3a061050285bdc19eec5a0d030c20042e52afa10b38879c42b52098f0fc7947735f43d7a10b77a8e831f4317c53f8992c4cd3f9d7a184ee8350c2d660cf704e78268c13320a5b06ad8242c2d161e0b05e58232dfd4217152d148de6327433a4d1e94bec834743a5a1058a85c55634217c566d0827343d9ab6a0d6d0cbe943c15cda1c150b16831b43243b72d08242c1a964c3d32897968617968720d2d0ee6858b4309cd0f669979c2eedb9a1f0d0ac683b34327a505e5820ac1216168b052d85f6c9fa1b1a1b9be87b34139a4e66f0d0c26643d9a09cd5b50b5a83fd431e5b06ad87c2c2d1609cb0465a3a839d4354530ed163a862b9286a10ee46da86e22608deeb50fec84121615db1d26970c38d43166f4d5061a8610020ab1065887d0460099aa18bfbaaa83d54316cd39216aa8711420d15058a85c541a9e17c54f9085bbc18ee0cef4150c20042e5216cd35be8a744797a4edd132182ac411523c4106b49e93cc3521f210b4082f44f22a0d0adc50c5cec192e163305198204c2fc6331cc450c5bbc19dedf2106a774286100216cd29be82ac43eea17757f90c230489f9bf2193d29944bbe43ef214f90c338418edef219ce8a5c835e43172905d48344478821731046682f432e430c7704ccba48453a2e320c390cf2f4ca25fb21840085ca41a9616cb0558832c43b9215c906b487d043e420be913e078c8610de16cd2e188e9342bb6c1210485831bc1a96d5210558832c4174a70530fd775486405e096913217948614b60d5b048585a2c11966e92dc90c23343da22ad106587a487c24229d10437858142d9a26430fd787c44dc25e121e0908e9350241c121b9a98576b024316cd2e187f88616629e20df10dff841a9dde21c92087b733c430bb50b77a38835c430bcd1c40738862f421640c710c33bcdfd2b621842c85735144247f6f310c7ca4123a4e4d2cf88b83471027d5d0b9d87864167660dd0f34628862bea55df04e283454162a17150bf287b5c3fee1e6f057787bbd1042160b06058282c1ade0c010f94878cc3ede17b304cb85cec16769821060882844bdf59821b2efb2084c961a82184128353b9043082f3f5e620863edebdc104ebaef043ea61fc505e2835bd9f82082f7be08e2042e760c6f1a809a3339f83082f3b07bdf07f7827ebd0fe4830a42c760b3b0f1d85ced6781fbc18f868c1bb7783082f04f7824747a2280013f5e931b42f2a7c6ed9e0c5fec3cce099737bb82654136215b1161a8fad37b83cdc106a7777066fde4771289982874927dcdc18412877142f8afa0104ca85e543c0a090510b5831bc2fee082f0b37835bc14de09ef04eb878cceeaeae016c20b9305a68222f106648782c1a16170b04458930412160b0b0f858322c10ea0a5b068d82f6c1836cac16d60826cd708217c30f5176b063c66f8410bd987ecc66e1cac1860082e7412ba1e5d05368d2ac2f9a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4b0fe582a2c4f4a33c10558832c4ef26c9610fd7920f4d42217a9259a7b3c65ba25fd56c08733c62d36099b048587c2c1a961fcb13d2be74349e308010b9487ffc2ce21e7106b8832a43d521f0f270a9d3742f6a2e72d878c7b5da1e31e6f0577b9dc5a8221fcf47b883494fbba15cd0b77abdc3dee31e0b73086bdc619de166f5bb863dc65ba2f771ef88b60436ee317f7063ba5dc74062483cf3b8c5eb504e1a7718b058349418021f290aee878cd42e2b9713aee85cec16761fa7064b91cf418ba8f310bd982f8c19ba26610f338259c19fa1e3b069d9fbf43df616070fcb820241412616938f2879a55c6216953cee6e5c63c667ebd0b1d82cec7a221e3b0b9d876c42ff615fb04cba7c442f65a1718f19826cc10a60a5d4f389a994fd799e719787830043e5215dd06338325c8e7a5f1f39d4830cc1a0617030456833b419ba08490ed08799c12ceae310f1d834ec3d821efb169787fec3cd2169504f4609c63f9ed471052a83495eba2847152388b745b02280914b08a68c3a8e3166f067785bbd70e1a47185ffbb245546184718affb62455461b871c8388582c18160a0b16008265c2e760b3b3f5ea5f4534619071fae8af0c53462b7316bd8830058262370f05e4876842e76ae310ad387e9c3b8221d8ebd8c30043e5215dd0f19a12c417921da10f0c858655c621dc14ad88dc3c2e761fa7064b95774fdfa66930bd987a5c1b2e0d3b045d8329c124e09f55ad8828cc1a06170305a66d6c62bba08837e18656c63c66e2b10f1d82e9c2bce1f177d58afac43fc688312aee830cc105a173b0b798269c3c4e0aa7069d827d43f8e1db505a66fac62bba1e330451829f42c8608e70673828cc1a76173b0b7987f1c194e1e270eda9b553f56315dd0fc98348c14661df30b818795c12ae0d3b045d8589c2d4e6d54f158c5f1c144e08a70f5387d9c2cae09f50416857743c66a231053e876d43fc60b4d0ed685bcc2f4e5c470619612c771623f0f34ef6e2c618020a090b04ab8c4174215a14858857943e3247e90b03642c63c66370f0b9d8211c1a8e1717064b85c15b2c2f73105f185ecd1e632521066e7dcc6dcca4260db98c25743cba0c010f19bd4c5466269df0ed0ab8c43b828e3105f185ecc2d2e09970f1d85cec174e15a70416bdf4346631e33047d833ec3c760d3b0f5385a5c2f4e082d0bd982f8c2b59f5318f948577410120a090b04879a43df615fb05fd878ec2e760abb0f3d8571c174e1f170ad382e5cd526082d371e833f41269c1318f94b78c43cd247e90f7d778c610120cdd3a30824a35c630c012e19877831c630c010f94878cc3d821dc12aee85cec2bf6080704cb879a49a2e17b2cd18f28c59ba217bed518c290db021ca31c9188290c9426d6115018b02432463164f501887bdb446315dd0691877cdf863168305a66f0c6fd7a09e10b1d82cec3e761e3b0b9d822ec11f615c705d38799c3e2e15fb0ed3820b530622dd14048660c7a0620bc94418824d4135988318aee87f8cdc6a1dace818c7ca4d3be08093f88680c74a222d7d0b4d8266c1b36090b0f8585a2c1a961fcb0545adf43efa30bc904d66df466782bf20ebe8ed88415ed97d1d3e8879bda821a7d18f37a1f438fa3b62104bb61f4618021f290f1985ecc2d2e099705cb878ec2e760abb047d82e9c167615a705fd820b5d12216410ed0824a43d9a080918a08f4839ba30a4346e8c57b5b021f5d1fb6882e0d8ba20a430bffaf885b521c5d18577835bd73a1f9d1e768832c373a30a435f10820bc3ede1ecd0f6e8799c12ce0d670f1d834ec2e761ea70fb385a5c2f4e0c970416879bc13de67bd4c4873b46bf6a0cd131c97db4618021f290f1987b5d5ea20b1d0b8e87c741a6e0c8f065782abc3dbe163f0f1f835fc16fe177f0fbf87ea42b660cdd0f338259c1ace1e3b069d85cec2c7608a70fb387eec164e17a70bf382bedd12216410f668577521a20b311b6887c7c126251c1053e828d4121a1e0d04e18354321a308f74f10aa2442bda08ff0692a624416521fe30b569807b5ea30c010f94b794418820a410608828442c221e11053487d5c2dae0837051b87cdc116e16b70f5bb954416ae0bcd4f1087b74710215ed04b382d9c2e7615b7069d822ec192e0d25059385f9c2cf60b0d0fd882414ef9de5518aee8db443bae1ecd16c09914c71021e6704b385cec3c760d3b06738361c164e0b0d048687bf414fa0b230f268260c88a5de518f37830042bba1e3305dabd144177a17bd0fde8250c11860cc305618363c3d5e1ddf069f827fd112236d1064f87b345b0224370f338259c3c760d3b06c38229c3d4e17a70416ba2442c8209312229829843c99f4518fe7825bc3dded8117c28b61442b5e08bf75487e146135e0b3f7548761477322c5914ec8bfe4416ee0bcd571087b742e7609670fd3834ec164e17e73a877fe4618021f290aee878cc1146ea910fc087af43b7a087705e6ab8843dba173b0f3387dec15f608270ef38325c2c8622110f1d876d42c660a33045385a5c17c66a930bd985bcc18a60d4d0518bfa433b23c09105e6ab8843dba173b04b387e9c1a760b270bf39d43d0121c5918692b0245a3228090dcc8e4645d3220d256f887a647e322ea910efba86454e21f1918587a8645a32315ed0b5f646462e5e175f5548686466da29e910417baa43fd231e6905a48202412519e918600857743c660cd5056a831f42d7a0d1f0f669914c5fbe206105f1a1583f523243b19e0af783b52345e163088325bd523d8115548f7c4595230c010f669914c5fbe24371c40943742e760afb0ad387e9c105ae891564885903d92315ed05ff6b246180215dd0f1983494e97a9891366e823f417c615a10bd0829f4624217b2ec48c57b42bfd9891ac4989983d1230a092ff06a246179a24373f5e622462bba1e330bde87d0c19860af705e69ea3b812315ed0f7b6024616629e217b88b9c43be2315ed04f767c463e52370f0b2e879a414ca69eefb88e1c442bda17af330985f3bce23c7115388c57b42f5dc7118577ad8430e23) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfc88f654f28a419de1ed706a7b02a42feec4a95514652a618ee09995ae4a0a2389530b8316be85a6c13360d9b048587c2c2d1616cb0fe582a2c5de2b7290b9d8e20541539b894fc4702a610020b61047085fdc2d020a8b0b458366c5afaaa28c794fe7243b6df729b36998beb6e530c970b19877b4182689c9063771ca6dd1e6d4ec394c5d342d9a0ccd0fa68e2042e760b3b0ad387e9c19ce0c976d1487b5c19de81296c0882e0c3f060c4316be858cc1466169b0f4d8266c1b36090b058587c2c2d1616cb050d85c6c1a360a9b0fe582a2d1452a4f1789491dc4bc79f129863b9faf41a9e2ef11f55a2725f9120c6ec094c29d59c52e2113f5e85dddd712ca914e88738a76c528e298b76877b43d9db629c088830043bda17b70b679ab6c2f5a1dc104e088763b4531e750b3a87b5db021aa298ef6b60439453174942e4628a65fbe5f3cf914c25bddb91b2298670a0a23a453b9116c08648a68ee20c76f114f40a43dde082f06b7b7f243f9ee829561485eb59851ac298ba6a9d839853f42978149f773e853dc110b9d82bec2e2e0c97781482ca41a527d5d0b4a833943dcaefc8f414c7ca42f524b350ba6bc0a63dae17f76fc4740a63dde082f06b7a6f25b822173b059d82bed3f91dfc996e89e6f33f9315cd1c3f7bf263e521e330f349ad343df60bfb0f1d82aec198e0b9704aa827942f66f7310ef19d0f337931f290bd4939345ba215cd259a7cf261ade1faf76e4827bdfb9216950432bee24fab9fdc9eee49a854f001ddc98f9485ea4f429edc985dabc7235b930a057d488b5f59f120d9adae4c28154061d5c9cf108b5f41b364d3d2cc97172774920bd0c2e4c587561e1f9c98ba4986a47cc6d248cce4e1e2415e25d3cd4e4c77152e9262fac4e4c5f14d3f9f1c98fa98202c14861fcf04ee87ffde59217a30fd18218c19660ab3065b85adc3f1e0c4f0ad7822fc2efe0a3d0f9982bfd95921dcf0fccbab242deeec914f107ab26140a16cd6d2472b26104a1fed3b8b7cb2613ba1fff546485acc2e6e1f3704c782e3c135e0b3f06bf87bfc17ba0b33067fb1324139e08250ff6bdd24c5ae0a05067b713263f32d8c90598b62453c41d8c9867b828142d9a8248d464ec3243ffe08ef0fb7a9d2361931749041287fb5ee92ef49050285b3413321ed7276e88f7dc511ef498edb8355c3ceeb74974247dd2616629288dba4c281525120c76cba4c57243de22aead3a4da14c3cdef349050282bbc3dde96490ffba05241aae09d77bb87cd275a9208d704fb82f3c19ae1f4f0ae7857dd1ba20aed7d2485edd50429048d6a4c30043e5209d77f24829c416e217710bab8243c2f1e0a4f4ca485b3502920bb6cca4f45242bdafa4905dba41254f1209c524ef7452615da161d7d248223ccc220bb6c0a4c57b56c41fe498f7787b5c2cde17f75b24857b415ded8110b0e927236c9316cd5324a592615dafa49063b699271ba215ed6be86192740623bdcfd24c2cc56c41ba498f9082b23b493f44906698336c2db63a0f048587c2c3ec2ef70e924c20042e5216710f38baa843b6d824984ee824f41a7af5f10521bed8415da1fed68788273be8930aed0ff69235561e21dcef224ea1857bc1a449d6d08cf05de1184498f19bc12531221e5d299e6612618ba1f5cf424f21250a22a048e424c57b5209188498551bdfc3e09308dd0f2a87d73a0930859063b641262d9a8d60f024e78843b6da0498bdb82094ba6e22f1240b6fe2761e209f6efc4ce7453f130c770677825bd2ee1cf898b4582a2c6782ccf0dbc4c5dbc2fda0d4ecbc4c5edd4062737cd3c4c281540625b7cc3c4eee241b35fb898ae68e7437713168b3a9e98beb37130b31350a7ae274ee28b88d5c4c5b3561e2c6f0c5c4c30042bba1e330451aec447a22173b057d8569c18ce0ce70ef38325c3f9a5f1f70c497b44867a1edd0f338259c3c760d3b0b4b87fec3f2e6cbd0bd99c7942c862661052985c0db6226f5505e487b0413d1e189860085974109269df0bb6827059c41de898f9487b748ca664530f338259c2ece1e690f1d834ec1576095d0f728581c190e16970b2b82c9c3f2e09c7185887c631513080104cc98d74c67a1dc8c944c290df621e28984058290d5b42ffe0c144c5bbd7911fc89dc50b3fc3791308010b948ddf53e120c15048a85c54749af7f129be8d99c2bb61ddb05ed85f6c1562090b058587c2c2d160c4b0b658792c1336082b16beaf7857e1208a906b482f443e424ddcdf84c2005d8121728cf84e3fc59e11ef09f29082e8b5e130a8b37c973c2616de0d6f0417a482415daebf105c18290c5afa169b04cd8366c12161f0b0b458352c2d96fb210fe582a2c19620ab147d0827143b8a091135c982bbc3c661e6f043787dbc13de0c6f0537b25843f5e0ce50b0582e955c12095505ae8d9043df609fb0afd82fec3c760d3b0b9d82aec1a4e1f170bcb8795c19ce0b975504820cc2fc617b30b91877cb5c130cc7056385b1c3c760d3b0b9d8321c3ece169704c382c9c3f2e0c975504820cc2fc64ea0d504c57743c6616530629829f4e88e17b2c904fd024138ab4090492831bd38122d7d0ef6bc98338131ded2cc97b02617520b9105f487d049bb9f409f204ad0265ba209ef0ff6bafc3c813160b0577879bc3ede8bf10b9d8325d5012e8098ef6bafc350130b8316be858cc1466169b06cd8242c2d1616cb0545877b5f6428fa10ee2831bc14de08131fce73fc6e4a63880c7f8eb7c55821f7f1860a824542e2a3a4d1b3382f6c2fb61f0b0b4585c2c1056207137c97afc69dbaada147d0a0a8317e30d67392987b7367e30c15048a85c54749a366705ed85f6c3e16168b0b85820ac40e26512d6f8cb5f41b363a8166787d7c62bfe40d504058290c9e49e5f18f94878cd4062f6f1058e87c74137e0c010f66823743cce096706b3878ec1a76173b0b1d8229c164e0afb069482ca55de2164105e09aa835de30c010fd0831842c99f6f1d878bb3c43ea6160b4378a9bc7b022c6f18b7685dbb0de31f2916be85a6c13360d9b048587c2c2d16) (ReplayFast.packedGroup 6 0x3a4d1178835bc13de160b6c34827142fca0a150be28771414de0c6f0ef6abb642ede0a1d7c8c85d354151aed9db6c85b3418ee08596e6c6db6610021729456c97b75f1b21ef10578824e42d020ba90b5a835d41342162d198962b66100208c904c4ac3646b7a16810f6c85f542d820d75043691c4bb9b3174d0651833343e9af91905b7b936442d6086f3dabb7703c9b3f8d904c485a242ba2a598fc6cc20042e525edd0f7882bc42d020ba904e885ad5deb1b0d9840082324131235bd0b4085f5419220d7572b0821b413c6172cf7ace95843d6617930f36828b43c5a1672ebacc30043e521fff04ebac1651ab20a7105b885dc410d20c690bab82fdc3d1e178f052782edc53a2edc90b66ab7250ad21e4f66ac857dc13320ce15c8cba0239ab30d2544cc635663f9e0aef37f487dbc2fee88590f6b82ed5db9209ef0b0587bbdb532c9590f37b386392b3be590faf825dc2d9aa511066f87b35f13208cf0fcca17256a31be59c32c82ddc3bda17b768b483495acb2174d42e4a7443acb3c21175c4a7445c2d2ca9126ce619662d9a377d6434a944594b2c2595f10a096394b317ef43248347c2c0af8990567834943f32ee68e12cebdc5f1318259ee2c9cdf43f32f968ee2ce61643f32ae191b2085b3c2e761efb05fd8569c3f4e1e3b055d8799c172e98494714820b508919859cc34aae242e9e160505a76216615daf22974cc6c16616621ff70fb7bc8a415dee5990bfb820bc3cde6fe9042c835bc3dde1ed704b782ed43f9eda994c4c827bc2c169d196914833356b32ae211e888c944a1ba173b3f5e87e9c3dba22110f338259c3c760d3b0b4b87fec164e17e766cc821558e528e28e6ccea1a4132a17956f346d6668c267ebd0ef685b3bcb3315cd37f46966613ba1f3d0f4d82c2c115615ab059c82be3d3330bb5734c87fdd633189998fcc8247493bdb199840085ca43ffed6990b38879c43c1e0c8f0b478363c109ee0497d24acc65f392d8110fcc827dbad336fe90f77b6a63cd3308010fff87c042eae0b37055bb6a67db92fa49514ca5f858fa2087706abb5f4411eec5a11ce8a126345330a050b6687b5d6b92082f4a4c87d7c3c7e173f4324a6265f132d8110fcc82b3b29330aef0f3787dbc907a8499cc4cae263f13317496e8c6e267b0220c554f0c6626615daa7190feb8583c2bbefa4976e4879dc17be0a050b6682874123a0adf0fa78dddc55ee0ce11dbe833ac3dd6090b06458782c2b963823443469c670e320a05480861c67db92cb190b9baac64166216cd7db06ac673c420cf6e58cfe92566321ed7618c6cc66100217290b38879c51e525176e18cc27bc123a35eb063bb7466133295e8ce8cf546412ee08590ef68233d61e2b5198b7685b7baa3309ef0b05877b41a9e0d25520c61467db9209eefc8cc7d4ddc31b919860a824542e2a3a4d1b338576c3bb60bdb0bed8242c16161f0b0b458312c2d961e4b0b85820adb4319e1984f7bb8662c168018d70cc7954e4a5ce1985f983054122a1715064a8e9346cce0bdb0f8585c2c13369a1904f7768675032ea18cd0cc2bbd5431ea199038ac86354331eef16bead0642e92ec18d90cc20042e52e44959f8bdfc415620cb15f84a55a411520d6962e47b067e8320b310b66addc52bd1f419e824aa8a3683368535f10bb9a50832a41986b79a8550bd184198b668cf0453a2537d05589c14d92c1a819840085ca51092b3f1103882ac41962bf0906b48f104ce258019e2f482cc413aedde9773487b5c2cde1fcf51f485fdc176a16cd0677825bc6efac96106a7b28a5cbe21e616378a7385a9c22d7d13d285a6c1b36090b0b458352d5e11a3e98ba4826642fee0cef04b7a57a3bbd308990fcc859bc3f9e1ed704b785fdc19de0d4f4af4c2ed42d9ab5c95914717a613ae85e98b3787b5d81d217496824b55a4132a179510b58a75c87ba0c770fe7825bc2fee0cef6f7482dbc199acce8ef74cc9459fe23d110b9d8325dc5d2176f5bc4baf8417062d7d0b4d8266c1b36090b0f8585a2c2d961fcb05458bbc445e289c954e4831bdf9120a6ef174c7b743cce09670f1d834ec3df608a7060b87fec2fce612ee674c2dbdf1d2cff10b9d8339c192eaa2905c1858cd14520a32fc74c5dbd6f12ebe106218b5f42d36099b048587c2c3bd60a5b0af582f6c749aad68e074f45a5aad2179514eb831dc13ae0d4f59b48e2042e760c01059d82becfd7a0b290694bada464a217b10fd0859044422ad10f5b4c3004f8c20bc15a88bf78416a1b36986008b144ec1eae211e8887ac410a2173b0b2082bec1a5217896f106b5a613aa15a30f118ed643dea5512eab4c275ddcd19569840085ca4648208d132c9615a6171ea788fcb4e25a592d2a9690f9ba944562d1a969e514a26a392d309cf4bc4625a63eaebe696c086c5a63d9a1636e8b4c7e6410b217b6f0b4f60453a221ded651485edbfcd399c916be6f9a77f124e14ef34c7814120a9900f734c7f3c12de9869040283014140a1f15068a835bc2cdec66986778e7443dae082f0bfbb29a41a9e661379e4729a673a215cd1c4085cec192e082f043787ebc3bdad8116ae482e0c5afa0c6f0519858cc2d36081305d28304c2fc6090b198e9b4042ede16cb0537879855391d8698ef6bdca330d3166f06b7aa1a6105ef068e434d2df54891886984f6a2a23e0d30bb54394bb2a419de1ed70bfbb3ea43cc2a6f116be8366c2d160a8b19e0a48a39f53b1a90ba4a1ea416626a151c408f4442e767ebd2e1061ea713522d7d7814831dc2d360d9b1c408f4456b92377d6a708242c2d16173b05b7821bdc45227a506a582a2c178e082706738245c192e48530f6e82ac419620967048885d44d7260d3b6f4487ebc3ff617e774b087fc5eac189a9ec08aae253a21b1a9f0d48353de05294a8f0d4c20051c52d81105c18310c5afa176f06a785a6c13360d9b048587c2c2d1616cb0675877ac14360b5b0fe5857ac15162ef144e4aa72418de0a6f4e5482dbc13aa0d750f9a85ad43dea16812a8987bc413c620d90b64672a6179a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x82f0ffb87ffc11dec63904eb87bbc73a2a038e31cc2cc410b209d70f37825bc3ddea0390ffc82014180a1f15068a835bc2ddeedc9411cb70e57c418239f6e4827bc2c16c668ee1cc275d28720aef37f4ad0e5e0720a05047b6d0e63dde39d15fec650e616621f6f37f482bbddb920cef04f7824943ddec0390f8a831bc3bdad5c8f81cc7ffc1a6e0a8f04bf87dfd40731f6f601cc7f3c2dde1ed75fecc33bc3cde0bb50bfbaef6412deedc95f10835bc13dec7d90ba68d7adf231c7d986a7824754152f918ddecc5d2412de9bd9ebacbb7245afa0c430fc185a6c3d36099b06cd8242c16161f0b0b4587a2c2d960c2b0595833ac14360b5b0fed82e2c3c961e2b04558346c11b61fcb05ed82a2c5de2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9d70ffb87dbc15de16ef0fff823bc12de1ed70f37b78e4176a8519050e8353c19de81390f778345537b181398f7785dbdfcd2da98ef1cc24750a319e398f6b82bbc3ede) (ReplayFast.packedGroup 0 0x7f3c2fee166f4f1c82bb4105e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 73, 87, 90, 108, 113, 123, 168, 193, 207, 220] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 220).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h220 : (2 ^ 220 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h40, h65, h73, h87, h90, h108, h113, h123, h168, h193, h207, h220]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b36 b43 b45 b54 b56 b61 b84 b96 b103 b110


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1383e3a0f1d0d8e010ec1838083a081c1ffdc3fd81fda1bec0ffd81ff06ff417f807fbc3bf817da03ec1ded837b037f433d813db807b017f433f81ddb03760d7682bb00bb7c13f803fa04ed0f7e0476c1df80eda06fc036dc35f83ada0d6c056d82bf025b402d83cdbc05f839fa0cfc0e6d829b013f404d831fb823f031b408d810db00360dd682eb003f7e1dac02ad0e56832b012b618ac08ad00560f96e0f2c072d0fbe0d96c1658065a1d2c0d2de052c192d04960096c3458045a042c082dc1ef80efa1b7c0fcd81f306f3417981b9be05cc09cd0f6683b302df6037c06cd0d660ebee0acc1ccd02660466c01981e9a074c034de194c0e4d03260d26c1af80afa197c024dc12f8089a004c1f8d805f03e340f18371bf879f00e343b1a0d8c058d806303a340d181cfb86a302a340cf8111b0046078680c30743781430643412183c1b0d3e0d06828300837053e013e871f070360c7c047d043e0006f87fd01fd437ea0bf4007d877d037d40be813eb86bd033d431e811eb007a0fba83dd01dd786dd02dd406e83aeb06ba0cba825d029d70e3a063a811d07ed60fb407b50dda05dafc07683b6a0db502da0cdac3f783d6a0eb406b5c3568056a0cb418b5822d002d41e680e6bc36681a6a0fbc053581ef078d41c680c6b868d028d40468386b061a041a800d07f57c1fa80faa0bd403d587750375413a803ab87b503b540da815ab016a066a87d502d5780d5075540aa832ab04aa00aa86ef07957072a032a8695029561c540455042a002aff0fca07ca82ef40f28172b01ca04ca806507a57034a0d4a82a500a561c940c9501de0edef024a044a802507c560f1407150d8a058ae03140d15028a0c8ac12280c2a1a140a15f010a0e0a8205400283fcb07f206de81f906f9705f20ef2817907b9606e41ae50e7202def0cde02728639026f608e400e500de0f5ee03641d6506b202b2c1d7832ca06bc0965f80590199434ca0a64026586af0719418c808cb82af0219400c8057b0e5e0fd283e901e9786e902e940748197b02d20cd28269006970f52025e83a901a961aa40aa50e520652f812902294014a1f240f2581c906c9416483a4b8349014943248024b0712031280890709783090209400483f8b07e203e286f102f1701e20ee283710171619c409c500e20f62fe0ec406c50d6282b100b161cc418bd0262045ee18c408c500620fa2c1e880e8a1b440b45e03441d45005e04a2c0288188a04440845c00883f0a0f840585866107cf403083d0be0f3c073d034286a102a160284048504420042e1f040f0503820d82c16081a0a05041905e090401050f020702c0c08340a0a041b3dc0408180a04040805800107fe41ff0167bf0efc06fc817e433f013f300fc0f7c82be00be70e7c067c863e023e600f81f7907bc03bcf0dbc05bc80de015e61978097900bc0f3ce0e7806790d3c053cc04f018f204780079f0fdc03dc86ee02ee603b80db90cdc019ee1d3c0d3d075c0d5cc1570057204b800b9e1f380f39039c0d9cc167006721d380539c12700272053c1e39818e068e414700473fe0c380439041c800e01f66193c093d0dec05ece03d8013d02ec00ecc3c780db21ad81cd9e0cd81f5907ac0dacc16b006b21d580d59c0ab032b2095801598796039640cb034b3e0a580459042c83e601e661b980e3d01cc0ecce063c099900cc0f4cc353015321a3c1c99e0c980a3d044c011ec3878187a03181d19c0a303232043c083d800f0686414300433f0fee000c87fa41fd00fd30df405f4867a027a700f40e74813a03f7608e800e90fb407b4f03ee0db480da035a61968096900b40f34e1bdc026905ee0dd4c175007521da805a9f04d401ee877743d501bbb0754035480aa072a706540454802a07ca605dc1a290cee04eef00ee051487b703b761fc80fc90de401e4e1dc806dd0d6e056ec1b9005ba1cdc0cddfc09b8359202c90e640664c0990019218dc1f49c1e900e9208dc1b4982d200d243a9001bbc1a900a9219481f5d8252005243c901c93819206924149004930e240624811202127c00903f120f8903c40dc4c171007121d880d89c0b1033120988018987a203d741d100d13c3510151202881c8983220122411101e1381c206c24161006130e840684814201d77e190809090f048382018261a080a0901040e04e0c08040904040004c3fe01fe207f01bf1e0bf003f102f80daec3de016ba0ef0035dc0de03aba0d5c055d865706bc415e019e3e04f018f100780fb8c1ee00ee21b700371c12b802ba1e5c0e5d875c015c432e012e3c02e03ce20e700671869c029c438e008e3819703ec40f60376305d801d8869702977f8097071743b620db005b1866c0317413603d6383ac01ac435601563022e042e801700ac7872c032c4096031630d98059880cc074c706980c98824c004c61e301f9d0d180518f870c03e743fa20fd007d186f402f4407a03ba383740174433a00f3b04e800e883b401b4786b402b4405a039a306680c68803407d4707a803a886e7075460d50055105ce0ca8fc12a002a21e5107280328c34a014a202501c51c18a008a20850005187e403e440f201723c07201b2201900e9181a406a4415200523832406c44162006230e880688814406447c1c200c22039c0c1181040204400203fc383f8076740fc037c305f001f087780378781780678413c01b3b02ce077081b806b870570017087380338604e018e10cce0fb0fe0f6007610db082d800d861d60196104b000b0e1e600e6103300d30c04c01f4207a01ba1e0ba003a104ce0ed0c03380b4209a001a1c3d401d4206a01aa182a80728419400943e08a000a10f9083c801c861b20032106900c90e092001210f100710c0c4004420c201e9de082000210fe007e0c0f8037820bc01dc1c1b800b8219c009c183a701a743538153bf014e076081b04393835830560064e8127063070fa007a082d000d061d400d4102a00ca0f04a000a08790019060a4002410e200620e04400841002007c0c0f0037020b800381f0ec006c08660026060e800681044e0d40e0a8002810e400640c090011021f000f01e07000b0101800680c0a00120201000e01c0c0034020a00020187000300408001003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdbb058d8f0c411692bc98400834f41e02088110e482b0c18c6083b05c5830ac5d6121c994488bac27d930933049d834ec1516098b045d836ec1ce60eb29e64c7f3c62912cc985ce83034741124c987638271c1cf60d7b07438315c124e2781149849d26155208bb075d82a2c1896091b07958aa226a9309e306398378c63120a0898a4c200415520d3d19c4832041a220b1104db836a41f7a28911ac883d6c19b60d29054582e2c1796093b055d824cc1d6609e306f18282267130e6f11c4c20041a7a0e8106458944415160ac31a884c62615520bcb0be582a2c13160e2b068d8aa261f52328987ca822d245130b9307194f226181a2ff09644c200449820e809244c34f41e7a08bd065e82af41d7a26711bf0894441252094904008375c1d013d09853d82dec1cf60f7b06f38395c7d01310987438361c1cf60f7b07b382d9c46c13a099a0489e045e020f7b05b38339c7fe1340987438361c1cf60f7b07b382d9c7fe30b6d07764bfc617da29b107b388a044f012bf1849d82cec15160b8b045d820ec642125f18499837f41a76098b04ed487c6167a0c0d1d6087f741bce17e7073d83dec15ce0c1704d382c741efa0d8307264a3c61c562f809878c32b412e220b105334bdc61552369107d449dc61796093b1cc8824ca66e308a31f208f5c66d820eb296b8c23ac1eb63e4106824e5c6151617da94b8c24ec1e760a8b0625838ac145628709338c200415520a8107b8823c417520f8f04278af4248e33d111b888a1c656220d289838c34f413fa3fb184998bec67cc20d629bd8c2e2c10760d629dd8c30045e020f7b05bd8290416a2348106b8496c612f60d7b04834a6c65e020bed10d8c3dec19cd3eb185bd829025d63094904944dac615161fca9358c3a841c093ab1842a8228c18c617db061d82a2c1f160e2b078d8ac44116930b186f183aca41630e7b0bfd4fcc61c560f2b05458312c2fb6093b075d8318c126608a3063983aca4a633e6104994e4c618920fa89498cb00411e931318bee822c41d313e3186ea836645622092b04c58232c19d60a3113004f0c615520f95056a83ea419d20e729418c34f41c660c83048289f4411d537d1864589f46151635d09de8c2a2c19152bd19448838a267a32b11049448f46123208b49ee8c3a0410920fa89ae8c34f42fb6093b063183c0c1c6521d1869e8f34418c60f030491838cc1d66093b1168c2a2c11753cd18bed820ec15160b8b045d82cec1d660d9307194fd461c320d0497a8c3a04149209f107d44ed4619160d8b054582e2c2fb6093b055d8318c1c660cf307594c54650a20a8b0715822ec56220eb304948a94618560a2b05c58312c10760f3b0631833cc1c6528518fe585f6c127609290631838cc56220cf3079583acc18960eba9ec8c2654148a0ec49ac8c2154114631909cc8c2f8c2fc60a0898c8c34145a2208ea9f48c23441ad12e9185c9837ca6d230d3d0715834ac1e560a8b05c58312c2fb6093b066d83aec53c128919bf082c8c6e21209185c983aca7e230a4907d44bc4610a60e329b88c30ac1716083b06314ac4615520f9906cc83ea27a230e2b1688c2a2c6a2317db0631494461a7a0c8b06c58212c15160b8b062585f6c12760abb076d8a78264230ee31108c318c11460eb29608c3e9c10ce0e7b06bd83a1c18ae0be713c08b004147937e1869e87f2c18560a2b054582e2c18960f5b045d820ec1e7629e187de8318c126608a31770c3b8c1d6536e185c58336a4dc308b5061582e2c163532e1854582e2c1176083b11a04d386167a0c0317b04e38610020f61047083a0241c30fbd05f1824ca5ec30e0307b94dd8613220e8093b0c2d741bd13b6186c2825da56c308b305b9838b246c30b6d05764f58619960dcb05458312c11760a3b11a04c58615160f5a90b0c318c7cc32c21059d4b98610a60fbc9b30c278c1265266185c5830aa74c30c71061582e2c1d9522619230834ea78c30a8b049d4b18612763461854587faa48c3098b072d4e18618460f729430c3834171a094c9030c301c11f61fe7049e4de8618022aa11780824f41ef60be70ff382dec110e0d7b047d8211c180e1fe90704829041dc20e710730822a255430c011a5083b8417c22e2105204d2861d5223211ac0838f411520de70ff3839ec11f60e870603835a41e320e709190c3aa46a422d219310835a26a430ea9054c832641ce208a904038f8861ef608869710c2dec6c430f7b1780498861d0e3a21873d8379c127932218793824f415f608169610c2e2c1075342185ee82eca48430dc105204e08610160bb29410c3dec2fcd3021859e8385c1f2e0f7d06998360c1e653bc1873d8231a57830aa9057483ba41ce53dc1840082aa412220d1107d84e7064a82086694e0c3e441f5131c184c5833ac1c093ec184fc8280c19f136c1866d82e2c15753ac187ba8b004107a22c1862b8f3061cf60de69660c2f741d460eac9260c34f419162f411b204c3061a7a0e2b1e208bd0615160ac3168049d06167a0bfd040183cca66830855070248d064d0239409ea0c200468020aa89aa0c2e2c1b15254186bd82f9a72830d3d053182b0c40812141848583aca7c830d3d05618fe026c830c8b06c58e90615160b8b0bed82aec60813c41871583cac15160c4b0bed83aec608326811020cda041d653f81859183ef25f030aa9063783ea24f030ea9052c839641ad1338185cc85f4418e13d81842c83a4414e1358185838221c1cf60f7b062b85f9c7d032c01071e4ba0612260f7c9b40c242c1ac5268187058228c12c52a818784829026503098b0fed48a061cf60e869e40c294c19492c8184b88d2062ff60c07073d823ec18ae1fe71f80cb00412792f01872b8b0047a012701860082dec110e0a410764822a27a0317e7049e4b4062fb60a629a80c305410ca08b49c80c300416f608870454832a41d9236018584829024c030e8505024e80610aa08a305824c8061c2a08f89100c22c41ad13c0184c2825e25803300104594d0061d020fa906c582e2c1a553001858583c2c1765) (ReplayFast.packedGroup 6 0x1fe310cac24cc138a2e95869d8262c2fd5269597f28358a752b0c010754825c41ae20d3107988db62692b0c0104b8835c41cc20fc105204825612ca0de3060a82b126e2b08a319a049c562fa20a051a2c823aa662b17db06b148c5618020a6d04b8835c41662095105204a4561da20870988ac300411520ca904648d8026c2b0aa90bed87f6c1516098b071582dac1f520b911e00490561ac63815841d8bf9417160b9312ec4ff961e060fbc97f2c5f6c10760a8b05c5822ec1676366107594f79610720dc496f2c2aa419be08f7044f821fc173e09650ff18ad9412760d3b059d82a2c13160b8b0715822ec1b760b1b07d48fe64102a08b505ca83acc6ecb0b5d073949d96127632e1059d4ad9614ca0a53071948d96778217fa9eb2c3a4c60412d65919283004484a0879196288494644a0e7b060b8d49415f20cf906108f29264cb0ea9178083dec110e08a9064c822641c7a08f5040b82bec1e4d2fa5863a8e2926f4b0b27047d8301a774b0aa90ff1824cc12760d3b059d82a2c13160b8b071582bac2fd60b1b07d48fe64102a0c091ec8822d2654b0bef04b283eba794b0b3d05a68871417fa0f7c9c52c25d458020c5704ab839ec11f60b0705a38351c19520879196248c961e8e0d7b05f389e626a4b0c01059e828e4124221c507be484961d5209a706d383dec11f617e706438b092644b0ea905838379c584b0f29064c838f2484b3a2104a34e0961bde0ea9169083004167a0cd1070489b146d8a0e7b04a38305c10f20cf9051c824841efa373906b788716167a094d05c182d326d8b0f870ff449b161e8e0d7b05f3824f2658b34c5060048b16113a087e9e62ce88414f52cc586a8835c2698b0fc10510833e2718b0e091cec4a316108a0dae9862c3aa414f60b7b073d83dec2ff60d8706b883d441ad123458719824ec15160aeb0ff58311411492945904283002628b084504bb48516155209e505ef8342c11692645862583cea748b080105548322c1c563c45975c83a02588b0b9507594d116134e0f7b0bf38d3e2508b0c4906ca83c92408b0a7105c88d1e25f0b0d3d057e8398c11460ca3075983d3414e60ecc96c2c34f416060ab892c2c332c13960a8b07c5822ec1e363a39045a4da161316086a9342c220c18c53a8585518318a550b0c8b06c582a2c171617db055d89ce2490b0f27057d8205c69f13085869183eb2410b2e2113fc829025e0b080106458b814760b0f2107404ac1610020e8106708f41619160a8b04a54d4161c560fa89282c322c1b160a8b05c587f2c1a5633d09702c2bac3fd60c4507924e8166af209769502c200411b60adb076d8262c1f160c4b040d837ac10963ff89002cc3e410013ff98740831141c920f2493fcc3aa45e02093d07bd8379c17ce0ac7073d835ec1c8a0e8704238eb641ad20c890ff44dbe61a520bf11fbc4ebe64ef20f99197cc3d6c4ef20a8b05f88fa6269f3085d049e493e616860f4307be4a3e61a260f7c987cc322c67320e809fbcc24a41a520a49191c49de615520f5b066d82a2c17161fcb06958c9e26af30f8505d7495e61eb63a41066d4a5e61a7a0ac30731485e611ea0e270593839ec11f631d90603835c264f30fa915888292412512c79843683efa68f30c7105388ce041ba209911ea0481e6155230c107d48dae4670127b9840083d6c1db60a8b06258332c10960c710538837446ec129b98428829c416f22cb905654bae613a20fa89b5cc332c1b960a8b0625822ec147627389e5ccd50415752cb984c582daa69730b3d04598234c15a60bb307be8395c5e730f7b070b4dce650722f00939cce8e41ac53b3984598bc04127a0f7b06f38c0841cf60e13062b82eca527308eb045d8e8041d653e39860082cf41db20bd907e24e8e61c162140951cc21241d01323984a487fc47a813c3986b483cc412e134399c4c8301a48732f0104a68a0e61ef609a6981cc3aa418ba094d07538369c1cf608fb07438321c195208a904848b1626bb30b8b12ecc2cec1c6539d986548a7667c422f0098ecc30041d520a7b07438db661482095106b44eb661802097b04e38290410420fc107e24d3661e260fc307b94e36618020ea906b885fec3ff60c07073d835ec11f60a7b07438311c18ae08470ff38290458022e5906b48255419923130972cc38246cb308b30ff4828f4192a3420992cc2f8c1f79225985d982f7414792c598664835a268b3397106b14916641520d3c9c2cc20441add2859862e83e7410fd205985d6825da7f330aa9042c82e641f5127998bee838f27733358104544ae665332080099ccc20041a7a08eb07ad83ef47c820ec314ccc9ac41a093199869e82b0c18c53e998fe5834a25d330b9d0686825324d33099d06c682c7415ce0ee7073d835ec1bce0a571f404e26611f61fe6944cc300418ae0e57073d83dec2ff60b7b06b88ac6616a20a40998ccf7a418b20dd5180c8375c1a7a2b110715834ac1e560a8b05c58312c2fb6093b066d83aec12663419045e8c84268330c6307378f90270330afb06ab4a0661cf60c56980cc20041a7a08d9066c83b5c1e023e3115888328c6382092a9ef4c20041a7a21e9048083c041d7a0bbd1e64487a61a7a256917b48b9a415860ec3045e826f418c63b290bed820ec15160b8b0615824a41a5209f113144bda610020aa9068882c441c020b0112448f324164621611418495a610020d3d068082204157a0dbd18a44b9a610020aa91448824a41a5225a904f8837c41ed208e912448eca4164637d1074082684154235d1063182a2c3fb608eb04c58241417560c391154496a610022b29185489d2475620eb31a1483b8c6a9208c107608c4a445530c6b07ad836e47c8224a9847c8318c5153328105b54c2a646520aa89054ccdc41f7a0c631cb883d6a4e530aa107404eca6579223889594c2aa47a5223299f988fc427a5327491d5883acc68520ee313148c4a61516091b1ae8822d46c530f9517b8498a615520e2b047583d6c1f523e4107ca8fd4268530933049d834ec16760a8b04c582e2c1c56)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe5706ab839ec1ef60afb0bfd82dec170e0971118a8880262870aa905f2829127c870aa9060c88f426c870d3d05158dc4418960f03079d838ca788728ed07378910a68872061136a4910e1a7a2afd0499824ec1a760b3b079d82a2c13160b8b06258322c1c560aeb0ff583d6c2fd609db041d828ac650609b707c7826f463322b1107428837265073e031e818ec0c148a388306eb8a20a71070e8519f64a20e10022c0d19f6886542fe22e69045083a0276070801055483dc411e20a289e81c20d452063fdd068782d94121d290385228ac44158a38fc9f01cc7f47ffa0f3915018375c56212a0386eb820041d02280305548a5c4125209f11c984a00e10020d411001c352414513ffd869e83ef457fa0e85069a8837257fb080106eb8ac4441ba0d3911c48b9a41e820dfc94fec3114194931fd840082aa41ee208f10678828a41baa3c80957ecb3745ef932fd8fe5828ac15160c4b187e83cec73a938fd841b82d943fad30fd869e83d6c11762cb497bec9af41bae2c0d040782bbc1a7a217d1588838ac1516093b07198320c62fb0f931b5a485f610020d3d1dde8320c164a0f93123e8a2441a7221e911c4835041451247d84008ce741dc60eb318a8832ec1142098b043582ae2777b0d3d0719824ec16760a8b05c5822ec1636083b1f5e826544d0a20dc9f5ec22d418e6271d075949af63fc60de30bf182bbc65da37dd1d9e8874410020d3d07de8236c1316086b065c83ae411422bc89d9ec20041a7a0dd5041a8ff74447a0a8b049d838cc19060fbd046d8336c13160b8b0435834ac1d720b011588488f610020aa9071583eac56220d11058882c045ae208b89feec200475ba0aa89beec200415520d3d107683acc172a0f930719824ec15161feb062d8256c1eb60fbd05418f37465ba3add87b8833c4198932dd86b68352418393cdd86a28abb259bb0e85069a827543faa080f057788d7241bb0801049d83cec15160c4b07d5828ac63da0ab891aec200415520d3d174e8378c1dc6087306eb8b034673a0e33049d834ec1e760a8b04c58312c19160e2b057587fac1eb60cab0515831141f7a0ca5079c831241d02270d07d44ce7610020d3d064182c941f7a0f5b046d82a2c13161fcb04358bc725d3b351d1606820041a7a271d0759822ec19760a8b04c587f2c1276086b07198320c164a2f1d855c822841251271d87c9838cc12760a8b057587fac188a2aec9a8ecc8741d662a1d07c9838cc1e760c4b05158c074124a0b4505144a8767fda0d3c990ec34f4197620ed04c58cfb410d60e330641832e2603b0d3d1f768ffb667da0e33191a8320c11b63685065c4cfb61002093b079d82a2c18960fab0515822e463db08a104d0824a27ddb0f930719824ec15161feb1576c3524194932ed85f585fac1516098b07ad822ec1a76352c9476c203c1bae3d6c9076c34f411760abb054582e2c12760cdb04998d7541c653d6d85778a7346b9a0e6f16368ac441c560d2b07958ded415160b8b06258965412760cdb075d8d4b258db080105548a2b41266093b069d82cec1e760a8b04c582e2c18960c8b071582aac15d608bb0bf5820ec14560a4512ca82b14432a0eb30fea82b54102a17f107d483a0410920929059082c641de60c629456c378c2fc6252d05228bcb615d609eb06f582a2c17160f8b049d82aec15b6352d991a83aca4a5b0aa9069e8df341c66093b079d82a2c18960e2b07ad822ec17760a2b07de83acc124634b5056a82054118a0df307d483464145137cd85c9834f41d660abb05c58336c5cc13dcd871e8f3041d0d35cd85128c0344b2a2c5494e6cf434581a0e6f12c6824cc12760d3b059d83cec1516098b05c58312c19160e2b0ff583d6c117629d506558276c10b6083b05158ac445a9a0ad5048a8a9525a9b08010554834f4789a0c5307c983ef41d660dfd121a8fb2413aa0ce9069483d045e093c4d8400834f43ffe2345055282754172a0e49075983a04486a09f1138683ef41a520f5d1c708318c610a0d6292c6c200414a60e3311a2824ec1a760f3b056a83754172a0a8b04c58312c19161feb045d8a75419560a2b055283acc1c920873074089c36436a08009d86c33cc18c52b0d869e83b8c7fca0c629e86c311415d609eb06f582a2c17160f8b049d82aec15b609330719888341d660f931606488361dc6240d1606c21bc16ca0fae9206c34f418a60e6f07de4c036155237b51588887d41a8a0945040a824cc1f52093b079d82a2c18960aeb05158291418920a2890fac83d445ea0f931c3a82e5415161feb197ac35241d4922f584cf8291415d60deb054583e2c12760adb191a483d67aea0a450575827ac15160b8b049d82aec616209329ebac2aa470ea0a8b0ff5822ec1d660de30499834ec131617eb06e2837c41f520d9506248294c1d492c7584598315c1eae26549c3ac7f2c12760933071982d141a4a0a289bdac38ac1a560f2b054582e2c1896093b04f583aec12660e3305228378c78a921b584f8837a412820d289b5ac34f41a560f2b05c58312c19b60ebb165acbb841f7934b5840082aa41a7a0e33049d834ec1e760a8b04c58312c19160e2b07ad8376c2fd60a2b0562833142fc60df10bf883ef41f520e810491821241d060ca104944c8d61a7a0933071985f8c1b260fbc921ac200415520ee30499897c47d920d3b183882b3416ba0ce904c58a5c411360f410ffa4d7562fc60c5307de4e7561f260e3294eac2aa41c561feb142283ea25dab0cc506f883ea24dab0c0104b8835c41a622b18916ace5c412c53cd58554824ec52e20a8b06f88d41251ab0a8b0665831c241ab0c0104b88b3141a620a4093aac2d541e6208f51bd2825c246ab0e2b079582a2c1896093b075d824cc1c6609e310484f956116a0e330579829524cab0c0b05d94e9561f2a2714952ac7fac117608a51e2ac3e4c1d652c5585298ad9412760a8b0ff5822ec588a08a49fcac3bc412120a2f04b28c652772b0c0106ce8b884718a0a409ecac3aa4100e0d871e1c496561bc62095174a824ca632b) (ReplayFast.packedGroup 6 0x2d4a9f4dc221c5d370f7b12b54da6e10de390119524ea6e1cda2e20954dc214c17dd329b85e989bac4ed6351a964dc22cc1a4e17e7072b823d470420c3c904dc7ffc19dd3f1b878482c241d25371b86f3830f24e370c010754835a417920e0904838942c1481351b86008b7ac12062d2b07bd8361c6fd6241b0654822a444360a41076482e7a44370ea90704835a419920b9e920dc2cf4160e0a87073d82bec182e08571c954dfae167a0a7b067d839ec15f60d97048b8e4aa5bd70d3d07de83d6c11b60a8b04c585f6c1c76096306798354a4dd70c01075487ffc4f56346b07bd8361c72d60ca90454895ac4ed63d6b062f829046ed70cc91ed549dae1a7a3b6b84a98b52a56d70c0107548272467553d6b8fff83b2418be256b86368bc0272d70a87173582bec1686085705994b9ae167a0b070543839ec15f60c17042b83df41e860b329a35c2cf414f60cfb073d82bec1b2e0917127c82cca6f57096d178049eae1f2e2d2b05a182cca67570a4105648f6ae1c120d6896d5c2aa4182a35010409838941b2a0ec5060483ea25d570d9104e64daae132209789355c3e941dca0f6506728b2ac5b960bee9655c34f41e0609630bed820ec15160b8b045d82cec75960c5306c9824cc6162091e9195c214c172639ca9695c2cf41c2e0f971c95c3df4166617fd0699484ae167a0d8d06ee825341a9a0e3d0ffe8379c1efa0e7b060b4b0ae1f1a0a409a15c37746f95242b8600830341e12094d1015c358414813fcb84d283b54154937cb9ee683aa41bba3b9904e482b24772a0d6896e5ce72c19663f4b069e4e72e5c96274a94e5c2aec1d6531cb85d982a4c70c13ecb85368bb0c1c7936cb86458cb2c1b153acb84a98257a55972d4b069e4cb2e15160b8b0bed82aec747209629265c25041d0138cb862883de251972fb107194c32e16762f109065cf34476153f4b87de8ae8c45aa0f5a93a5c3acc662a0a8b187e824cc7cc2368096a5c3ef468b20f5a92a5cd0e412e1394b85368a52e5d86093c98a5cde2c12c5214b969083aa27c970cc305214b92e68b208ba9b25c5f9c1ad217dd061e4a92e18020b3d04f683bb41c06304b0ff4830843f9a0c8c9825c22cc1ae60f1506494be2e11160bee9bc5c3c8c4081278b99c583aa277170ee505f74ae2e111a0eec99c5cf62c5a41238b8bf98374a7b170c0105bd8221c11520ca904648aa0263170ea905f4832a4127a2821044349a2e119a08ac9d45c293413460cac9945c3aa417d220c29e45ce7641ef60b7b04438822a71170e7b0bfd8d252611739d91045c22a440c234949785c22cc6e862ec3112c4ec2e574609629585c9d5411ea21790593834c411f62ac29285c35ec12f5390b92a082d5a52173a21062b4c42e10020c1506f1824cc14660d43052982914412a0ec50760820e258170c3f05ce85f7a48170d3d14e98a02e4fe60d3c9805c3e4c18920a33051482d14194927f386a18250c1f792bf3862b8395c1aae0e7b07bd82bec2ff60b7b05c38ea5263e70aa9045a8abcc1d660b95062a829145da92af386f18825414660e2505224b3ce13ae0d371811832da71e71fff1d518d6cc19660fb3060a8378c12660b3b05c58216c1076092d1d3983eb41ac525738658825c42ff60c07073d823ec18ae1fe716008c94a74e70c631f648388c12ba27b304598f18c6e862ec316008896260e70f7906bc85f6457820a509bd9c2ee41ef127b3860082cf413ea0df50fef828fc173a24389ad9cbcb465da3cb29cd9cc8d415e60cdb045a82e2c1a562b109b59c200452e209291e6a85fc4547122b38606820b279670aa904968fb4c1a9e17d7050787fbc185e374317618b00467a60eb31144824ec16760f3b054582e2c18960e2b062d8256c16360a2b15888df4c606608b5040a83ea4147a0cdd05c982924103a0a290404835b260670aa9056a82e5418aa3a229be9c7f8c183e093d05ce8207a67a70d3d045d82aec15160b8b049d8336c53a70933071985f8c5cc13ed38658825c42ff60c07073d823ec1d0e0c57059387f9c58023253040083aa41a7a2253051e82c0419ae0cdd0bee835a4192a08f5074a83954106e0d4915b28294c12760a8b0ff58326c12b60ea5050e82a0c13193253912c822ca44a70801055483aa4147a0cdd0bee835a416d20c95047a83a541caa25930478833c41a1e2b650529824ec68c20ca492c9c253c652617e30499824ec151608bb05dd83acc17262b1306f94ca4e57462d110554834f41c560f5b045d82eec1f520fbd0759831541b260df3066e828f256270c01055482cf41c462ba3047e85f8c1266093b059d82a2c17160c8b071582aac11760b1b042d820ec56220eb3077983c8c13e608b50ff2820541f52081911f1837d417ea1fef06588c3c247c71fff06b183eb4199a080106008f18c6e862ec316008938c1da20cb1059882c642fde0849186283a041c820a409271c30041d520b3d04b885fec3ff60807073d835ec1ef60a7b074382e9c14ce0c1704238279c1ad208cd07be832b4127a0c4d052682e34148231d9052e82a246cb13c63860082cf413b20dd90617832c412e2236504424fe8e4f460a8b10b08bf0a4f47093b1551824ca57470d3d10d183acc11760abb054582e2c12760cdb1ff2838ca43470d3d0491833cc1f7a3f4307194ea8e654622229551c7f8c704532a3860a8378c1266093b069d82cec1516098b05c5838ac15d617eb058d89f0c1bae212304a74cc8e12ba0e729191c2bac2fd60b1b10914d48e11d608bb07598228c10aa0d049091c2aa4562208b504ca83e5474470a4507d4837c41d89222396e18b08a78470ca310b04b08e66e2216116888bf0a70470e4f05678c08e6e862ec305ce8fc025f870f5b045d8d4b24f870801055483dc419e20ec491e1c24cc5d2a0ec496e1c5f8c1266093b059d82a2c171608bb041d888425d871fe71961823ec16622ac38603825c265870de70ff3839ec11f60c0704b8835c4116231d89861c3174487120c39030835c27e873c6107ad4bd0e5a2208ba9ba1c3aa418ae))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1f0ff1822747dad28cf877f8c664193e26f70ff1894c26e9f0c010754835a41d0e0987073d835ec140e090705c4826041791294f85ef82b7c1a16089d1acb4b93e10a231369b27c3aa410d20b6914278342c4136244f05f74b13e18e224cb04384913e7ef63cbb1dbb4a13e1d5208b314c785fa4192a0ca905838221c1cf60f7b062b85f9c1766209b05ee830f2731f09651b1b4a63e6eee27770bf68826c5e1e3f0f0684832a473b20b070783839ec1af60d6704238329c11ce0c9705b68a92a7e1f22c504bf4bc3e18da3221049e823d41bce0e7b062b8d43a7a1f0d091f4d832a26a1f0c011f4d832a411520e090484834246dee2d7706b083984441d2a0f863b82274196d220f859e8bfdc18da2f0107bd82a9c134e300f86a6825343ffa0a8c97fbc39b45e02093d07bd8379c17ce0aa704d38385c152e0e7b06bd8251c118e0c27053382d5c5f8d36f7974d89c024def0dff044e83bfa55ef08511b5c821c245ef090d07be4f3de1a7a1feb045d82eec1d4a0eb30441837ca41ef0d9506524fdde1256098b04654ddde726e277795bb8826a76ef38c5163b4adde7aee0e09171b832a27aef3f7b163b4b5de18020a4112d882f2272ef0aa907158326c12b608bb05dd83ea41d660d95076e837cc143a0f2304c64b1de18020b3d04598c62c64423cc5047a8290453b20ca90454824241a120e610764827245e02093d07bd8379c17ce0a47070b82a5c132e0e7b06bd8251c118e0c2707a38e2dc10fa2d2b0ff98374a716f0b3d045983df4604209391eb2825cc1bf209b307dc8d5ec1086367a9e9bc362c6d960b8b07918a72a726f38371f1b832a2626f0d63145483de27c6f209b171bcfdec53b136378499838cc2fc629da951bc24ec16760a8b05c5838ac16363f99045a4e0de1d520ef10704824241a120be9104d820041a7a39c71e2b8a95c12ca3d571b6b8a15c15ea0ef5061f87f8c7daf09331130823b26daf0d3d0fff82d8c11c60ce30559827fc12660d3b059d8262c171617eb072d8356c10760ec5047683db43faa08dd05668358a7aaf0d3d056183bfc3fc60933059d82e2c10763199043183614135a328b077b4a95e1d3e0c9f058f8a15a78af0801069e83d6415b23f9504574a15e5dce25c71d4b831b44f2e0965044f49e5e7d2e3597134b8b5ec53b60fb317bd8b26a6b2f0aa904f282f9415be0d1f0ff188f0a7d2f2697044f85f8c7f61269786c2823da752f0c01059e822cc64423cc5049e8bc04685608f505208379c17ce0f7b14ec839ec1af60d0705538269c1c2e0a9704cb89c041152094704638309c174e0a67062b83d1c10ce0b57191d839841ac22fc719f388f9c11fa0f7d05498b30419aa0bb304d182214195a0fb91c308233267cf0a6505cf48f9e19be0b3d1db08a89c101e087d1a93834dc13a60fb91d234bb9e10020c010554826b464423cc5049e8bc04651608f505208379c17ce0f7b074a8a7641cf60d7b05538269c1c2e0d17078b82a5c132e270104548251c118e0c2705338315c16ae0f8904e4825841cc20d611dd38bf1c173e0a6505298ad9412760a8b0ff58329417ca0cf11db08a69a774f0b3d047e83df45f8e0da31660833541da609a31f254a69e5f8e0d370554834f4173e0a6505298ad9412760b3b054582e2c1c560aeb0ff58256c1eb608bb058d83ea4194a0ea507de8311415060a1d050c83b745a4f350107594d49e167a3ec10459821e41e0a0f55065682ecc119a34e10411838b2544f0d3d059e822cc1efa0903166083ef417660f5b07d982a2c5746351097e3c2cf41166094d06a68b3ec3ffa0a8d07dc821e41eaa31ca92e3c29b4651539c7860082cf41166097f06368c884798a093d1780823d414820de705f383dec53b20f8d073d835ec154e09a7070b82a5c1152094d06a68251c118e0c2705338315c16ae0e610ffe8b3ec151a0f7d054983ee45982386105d94e91e780e2f0107bd82dec1c0e088704d38385c195208a9041789e1c6f0e326510a54de1e53760bee93c3c30041d520bd312438c22c4c420d69136d820647b163115064c82e241c7a0fc105f38b7941af632a507a38209c5af6317b07d982a52490f0c010754822cc64ca0d6907438261c170e0e7b06bd82bec1c4e0de706638289c1cce0d57047a838f417ba0bb307d98b5ec56f632a51c808a5141ac20e61167d4f01e18020ea904348f2ec64423cc5047a8a764195208a9070483424127a2f0106f383dec1cf609a7070b8231c184e0a670417829046cf60d6107308b3ec12fe2b7b043f8b5ec19662694967dc2cf4129a0d4d0ffe83df4598209831abd4fdee18da0d6e97bdc3dec18da097f14658adee14ca096505cf8e404113d2d7b90658b72a6af70c01076482584110a0cd498bdc30041c420a211e5283be26cf70c01059e822cc195208a90704824241a120a41049e8bc041d920de707bd839ec1a0e0a9707cb8b4ac1d0e08c7061382ccc7a760983109d826cc19a929bb86008f2ec5e020f7b07038221c69760ca91ded826044f160b889e5dc3aa42fd239d89a5dc3004167a08b305bd8221c152e0f9716958290419520d33043e835cc7e35233b8428892a27a770b3d1c9d834cc10fa0e929c9dcb4ac1ef62c9a989dc204c6645213b8600832a411522b6b138d8c8ec1cc20884991dc300412c20bc89e1dc3aa42fba0c6d071e8379c2fce0e7b07bd8299c110e0aad078c822a277b70ea9065482f141a660d97073d8d76e14f60e87188a835a253b70993135583bbc77360db506f78ab6a4db70ca9122d822a255b708ef060082cf43ffe2b5b04ec82f64155e088b1600826bc14ae0a5306bd824bc178e0da495adc34f460b6209b04458b00418ae0e5706ab839ec1ef60afb058382e1c195208a9122d8b16c76d6095e912dcc45412120d68962dc294c10a6385a922dca16c1d51385b9b4d8b72a50b7376b13804c16e3ffe279b06778222c18ba097e93cdc214c55953b9b86f78b66c3ffe0cef1ecdc31741add2d9b8477820bc5335259b87d4836546a01299b994d834f45536) (ReplayFast.packedGroup 6 0xc712d10c200415520b9104c88f112a443080105548336c1db60b8b0625834ac1096542187d48f6041d01442185a782f3c1c9e7bc10667520861eb60cdb076d82a2c17160c4b0fe5834ac10967800bbe0c29c418e20b9104c88e912f7837dc132208253ad7830e6f31e052f0641220a32b9e0c2004d1820e80b1e0ca02c17dd43c184d38ed7afb830e6d19af8bc045c420f7b04d39a902cb830b3d045999b041e660b3304898284c1efa34b9060b8285c1cf60d7b06f383a5c47160c3cb360c2cf41b2e0b97073d835ec1ace0c17047382db41efa0913078682bb2d9830c9d07b753306181a0aecba60c38b4f1820fa7140c8b002f183093d1ce0838b2d18308010694824a4d0020aa1146a838aafe831fe5045a57d061ef609a727a0d4d041edd77419394820a2ae830c61064259d062fb6083b054582e2c11760b3b12e75cd061eca26daa9a0c3004181a0e4d06c683e3448422cc8a6a0d5504d481754186728dcfaaa830b3d060682534438a0d8d07be82db42ffa0aeca8a0c5f6c3fb6083b061d82a2c13160b8b07c5838ac2fd60b3b078d8b6ac18656a41860082cf4169a0d4d05068383475be0f7cae20cb8847ebd6c4187e49310618020e1104c082842c8833a9b1faf511064582385ebc20c29b4127a2f011a158379c3fce0f7b073d823ec1a0e088707438301c115226db073882cc417915b8184b69b802d703395f060052e061eba0e72b9c0c21441b99538186c6837741c7a0de7073d82e9c14ce268abac0c282c1a160c35049a82cd41e6a3a39045d82aec1d760a8b05c58312c19961fcb04558362c1e560d6f07379aa02f5030d592d40cb88459bd6a818537837bc1dde096f05f78203c181e0bd70477820bc10ba4d011e5f825dc16b235ff0572823941dca0faf04378253cf0020801055482d847a020f7b05bd8269c1c2e25df07b78202414520f21062483a041f52094106ae837a29a0379011c708253c1ab20ee530805e40610020aa90638829c41b220f911e225840616c223dea080c2aa4670229c105385b806688a355f31008ed7aac03096d1aff5980614f60e7b06f3831b469f16a019b5c829c2940334610fe55c80677a217daa900c2decc4030f7b1e7f50806160e0b8722005700612524001069453006168208f8ba00c29b41279540186a082d041b89440187ce8cffaf003092906949a00610020aa906f885fc47ba16001857d82e1a800308010554825245ea137ff979f8fe624fff093b04994effe6c9e249e95ffcf7fc19ad33ff961f832a247ff0ee51a6f4f7fe6c9e331e96ffcf0fc580135ff9aaf8d1144ebe3d0094ffc30041cae2bf307bd85f8413c23eb0937fc2e9c14ce08cd05564cbfe10da335f167f4f3fe14da2f00967fc37741c7a0de70bf3839ec1ef60c5707cb8bdfe16660f33059e822cc1ea60cd31fcf48dfe167a08b304898284c4aff0f7d05a982eca52ff0b3d070b83e5c16660f3306698ba024cff09491ecf4e9fe15520f5b066d82a2c1716091b06958ac445511387f87bb825b43fbd307f86f98befc6d620bba97dfc200415520df307dd821ec18f6098b05c58312c1d16092b07758306c13560fa9062482c641d4a0829101f83a84188a17f107404f2fe12ee096d06b74d2fe6bbe080906944e2fe134e3b5f06b74c2fe158e0dc70722820925e7f345907154dcfe447e0ca8939fc21b416dd3b3f840082aa416920e1916274f4fe2fba08b11dcc8d60411920ca90600829b41c7a3d090ff38290411f60fc10603839c2447f225b07544f0fe14da3742961fc3aa47b160d0906b44e0fe18da212a941fc7f941d89303f862c820a2407f0b9506524ff7e7ebe2fdf86368b8826fbf0c6d13efcbc045c420f7b04438ab7a47bf0c6d1a6f4f77e18520e3507144d77e6f620c2a92efc2cf464be21df117b82d3243bf0c0110e28c97c1a1a0d4d1d6fc213414812adf9faf832a41a12278a9e6fcc97c1e652cdf9faf8d37e688a36211daf4e37e19662fe506314c37e1efa0b0d05204fd7e18020de10ff0829024ebf0f7b1dafc385c1f2e315e99afcd8841c2d235f992f835327abf0f7d05868b0aa6abf0c0117108e57e13c217e105204c57e167a325f13d583ccc1a9a0b4d06218380c1ef9325f927c82cf244bf0d3d0719824cc10a63258922fc3e541631385f859e822cc15a608d31fcfc3df418260bb29bcfc20244005279f84a78319410dd2b9f96308ff2a673f089d054e82b3a7b3f1ff107404b67e18b238e104944967e17de0aef04078375c3f9e0c6f07b78253c50160e9d06b2831641db632f906258212c71c1249f998f835ba713f0eb306f18fb22613f2fb11b1b4827e12660e3312058378c4e3f0b931eb84ec7e1e4208a107524cc7e101e351e918fc25b4791637aa968fc8cac1c65351f869e8a7bc16c60f63047182ffc1a162a1f06368bc041ef6278a950fc27fc18020c6d178083dec113a0b7b044382a9c134e0e1704cb820cc195208a91497824ec1f1223cf05458388412b6094d07468307253df0c6d178083dec16f6088705538269c1c2e09970654822a41de2278b149783004167a23cf04c0839041f820b0907108ca94438a094d1a1583df41d1a294f047e899bc76c2216f18e788eba42df2e6f06858c9ba5cdf0cff05d6827da4cdf3ecb1c6c85f746e9d326f87548a33c735e374f064c8fb2c6e360e7b05d38233478760e2315d7835fc175a0af695d7c2274702a0c6291d7c2fbc559e28cf0fe78a6bc735f2621122d4a6be10020ea9069e8dd3c19320f191b8d839ec174e0a67046682ab41c4609631b6585f6c10760a8b05c583d6c1bb60b3b07de8b4bc18a6252f07198a83c1d012d2f842f822747029252f862983ce41d05292f860083aa46856262106b489b6c1932089904648c9941c7a0a4106f382f9c1f820e211430839ec1af63ca504a68274c10ce0c2d15b082cb458e923cf860082cf414820d6118074973e1d660f9306194a73e14ca086e98e7c342c17dd21cf98cc8297c4dee083b05298d762759f35db07544ab3e10020d3d057a83bd4187e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1d07528f3dc1b42098cab44c2aa419660c151a80836541f520b5d1f645ca265e022e2107d783decbe12088705ba9702299130bad1d02835dc18c608a3304483acc574608bb05f182a2c4ffd608984ae9ac228113205905b75fc26d212394aaf84c33947bfe2c01062b8355c1cf60afb058382e1cea816b0984f1838547d917309858482424759e0e7b045383a9c479d6d0985ba83ed4e3e1750985c38988415f60d5716005e426562236f8ac84c32c45901690984ba8b00473b208a91c458315a82130ea904598361c2fce2781072e87f72ac130c0105a6835341c1a2c2aad04c2274d4132fb1227852826787e2c0114a55482613c60e151991508261f6a0a753404570264c427540b604c24f41bce0be7073d835ec1ace0c17047393502d0130e6f0777827bc1bae080f0577823bc5c422f013ee08cd7c1ef6325f07038221c134e0b67067393504dde2276505f78342cebe26df1995283594f5e175f1b2f89d3c41edd65f1b4f8991c415ee089d22785a7c6e3e2547105675c7c6195237a1046882d4417123a211d675bbc617de0d0b1abc90bc4d5e232a53d78ca73c7202094eb578cbcfcc5e23f992db88253ac5e35471057b50bc61aca2f3f1588825dc99e354f107b75d3c61d3a44f0aa78c3a74d1e244f184998278c17c62d7ab478c24ec16765771054582e2c3fe20bf1064583b2c748a38e1063855dc61276297105458322c71c15b71bcb8837bc11de0eef17108bc041ef6088704d382d9c19ce0e17045483d9419ca5670bcb8c37bc11de0eef17108bc0494e20f7b07b283394134e0b6706738385cace3086f07d7969c4f4e34d4107b7569c63fc6747106b1529c61dde2f0107bd8221c134e0ca91215931c2d8e308bb1bc5531c6a8e20f6eba38d4504ce815471844e89052c8e30bf9251882bbc17de0d0b21a892d447f327db105b0831b417ae0b3d045991ec416fa0db33cd851ec618020b3d21d8827d41bea08df049f832fc487143b187779e6c2fb630aa906388ce041ba20fa929108f60450162c88bcd8c2d84181e0def0477820bc16de08010600968c46c820a6f17109f7045e020f7b07038221c134e0b6706738385c1e2e0daf04a79ccc414ea097505da83394e162087104a083a041a420a4116b28e092e1630801060082aa41d5217d106e883ea41d025541131082da41c820b8906b48290411920f28b998c30041b4608a90654890ac1ede6131052089c041ac229cf04a682274141a3815046189a04120639cab098c3aa41c120b0907d78ca94f462262106b48227410323ba4bd18c2dd45f495a318721829bcfb814a31863c83004167a62a105b082bbce06209f506fa8237c127e0cbf04df820fc1e9e0e6d06ac890e2e0630bef068590d4496a23f9930908200418020aa907548303caea20c4107888224419220e6904b4822dc1b6e0877073695b441ac617db0fed82a2c13160b6b2768821c413220b91164483ea411420f95149c83ecca7214ed1840093344155156d1840082aa450160f5b046d83b6c1516098b0625835ac1d560ceb04259934499a317d106e8836c4954164d1840082aa410e2772104c882e4419ba0e8107d4822841f2a0b05071182ab475826520aba8c342ce3c20975078590d44baa24b5186658f58415160f5b140550d461a5658a118605754618da0801055499c44105e7f91043885f441ba20fa92690828541c820b412008830041c860d43140583d6c11b60cdb05458262c17160d6b048d83eec1576320104bc8cdc41d6617f9045a85f4c1be60cdd041e8379c2fce0e7b07bd829ec134e0a4107c683532ff230801055482a441b62099105c8934841f520d21045083e54a7224c9104a754e46167a0da312bc8d90474aa0d63053c85f6c3fb60a8b04c582aac11d6293904ed9dc84160a0cdd1f20823f41dc60dfd0bfa820f41bce0be70bf3839ec1af60f7b060b8219c112e09a70511887141c5a08ff07be5324618020e4314058236c1db6098b062583aac10967721066e820f41bce17e7073d83dec14f6088704d391982ce230801055482cf411660d7d04e18370c17860f7f05e79304415220db104c882e449a420fa9045083e54ac22094306a18a02c400a08db05458262c12360ceb0502839e4942156119d2a8358c1cf20c3b07c583c6c942308b504b282994153e0e5f1c8083dec18ce0a2ca608c200415520871076885f441ba20fa92690828541c820b4137f0900461ac636150402892a2dfc30d43140583d6c11b60cdb05458262c17160d6b048d83eec157632011b558cdc41d6617f9045a829942fa60e5f06f989c0419ba0f7b04b382ab2e3c36a6107218a02c1eb608db066d83b6c1516098b05c58312c19960d6b048d83aac19d60d2b0425823bc18da0def077791084105e0801055498d8410e217d106e883ea49a420a15072082d046d5617f9045a824f41f4a0a6506f385f9c1cf60f7b053d8305c134e2701352083e7ac6c30801060082aa4b442099105c89dc841d020fa9066e8348411420f95071e828141bce17e7073c839ec1ef608b5053d8221c134e0fa52330c290419520e2105a65a9864af2364118608f5841ac617db0545823bc10020aa9059e822cc1b460aab0475822ec46821fdb04c582dac13b666a105489688413220b913b9083a041f520cdd06908228410320f95149c8e954160a0c6d07d9829e41c463e41071e823f41dc60de705f3837f41cf60d7b0bfa82fec174e0a67044b83ac4155a0bc304668288cf18166a1840082aa410e217d106e892a861f524d21050a93002c54368a106ff8342c52f217db051d82a2c18960e2b06e58fe64ef8158a19b708a02ad14360a1102289ee4d7823d60b050c21647f322079069582e2c19b66bc0bb90c20041552087104c882e441d020fa907908917ae6430ccb06e582a2c189608bb051d8e8e41cc54d21840083a047a0a0ae0b290ce88414cd4521859e8385c1f2e27ab192f82b4c51f20f32b090c3564129d4121b3008fd7afc433a2104635788615760ebb05c58312c1b160f2b2d105188614e2) (ReplayFast.packedGroup 6 0xc2b054582e2c15d61feb058d831141d4a08b51a8082ce41a7208151cbb5bae618020b3d04fa837d4129a1fdea35cc2ebc81120b6f05c2836bc10a26a00a95cd27a4117562b984b790ae65e020f7b1c5f572e68882093cb65cd022416de74b998608f584820164b9a0a4912e6169a6b3906a6562e6104a3e39057183bc4aee20932b05cdee64fe8140b984d8820bc101e6f3984f7825bcca720a752c9c59ce67716094ea39cc305462757b3995b28294c573d6b39860098ce416797339840082d045609633985c68f57a86730c01059e92c6464be0b8d07c68c37c16996539ba2c9c4e4150a593986b79a4e612da355f1ca55c4e6c0b26138a89cd58041add613986b7825b4dc72520135c05b8e618de4438a71ccf7fcd4725639b98c8bc041ef60e0704439b422d4730c0129008f3fc7a7e0f7b044382a9c134e08a906548ab7c479e0fc13c20510e617de0aef06859fb641266093b059d82a2c17160e2b045d82c6c10b6083b2cec9480479fe0f7b04438e52c518a3a0506318228c1d666089070a83dbc7d922adf07ae8253c5f022b111944567663ffe0b6f250c8e8144eca0fad06518318afdb30ae3356c82dbce6320f6f05f18278c94323a0510e889162d5b30ccd2d2c8253c79fe0f7b05238371c1f8e09a7070b8e52c167a0eb507da82114518a3a051448978a41f5e5559041a8385443a22459047e82f8c57e20f7d07b7838cc438a0b8d04c9834341a9a0e3907c18c2fc184a0ba5077883e241451555985548eac4ecb20c6305918da4461fa2b110545835ac123608b507ca87fe471960fa8bb2cc5f6c10760a8b05c58c32c61f95a59a9008f3fc1ef608870454832a455be730907b783ebc9dd25a08ba2cd81641ade096d05f78ca94539e0d6504a798b246c423900b02cd6e041add405984949280419495f9986bc9a06418714f99876a829941c0a2b99075c51e6657463d10bdccc246c16360a8b05c58322c1c560c2b3c0050e661d520b7b186283dec10d23d94baccc3594129d55999c808a73acb330aa9071583ea417e25199063152666147a390b1a6c54666107626611eef5066616ea2c012f4cc3aa418ae0d57144c839ec15f617fb05c391062b533093307198897c13c6271ea94cc322c10960a8b062585f6c12760edb0719824cc561a3b50a24cdc80414c5789985158991444bd6899879d8838291330ae5047283ebc6f3e086ea04cc292c1c960a8b04c587f2c12567908ab8cc5f6c10760a8b05c5838ac18567908a58cc217446bd7319849e8379c17ce17e7073d835ec1ef60a7b06b38305c11ce09a735c093502b23308c307265a4663fe229713f0c5c466173a0c0d0776886c45e017e19849982f8c13c62ba312385d86666320beeab0cc3d6c19b60a8b05c587f2c1a562870a50cd88645c425b68a90cc3774758162198754824f477620de70ff3839ec11f60e8706039106612e20d7104988fa42d033080107bc833041af1501986458362c15160b8b0fe5834acf2114fe9840082aa41e6a3a39045d82aec1d760a8b05c58312c3f960d8b0795834a412521ff126f4c2fc47ba175e9a974920841266323506f183acc5f8649e9855d83aec15160b8b062587f2c1b160f2b3c0053ba688526b693b34825bc14de1fff05eb8303c19de0b592a7454ba612760f3b1e6a82a2c18960d990645828ac6d6554e9841796da414f60e7b06f39c3a41dde6f68b874c3aa411660e5d057f831fc173a083cb7b4c37bcb6d20b7b07bd99da61ede0d6f05ce8bc02b6d36b8106b75ada63ffe0d7505ba829d4740a080f06eb839bc1bde08ef053783bbc105e096f05eb8303c19de0f6f06b782e745c422f0107bd8221c55be5e2904a75d9a63ffe466905ac833ba8cd31fff3914909a411be093f059f832fc137e27b2a134c7ffcc8d20ceeae34c2aa41bc60c15073983d744b356469877794ea49f5208ef05378a164181e0def178083dec16f6088704179fc229f530c01075483c4411220e6904b4821dc156e0e7107ce8d202a7530c010754946a41e2208910734825a410ee0ab7073885fec180e0b37073d823ec173a6aa8a8d4c3aa4a5520b710634829a411ae0c4f06c782fdc1d1e5e2905ce964241c1d6aa9862b87f9c58027400a954d72a4186e0eb707db8b3cab9530ea90459829bc81520e5d05c782bfc1d9e5e29063f8287c173a0cb112a5820f281530def1c79825d4ce520a8f04679cca4788567299c118f10ce65217f704c782e7452957329af149e4a4562621610499838cc5f860f4505458246c73662f4307595e4a619660fb306f18305412660b3b05c5820ec74e60b6eaf14c888c1bc60c150499824ec1a760b3b05458262c17160e2b11915c8a63ffe0cf5049b8323c165e0f5f071f834fc1e7e0abf16059282288531fe30499824ec1a760b3b079d82a2c13160b8b06258322c1c560aeb045d85fac1cb60dbb058d820ec14560e6f2c2482dbcaa920eb306b790b241bae1fff3ca496324c59269c905ac82564139d69c9904d97b2415ae0bf707a782d3c1d9e44c8af64c3004167a6ac904fa837d411be093f065f826fc61856ac984778303c17ae0a6f2a6458b2670b2094ea164c200415520f71057883db4159a08ecaa64c3bbc1bde7f48a264c2f3c2f9e6f48ac64c2aa4562208091819822d4145208151f885fd26de92082f3aa45bd2671e6097526a48393c1a9e37431761832c47f46097107118868c2ff608fd073d8938c2fba26fea6a4d652410017549862e9d122aa930cb3060a82574713d7949845188582b2932b1104048f10c6d660a2905a08ec1282930bad07df5f926e5121fe3104f824ec1a760b3b05458262c17161feb064d8256c11760dbb058d8216cbf1274492c24826c481117449a0448bc041ef60b7b04439fc22b0933a0518a29412499120cf6a824ca31416de1fe5189d88842bf131fff06668bc045c42080f07bd8381c110e5d8904bb83eb4c7120a75368458e26d21234431e1182ebabb1308010554836b47f32750939a0821bc14a65689075982e54546e081507d483d241dba)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c55b5ca95152d8ab0805074082d04467554559b109f452c8ab09ad178083dec16f6088704d382d9c19ce0e17078b8ed8412ee0bad063799e52ef2b088f1faf82a3acf2b080f25ca51e56122a2760bdcac31541dba0b18b5cacb37c1add4b95b24a83e941dca0f6506729ca54105e7a95339c83ebc10de0d6f20448342c41da3f5f26a083dbc3fc60933049d82cec15160b8b071587fac1936095b058d97622f52b0b7f053f837fc7ebe7494b94ac3004167a0da304fa837d418fa0e7d2c8c87f7ae92b4d4106858873ac92b096f04179bc5414fe75092d4089f7c7ebe0dff3aa09f4541a1628ceb78addc54b5020d6ebb8ad9c54ae2b3f5f06b759c56fa2a31cf05f7835bc4fbe4b1587b78e05446aa7e48b18ac36bc170a0baebe8ac2fbcab3232a4b68ac328c1f2a0d04ba8ad69941f4a0a75055a827bc76c248e504d68bc041ef60b7b04fd8391c134e0e172b0a8253aec2b2dab28f25585615de080f04bb83164f02a0b611c709bae41b160b8b055d831bc7472529905f7902241ade082f192f9f702f02b0c6f200a8342c74720bef295c82b941f5d4015b47282fbc11ca0ae52dc29022410de0d6f041783ebcfc42325f295c92084f7327dc127a0820241a521fcb06a49406481320a8b07159879493ca0d9532cc527966a0245f928f2c394c1d6561e5871193b94175e08a304ca8b49a9dcb080106009ab941d020e41060882ac4ae816ae58600834f4167a0d210520838341c9a0e8d05c683df4137208fd064283ef41da2088305d05a396a5326d64a472c34f4ceca0ac307c783bdc1b9e0a633532831642fb63bd13cd259d9618de080f04bb8253c18b266653e3297a14d74a0a8b06459d594dacb75e936328b032eacb082f04b782fbc4e7e0d6f05b782b945fbe335f178083ebc64be0f7b3ee08269c697e4f40bb32df70466be325eb332d1e9471c23cb91d1c569967ef64ea4b532c34f415860ef706e783614893238e0be32caa1471c15c659d8f82002d8cb080105549be941a5209290724831241d0209f107d4838ac1516093b0719824cc18a6317cb7d2c28ac18960f3b07199f894126547a59d1c88b44bd095ba586368b1e2d74b2a8521d282a2c19962f3f3c8050e961c567e84bed2cfe641c560f2b05458312c2fb60ebb18a5516961d320d68bcd2c20ec14760b8b0625830ac1b9641a4b0d2db1c412c541a5849491a941a515ea585548379442894ea58417831bc954956a5870b83e5c79bd46a58400829c418e208c1139452a96101e62a4b952c35948c8a0a28b152d6294129e0d6506328399412de0bef07d7835bc10de362122905629613de0aef36928253ae14b0c01075482cf411660a4107c683e841c9a0a0d07be8210c16a60ead065682ecc2fba17cd06b98384c1ad20d890ff4574967f327900b692d049416c2097706c28e3841b160b8b055d8e8e4a53261251b9c9bae2c24b42b905f75049676c25e24bf12c314c65f95e2584009be14998a0a012812827dc1a16529923229c894844a2b10b912c34a4125240012112c38ac1a560f2b054582e2c189617db049d8336c1d76093307198ac34761a0eb2a812c3164af8a0beea012c2aa41f520e911ec082ec41b5a0e30abe2c200415520d0b198c91914ebd20d29049483b04118209f1256282a2c1c560c6b07ad83ea417720e1905d882b2c1d9609cb06e58262c17160f8b062582dac14360b3b078d828ec12660e331f218ac3416f20d14a562c2aa419965e8505d8836b41c320e311fbb83ea2998b0977062c9e314639e761933a25e31610020f5b066d83b6cac320a8b05c58312c19961fcb06958212c12524b45074059d1610026645074098d148c8a0beea5a2c2aa41092778507d458d161a52092904248392417de75e921229a51415160ccb05e59de14141169458554838ac1c360fa904749de141d9609cb05c583e2c16760f1b1f2a59916a5320beea322c7f2c1456364305458312c1e76093315288c3f2848b0d3d3a22828ac6c860c4b344c5d11615520d3d0694824a417e2084907d4838ac1516093b13b8838cc1f7a0f031e885be1612ee0c592ec25de1610020aa907b4827c44e520bb0adc2c300417020841178083dec13f609a706089bae2bb0b6cf904b794a14cb0a0bad3a5c5961616de0d6f19af8b8845e023445192f958241ef60f9737dc5fa166d727900af42c200415520ccb0fe5829c418e20d29049483da411820aa1070c8f502a50b0baf171094814e10a3a39045d94ae415160faf06659b81414e20c71058a978841b5d7085a282835bc688a4b0505b78aa14ae0a0d290bf89cf02ae0b1fcb061582a2c17160e2b07659e402960b0b3d19af8bc0464be0f7b13d58d2fc1ede297f06069970418860e4ca282c3ebcdc0a0b1506d78bc041ef60e1707cb835bc64be727907995b81666be2f0107bd83e5c1ade325f124283ccc11ea0d1307aa8ece2a40b0b3d0459902241ade335f17808c97c688a5609049e83dec9e820de707cb89eac9fd20e7b2b8c83ccc13260c5705718e17c10de0d49049487f2c10560c2b05458262c17160e2b0ff58256c11760dbb058d987e41f5e55f986898384c4afd45f98554822d46a020815075983ea41dba307eb0fcc200415520d3d063194be4116a35010752820541d6608831cbb83ea41dba0da1050e54be615aa7cf8b17cc7f94c1727cf986ca82e549cf16cf9b15c9e1e48d72335f17108bc041ef609fb04d383e5c12de0baf262082e1464be27ab06d783ccc13260ae3393c836b49e824fe9049e8379c1cf65719062b8e17c10de0d49049487f2c10560a8b04c5838ac15d61feb05ed822ec2fd60dbb2b3c87f94c172303306ca939e61d66376517c0559e6167a0faf06228344c407e0f7d04818ea12e4f34c79363c83ebc16260f6f27f48358ad8f352b9139c531e62fb60a3b05458312c1b9677c0bc3cc25bcd972335f17108bc041ef609a707cb835bc64be6fb993d583ccc13267bb8abdcc36b410623d6106385eee69e824fe9049e8379c1cf60c571c2f821bc132a0d49202c824a43f96) (ReplayFast.packedGroup 6 0x38df283683acae0db08a1075c541b61726085522c6501b6106a3f99071582cac15160f8b06b5839ac6f6547ad84008380416020ae11ee052eb611ee7c6505478337cbba943ad84a783564eb5a0bd7060797102eb5b0bd70607996b66c426df0a2d6dfc34dce979ad872882ec2b35b0f5b076d82a2c18961fcb0425906b610020c5916cf899fc1a514ead8600821841b9156ad978083dec16f609a7070b9ae044bbd4aad8489837041bd952adba469b9d2c55b0c8b042582a2c1896093b076d8897ae95b080107508b612c95b0801055483ea41ca20e1904608c0fae15b41091780542b614de0eef047789e045e015f2d869e9a0b410a24c790731829c41a060ccb056583ef41516098b077e9fa3418d60a9b045d82e6c53722f8505dc554b6ac5a280b2716514b617aa0c35049a8e8e44b0a0abb075d82e2c18960d8b07958e3848c414e2d95428e384d749562d87ad8336c1db60a8b05c58312c19960d2b0425960b2c45b0bd5061a824d474722585055d83aec17160c4b06c583cacb05b38e13c805a0b61ad60b6b05458262c19160acb1c709df02bf9b085137e6dcf34b39a0a8b07ad822ec501636b9236692e34f09a5a8cb9e6c20042faa59cd05458322c18d60f5b14059fa145c9e2af705909b154177159cd86659ed348d9949cd860082cf413ea0df5049f832fcd0695ecd844e99632dd9b0fa907c98ecfcb8ca2d85075251b3610020871053882c849a420b4107a09233415160d6b06cd85f6c16f27381073182ee41a5a096b07a68312c133548cd863582a6c17720b7905b583dac13160c4b0fed83e6c1cc67381069683d32f69b08010665835ac2fb6204504388398c1ba20805269082d0416f14d4d855494534f49a0f4d07ca821541f520eb307c883d741799514d84188328c10e20f912ac682aa41c560c6b047583ea41b726d14bd26c2004155208b53a2685f4410620dd107d483d341d0209e907a08baaae89b08010438898041b227b54bc26c2aa415aa0f9507d482e449f1a08710bfc830141ef228a9073153e3615960dcb04c58312c16d60a3b07bc87fe41cc54b8d855483854142a0eb307d48228c2fa20871073c8d48cab1b39710731596363fc6798ca2c6c2b741be5798d988592f02b31b0e2b069582a2c171617db066d8a02c1ac57e8d869e83bf411f16e8d869e83bf419fa0dc4ab46c3004169a0d4d0710880aab51b4155045a5aa361bba086d1d605ca361cda3739072658a361baa0b952e3483acab91b08c305a65b2361d520d871b255d236fe1a548d85f79923618da2f0117ef83dec134e0e17219c5c2365e020f7b21e08e52c13ed7f0d85e994c34150a0e8504c2831b476c20baf06d78a7fc87322c01103088352a61b0c6d3f069a43416de2f01171083dec134e0b6706738385c9a82089d07b75a436199a4089054e8253cfaea0b753a245f83683ea0ccd0637827bc101e0aef15428bcfc153a094f31069f5d412ee3f99210658836daea61f4a106cbf7cc7ea3d6130fa8200418020b3d178083dec127a09a705b38339c1c2e0de7227a839ec121a0d0d359c82e9c14ce0f7d052083534119a0d2104c183a04195a0d91148a58fd6175e2fdf30fa8bc041ef6093d04d382d9c19ce0e1706f3913d41cf60ba7053382334aee961f5ad0483dba83eb0c6f04f78203c15de0a9d05b78253cb5ea2f3f1fcc96dc2b5eb0b6f2e7a825da95eb0aa9056a83e5410aa0fa925c083acab9eb2f01171083dec134e419936049cdd289eb0c01059e82d34129a21c53fba83e341efa0b6d37ba5fdd618026975059e5bdd6148217fd0784837b2aeeb0c01059e824341a1a0f7d052082ac475157375b10c829d4ac72339ea1bac2dd45bfd7d75a71c829d472956d7584ba8b00418ae0e5706ab839ec1ef60afb21005a5d61bba0d8d1c1f94e045d320d830520839844d316e75bdea8282c12ea0b7516008222c18ae0e5706ab839ec1ef60afb077d85fec160e0ea707b382c5c16f60b67070b82e1ce16a09ad245a826c41b0a75b5375c8203c17de0aef04179b7c413de53b5063794a6471c20d6f20448253c9a824b14a9dac31bc8c8a529926da91004962a0d6ea6dad0ad41add75b585b09ca54105e69b4a2dac3164b17275e907175a6d610020aa92b5a83dc411e20ba907c78213c149e7795305a837daad6b0bef0577827bcd56a6c41249a5aad67ebe7599063794a648c8a42b584a7831641a5240890778912d41ede64b5a90c8b322896b0801348c83a04f18a4244a45adca54966970b584f78203c816960b5862c9ca92816b0aef3d9a83a141b0a096f06b7820bcfa6a6b811db05ecd69a6a4b351c3f9ca52966b082f219a835bcd7020976a19acf0fc12ed7d359e5f825dc752a0baea69ac31bcf86a50d5271a9b8d4a26a082f389a924d6ae2a08ceb89acfd7c129d5135862c82fbc1aca52993cd28358adc6b5dd5394a538d618020b3d3c1a970d418b2082f06b79775417de0b6f06b2933c4aa827dc0be1ac2d84e0695c3584178253c4db6440105f783dbc539e5a08bc1ac27d41bea6835841f90f543fbd703595428bec471c2082f27ea87f7c18da6eb8a7eac253c1952223f05f78e63c1f5d7bd5a05c9d4541f9209ef322a825bc105e7dd4a1eac39b448717dd59fbd92d52bbab50d52dd25b756d5aa53553ed282004af720c7105e887f44cdaa0a8b0bed8258c6f160cbb075d8262c18962a85046583cace1a966d584008322c1e960e2b386a5ab561002090b079a8e8e47a6e57b9045d832ec1d760a8b04c58312c199608cb0795831c417a21fd1386ad00941d0150d5954291d541e6a3a39045d83aec15160c4b066583cacf20147559bff9ae92f6ab08a1269056d561b560beb1ef252d5676c26d5526aa54d5619960dcb05458312c147661a4b6aacb884ae294d55a8aa83e941dca0ce505779a5541a166738b4aac2fbc1f5e0c6f184f54556798a0c6f372a505561e360f8b061d8358adcab0aef2e2a94954eb022fb135ca9c9544fbe0bef227883dbae4ab2d1f04bf5495616de0d6f210488ffc7bfd)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bff07218a02cfb820edb05b79022418964b5121a88212c7f3279012fe69690e1552094306a18a02c1eb608db066d83b6c1516098b05c58312c12360d9b04dd821ac19d60a6b074d82aec10960db926a683b542faa4f990fe99d13466e217d1073983d741f515b83b8c1836fc18ee0a4f05df837fc17fe0bdf070f83a14d30609b1062c9080c135a2e6f05d69c6f2d30709f704b69c232e3070d0b06b28375cf906728327418e52c16ed4e83a9569da0e1c8609771e5f8deac1ef60b7b04d38385c89717283860082cf413ea0df524815f20e1b0a7883067a8223c16be08bf075f9c40c93997883af81839bca55a0e433ee082bbc13de080f388182dbabe070d5f04ef8377cce05770385fc831bce605670386b283164a55a5ea53581ca02c62c2091ab981c203c18020b3d3f01833d413ea0df5071b822fc1d7e49cd05df8342c820671032481ce1fc4871710386c282eb418b2552ca081d600c1e9d7e0385779100c13de0dd704a79180c72960976a301c26c41b0a0c593101826b4175a59bd20445880e1cde4203ba01958b4c45a0bef140596ef2e8070b6f0736966f2c8070df12daa5100e1f9209ef34015600e15de6803b8be837bc105e096f34be8effc1c861fcf39fe826b45e022e2107bd835bc12ee09a7070b9f704c97173fd8737835bcfb82080f1db0825dc1bae42fd05f782dbc1a16280b07ad8336c15b60a8b05c583e2c1b560beb049d834ac15760deb1fcc97f347a1e0f6f12b583dec110e7d15065497b3412120faea17ec2fbc101e0b6f06858a02c1eb608db066d82b6c1516098b05c583e2c1b560beb049d821ac10360d2b055d837ac7f325fcd1bef83004d91a0f6f07bd82dec110e7d150654822a41f125ecd07d783114161239010520821bc1a420a532f3e5a5f61ade497d86369ea02e2fb0def0417825bc463e0d6ebf3edc9f41c615e7d96c28ff2adcfb08012e32950041d01567d846d8336c13160b8b07dd82aec5d220eb2b93ec2a841051527d8fff9f1f411160ceebe3ec7ffc19de0faf0437835bc10ba082f229083dec1b0e0c0f0636942b2e0fb091b058d82a2c17160c8b06159bef671c241aca7dec3524132a26e1051459ef6f8ca6dd4a3ded66f416dd7bbd979c8c97ab77b0bad062c938b2977b2b11054e838ac1516093b0499838cc172608531b5a5d6f6153a38e116cf95864ef0a2778acdec29bce37969bd87d1914b2937b0d0b339e5c6f6ed7a0a0b07ba8222c5f16673d04778390cfb8176bdb35e839d4e57966bdb25e823bcfb820bd306858390cce7972bda0849e2f41ef60bd3068599cf416f609a7070b8390cd48164bd84779d99417dd78bda08483dec87820beea45ec3a7450160f5b076d82a2c18961fcb04258e3841a521ff13c6259cf611de0e6f0fe7831bcd67b096f259edf4f41f4a0d650537820bc87597d3d84f7829bcea796d3d840082a74b4d9753db89e82a141b0a0c0f342e820bc76c2785d396e5c4f618020b3d06d1977741db20bd904eb85fdc3fee0eaf06c083e0414fa097d35ee832bc181a643d2e1e83dd4987a4108ae1ec368c5e024c3d87bd8269c1e2e5c8cb21ec2d84e07a0b5904089b9d4153a0e4eb81ec39dcafba09b5043a839d41aea589d126482a748b6957dd978083dec13f66f1d07e483042d7bb73dd044e9b9d2e7bb099905ac835641cee749d072757776c5ba0c0f276e5377610020aa9348c834a49bd20928bceec38ac1a560a8b05c585f6c12760cdb0719824cc17c62b0d23cc53b761bae45ad04cc82d6415de0977040796274e93a4a9cb96ed7a6458026218b16ec2d841bae0aef060796374b0ba0c0d3c6e83dd41ab2679cbc6ecff7ccb3958ddaaae9fd745c427bed04a783164e93a6f9cbfaec26641eea0d59072c89e0482125f9d074382e1c1ef60e7b057d82dec1c0e09a705b38339c1c2e0de706ab9fc741edd555d840082aa41ee208f13e2e83dd41ab20e5913c0904241bee0e8705c383decc16a0e7b057d82dec1c0e09a705b38339c1c2e0e9d06f38355cfe3a098ebe2edb9d45c427bed06fb83a74131e0c0d32ce511761ab25c40bc2ec2d646abd585da42e9a17616b20976a42edb9d45c427bed35c0829dc1d3a0af6afced1274b1396f9d87b783034cb3a0f7533cec39644f024109074382e1c1ef60e7b057d82dec1c0e09a705b38339c1c2e0de706ab9fc72cb3b0c0117809d424dcea2e2107bd8381c1a0e09a705b38339c1c2e0a9729a096fb459920ddd3db682184148209c1227652a768b5a0f75208483dec16f609a705b38339c1c2e7a70ba4ec3a74893a52991c70512761d3a5299225a5627617ae689d84b7831b4e13b094f06ac8b884105e7becbf8ec300486da08b2b78edb9d4129e5b1d178083dec134e0f17394a56c76e63a0f2f2e20916b2e63b0c01075482cf411662e21178083dec134e0b67067383c5c152e7bed076c837641b020a7d04be9d424e03a47ed0606920741b1a0b6d166482bb41a1208890649835a41e160d7304b985f74127a74c105f3835ec1bf60f47043382b4445660af9079683ad4b2d9481d86d196462e03b5fed059491fb41b460c0d2e4657fb61b4647ed06069c46459920e1d2c8c51fb6113a0caebdf6cfd7c8b595bed860083aa4167a08b306e0829041f1a086107d08ce7c181a53413b7682db4998217fd07be8260cddda17dd06b482fa41d1274c104b98324adddb3ac1329083ab2eddb0ea9059e822cc1bba26993546887c458226521148582ff41c5a0ead05f482fcc1312596d05d9832d4933144ed859e822cc571664b51e448a42c123a093d3a6085ff41bce097307be839ec1766098320b68b1d2f6db0b3d19cf8b324a6823c8906c685ff443e1436d8606935043fba0ddd05ee8b32462120bb306e08224c1311596d8754830f41bce0e7b07438311c8b49416d84598355411aa1ff3275689a62ecdb09ad3504559b6155209a904e89e6b2f4db0c5d04a7569b68c8a529916cf8e384129257c50740509b63ffe0eb329048385471be6b0907d682c8c16ba3629151b561b61946) (ReplayFast.packedGroup 6 0xf5b046d8336c15b60edb05458262c17160f8b062587f2c10360d2b06f58212c56220d49040082aa412520a2906a083a04114252f306ca83ea41be20c4505298ff2aa5e76d73150258bce10020aa90404828a43f96082b061582a2c13160b8b071582aac1f561feb045d832ac2fd6089b072d836ec163676152eb982b54172a0d952b3983acc1f52473905ae8204c8f2a0ced056082032bae7667305545b5ce1552280b07ad8236c19b60a8b04c582e2c3f96091b049d8206c1a560abb045a8d404102a0eb3180583ea2ace708093746599ce116a3501197a820541d6674ad3dca83ea2a4e75c6516c28cbd284e70a0b05ea830d4126a0f351d1c8961411760cbb055d83aec1516098b05c58312c1a961fcb05f58232c10360d8b079582fbc1dde0def259996cccdb6609b105ac9bce4797e0d6f04b795ab4d9816db3ae599b9d4856609771c709dacc5e020bad07bd82dec134e0e1706b7825bc811259bd192f832749e8176b3840082aa4cf7a622d2296829c418e264ad27e9826a41ed27e7ca159c26b418da4bacae59c39d44f020d8705c383dec15f60e1706ab825bc946609ad25d69b64cad4a27ab07369664c10de0ae304c983ebc12ee0b6f373e94352b6676121339c9e24a96670fa304b7835bcba6667393e99c31b494655d33ac998f2fc12ee5fd305ac95ab41ede0c9d244c564ce10020aa934de988b471c20a710638992b41ed23d813ba0538ce10020d49395287fc410120e81062282284f6714a33afe9826c417ae78932119c35644f02410905c383dec15f60d57063787f3c1bae080f05778253c1ade7d131c5f9b64c4f3e63d2afe9da17417ae7892a7e9c20041552338106e8950828fa70ccd29e99bb8c1ede0baf38c999232a7a70bad233158f4e18b20c6d073791d4c175a4089385683dec16f609fb07238269c1c2e27ab2b528c97c13265393057193d0410de0c9d06a493fa44a0a59ad16cf90264e0fa1fcb041582a2c13160e2b057587fac11760dbb34699d24ccb0a6315297c98be453f968d384da835d44f02098705c3835ec15f60cc706ab9648c1f5e61e5297c917e28ea7525304da835d44f02410904c382e1c1ef60d7b057d82dec13f60e4704d38385c4f5656a506638355c64be4d932c919b64c1ede0faf0437832748cc652b906a493fa44a0a59ad204c95c64e0fa0b6f30f28398aa4a7749317108d114c8a650d52b16988b4ddc65f2d318a5914e16de70ad19af83dec64be27ab2b528264c8ec65cb907b7821bc193a0d4912828b67cbd0a0c2b054582e2c1d9677c13ddc98c52a727385f2e5c8355cc0022780aec9c312441ed6d93870b9924a9b270e7513c095a944f560b871c0c88dfab3270ae52b529648c4f557193860082cf45fbe2f0107bd824f4134e0b6706738385c1bce0e7b05d38299c119a57750726829841b1a0b8d052082db4e2456c9385bd8269ca4457493bd11827bcf1256493ab528e17c4f5578938fe7839bcd127609304b78ed84105e5138b049c31bc12de082f25f1826b45e020f7b05bd8381c134e0e1707cb94c4c1ade560104bb54c4e13620bad2e89835bafa270b611c5f5744e18020b3d166f8ed7cad4a27ab192f82d8415c60dd731098333c8ec6093d32909d4241bce0be7073d835ec18ae084738528270417820e4d05c683df44e8278c0b109c316415de408927a08203cb972093d064e821bc1bce6e752491831941a920e7b05d19c1f412520c570fe5820acb2460a8b04c583ebc1c5608bb06dd94be493c94be3a89c835bc1bae080f3ef150f8e74c2303ebef1db78cf6465762b6f1d9d8caec60fc9057797b8c12ee0c5930f199ef449825ba51c709258ac3c70e4332b19d48cd7455ee384bb9bb8e18b2622d2b1696ef4e9c663231c708322c1b160a8b05c58246c1b3617db04dd834ac1d360abb27b15d38e19960acb04e58372c1516098b07c58312c1c560a9b045d82e6c1b760f1b051d93d8ed6463e41073155d8e92fa094eb3b1c2bbce6c54763859e8244c181a0f7d06219ca32e6c77d632eb18316412ed43638428901b2fac74d632eb1d92348242094ea6b1c3f2412ee456332b1c2d84c9194563a8b199ef4bbaa50d524b1cbc04f77a6ba2a8b1c390cf4c60c6d178083dec1c2e56a513d59448c1ede4663864e9148af4c76ba336318332c1d960a8b05c58322c1c560c2b2c3197002d8c70c710fe882f44cdaa0a8b0fe597a14b0c70b6f07368cd7c5e02344507bd83e5cad4a27ab3091972e410de0c9d06a483dbc607e0ef116645ae8e10021fff2dd28bc045c42344507bd82dbc1c0e0e1704cb8ed7cad4a27ab29a0972e4127a65213a848cbfc9e820ae304c9821bc1bce0be706a4839ec1af60c9d062b8211c8f4a5e85280c824a4b24670a50545820ac18560faf0720838341c56095b05ad822ec13160b8b07408393416960dbb076583a34171a62f9050e8374cacda08f304ee5ec8e18ca0e65293e5ac8e1a7a0cfd17c292bd4116963238538831c467020d9107c8837447a8175238651820c4e6420c70a291d4064ae0a6fbcac91c2cf4abf208b2a491c24d49fd17123a55683df2a247290b11bf5848e167a2f7f06698315c1efa0e7b07018379c1c9a0d1d071e5e88e93860b610417831bc84460beea911c390ca682259ea111c342c3f9e09ef05779508c1add742386c294f0aa847782304b79a70c76c1782384b79a70c1bae080f39e1825dcb7860e6f35e18316416de0e6d259e8b8845e020e43245e97d02b7870d6535e1c253cc8820b6eb9e1c25dca7870bad07379435450160f5b066d83b6c15160b8b06258332c1a56084b2e925a70e12da355ea4e1c20bc3f9e0d6f060082cf4ee065b832061833d413ea0df5071b8223c16be08bf075f87fbc939a0bbf07a79ca0c1d0a0bad068592d4486a23f992fe69f6c4b486689d04b2829941e3e0d9f06368c0e281876f4304a788c7c12ed6f4384d88361417de0d0b063782bbc10026543064082edc57fe280b072183d6cfb820a8b079b8252c19960bad23d65950e1cde09ef040782ebc129e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x86f1e1f8b00497566bab3dd582ebc1caa2b0b044a895caf75743ab07d98bc2ad75738f307d752eae9a922c0cb9d5d61b484da0cb321d5de5241d657dab840487f8c1266093b069d83cec1516098b062582bac2fd60a2b0762837141452314307249cce2bd57085d2d955baae1bde7b2b0637827bc15de1fff325582cd485560c37051b83c3cde560edea155c826c181e1fcf06eb839bc101e0bd73145592ae3ffe50ab0742833bc17ae0a6f06079f22aa1570bd706eb8826c181e572b3795c2c3c1a5e0f5f2d9555cae3f9e0e6f040794caaf6570c6d104d56cae11de6b2b853798a2c7ef6532bae9583f241ade42cb33c5574aec242652b06b791ef488ba094eb295c3334d5960bd306b78253cbf960fa507b28339410de0faf3b15825dcc5924e82bb15c2aa4175a4ecb1fef94ab450160f5b046d8336c1db60a8b04c582e2c18960ccb048d826ec10d6081b069582aec10963f9931469e4046a0208b5075982054dd995fcba0e582eb4af960b613a1155f2e5c426ecb07218a02c1eb60cdb076d82a2c17160c4b0665834ac10963f993c8097f34b4864acb39818b00418ae0e7b058383a9c1952568d04545072e12ee62c921ba9a8e2dd9765ad3df653b2e86a24b5104ca8fe64c6464f8b2d219c272d5976739202552b2ec62a085121b196634df9942cb853782bbc13de08ef31459892c12ee0c593ba59232c175a552d31c55232e16de0e6d2cde9012c17a60d65359e97fccf7e65bf2bba5c3e941cea524b05b7839b4b37a2e2117808cd7c16c20f7b2ff98269c17de08e505728c97c10de0faf29a0826541ede08092b25832749132707d373a94ae43f960ba30545838ac93c9564b86a48327487c65e8527de85f441516081514785492e175a6ee2b125c26c416b2096d3a25829d412ea6938ba25d012c1aca5f8b05b09ae0416f60f7b054e9b9d450163af933b45012e17de088b251957e2e1aca768322d653e2e3fca08b5358196a32cf177d8b07d2828d41aca096f04f7823bc14de638b85f78222cfa657d8b84b7827bc14de788b0577823bcf916628b3345826641eea0e7505ac825dcbd160bef0636908cabd170bd338819080c16de09ad395e59a2e85160c592a4682f4ce206420305b7826b4b379628b8685909ca85173a0526455f22e150a0d85342e9322e12ee0baf1e5f8afcc5802394abc45c2d84c1160b5904b69ae0411de2e20b045d1c2c150a0d7505ba829d4740a08ef057797fcc8215470b85778ed8412ee08ef062c9f82c1eea0e7513c083a1c1b0e0e7b07bd83a9c16f6410b05e98342ce2060b6f0736926f41c8648bd27a05042ec7a60beebf05d7fcc17de427304459a24c156a08e50572821bc1f5e0c6d210582eb4a1aa0e4323e95082e16de2f0119af8b8841ef6325f04fd8391c134e534107b79802c1a920c9d317990052c0170d49064e98bcccec95ff385e98342ce2060b6f07368bc04ea7a7bf387bd9b24ab7e70f7520845afcec51a6d72a5f9d4fcc153a0beea9f9c2fbc5016) (ReplayFast.packedGroup 4 0xd0b214d54a6e18ba0811375550a6e1f920d65047782bbc3f9e1fff06778375c1bde7d6b078e9ebac19b60b8b06958ac44be36685d238d57c6e1e3a7aeb07ad83b6c15160c4b367551c6e14de0d6f04b7825dc797e6b2b078e82e7486d67aeb07b78250c1a864bf307ad8236c19b60adb1d7c821bc1516098b05c583e2c16c20d4b0fe5836ac1ad60beb048d8296c127609bb0435833ac1a560a6b055d837accbd62b1122f58b0341f5e401b05d78e81417720e5514ff8b004561617e5058a97e641b5d401ba6f5836e46e2a0eb304f1828cc97d63a7f05f882d7414521fed07b652fae15aa091505028be0418620a49158287fc414514debaaf582b54a5d555ebad75822d2cbd7706d0400517ae85d63143040082aa4d7e66d73056a82654172a0d9518f982ee41d660fa905a08378c60e66402bd75ca02c86d55aeb9d3f821541d6609e31bb254bae1c2a337123b550bae10121fe3141f953aad9d70ccb0fe58212ceb7954eb87ad8336c15b60a8b05c583e2c1b560beb049d82aec1bd65eccbfb5c2f5c181e0def0777839bc4136096f31b551dae155208b5050a838541f520eb3076e959f2c6d77a6d2d9550dae1aca5d6abeb5c25bcb6555d6b85e98342c41360d6f06f7825bcd6560b9d053783dbc977a6d3d3b36825dc16b20d0b06b291914a5320f6f3cee8ac449bba0b613c358e814518a54712d4c824ec1a760b3b05458262c171608bb05dd836ec10b673aabc35d6a6412760a8b0575822ec9c66)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x32f92a758262c1f5e086b040d82c5411ea0e55302d821ba96b70aa9075496a6446aa093b079d82a2c18960aeb0ff5828ac6df27dab07d783114162a08f513aa839541ad2086f05b49c16abcb708013e2d96a6446aa62ad1e21834ec1e76098b062582eac145636f926a482d043fb17c5b94058236c65f254eb04c58b03410d6081b302d5e16e16c23af91b7c8a02cf131705b87d48294cbb25605b8529949ca80b70dd70777823bc105e0c0f0fff833bcd7360bd706f78ed84fd356b9b84b7835bcdd56529b3164839bcd3360e85041783bbc3ffe0cef060782f5c1ade0def33c55a66e105e0eef06f78303c41360bd73f4dc7f3c13de0dd705778203c12de0d6f073797aacfed631cf214d82fbae537) (ReplayFast.packedGroup 2 0xfe78203c18de405b078e820bc17ae0c0f0477825bc1dde09ef0fff833bc1cde0dd705378f66ce3b67e9b073f85f3c10ba729b0bff5c76e150a0e8504c2836141a6a0b3504ea87f54146a0d6f042e82e7476c20aef06f782fbc1b5e0baf1e5f8253c1ede0b5914ff8b004bcb6785b21cc883542ff60c07073d823ec1d0e0b2725ad8a02c11b6)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b45 : f 45 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 72, 87, 90, 108, 113, 123, 168, 193, 207, 220] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 220).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h220 : (2 ^ 220 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h40, h65, h72, h87, h90, h108, h113, h123, h168, h193, h207, h220]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b36 b43 b45 b54 b56 b61 b84 b96 b103 b110


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof (Packed33Bank.R1.main Packed33Bank.L1Proof Packed33Bank.L2Proof))
