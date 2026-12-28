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
  (∀ z ∈ ([(59,false,true),(59,true,false),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(59,true,false),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (∀ z ∈ ([(31,false,true),(59,false,true),(59,true,false),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(59,false,true),(59,true,false),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 141304224555201)) (.fork (leaf 141304358772929) (.fork (leaf 4292891) (leaf 4301323)))) (.fork (.fork (leaf 4276483) (leaf 698225385127853240133640929290)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 250) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 955748349207967563039883952259)) (.fork (leaf 87420906365063) (.fork (leaf 1015176725534081272640691126410) (leaf 99516071190661)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 123318403422882320981590152) (leaf 123318403422882320981606536))) (.fork (leaf 4473241) (.fork (leaf 4473219) (leaf 130)))))) (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 4227441)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 121506572230797)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 145080544100152117189804192) (leaf 145080544100153216701431968))) (.fork (leaf 154) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4489627)) (.fork (leaf 4489617) (.fork (leaf 4489723) (leaf 118207768879239)))) (.fork (.fork (leaf 4497955) (.fork (leaf 121506572230805) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4358499) (leaf 876496006111077417330701516834))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 43433863536647)) (.fork (leaf 4260209) (.fork (leaf 4268551) (leaf 40133315338245)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 69826572574767) (leaf 70927023743041))) (.fork (leaf 64) (.fork (leaf 111225898279994892218925104) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 935920755438411884356153589818)) (.fork (leaf 3959644179) (.fork (leaf 122) (leaf 26)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4424089) (leaf 62129856700463))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 15944059559941) (leaf 35736342732817)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 25840603766799)) (.fork (leaf 35736342749201) (.fork (leaf 123708011454621) (leaf 123708011454623)))) (.fork (.fork (leaf 1925179) (.fork (leaf 62129856897071) (leaf 4358523))) (.fork (leaf 4276579) (.fork (leaf 4235779) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4210971) (leaf 98)) (.fork (leaf 4292987) (.fork (leaf 4210947) (leaf 40133315338247)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 2) (leaf 67627415068771))) (.fork (leaf 67627280851043) (.fork (leaf 4440501) (leaf 4465183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 89464347826477860678582280)) (.fork (leaf 25841275035655) (.fork (leaf 100949364581849158054887438) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 43435608825863) (leaf 91277957943850287122169894)) (.fork (leaf 69823350956079) (.fork (leaf 152334099125939478508273848) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 226)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 139105067245805) (leaf 4424161)))) (.fork (.fork (leaf 4440525) (.fork (leaf 129361999467265690067828876) (leaf 128759233702949702855835786))) (.fork (leaf 4407727) (.fork (leaf 4424109) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 152334099125940578825207992)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4473337) (leaf 4473315)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 4538779) (leaf 4424081))) (.fork (leaf 4563499) (.fork (leaf 4555259) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 4555201)) (.fork (leaf 4506001) (.fork (leaf 4530727) (leaf 4538849)))) (.fork (.fork (leaf 4522465) (.fork (leaf 140202833862815) (leaf 139103322218701))) (.fork (leaf 4424129) (.fork (leaf 122608365592731) (leaf 140204578693311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 123709890863261)) (.fork (leaf 13691805772) (.fork (leaf 124808194449539) (leaf 124807791796355)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140204578889951) (leaf 4358441))) (.fork (leaf 4342089) (.fork (leaf 99135754527527676485877768) (leaf 4489665))))) (.fork (.fork (.fork (leaf 139105067049149) (leaf 13087637548)) (.fork (leaf 112711552868493) (.fork (leaf 139035177055746581992079500) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4276521) (leaf 89464347826477860678565896))) (.fork (leaf 4362575929) (.fork (leaf 4276553) (leaf 83022322917507)))))) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 62129453998121)) (.fork (leaf 47834058006599) (.fork (leaf 62127843434569) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 120900256527653245146988680) (leaf 122606218076311))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 83022725570691) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4440475) (leaf 87421577519247)) (.fork (leaf 84122371432581) (.fork (leaf 84122371432583) (leaf 106114751783057)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 124527476834463938610626700) (leaf 4440477))) (.fork (leaf 1974385) (.fork (leaf 4292881) (leaf 4276505))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 84628054252196339615170568)) (.fork (leaf 47830433718279) (.fork (leaf 4211043) (leaf 4358513)))) (.fork (.fork (leaf 4211067) (leaf 4342033)) (.fork (leaf 4227345) (.fork (leaf 130304812884133) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 108312969388163)) (.fork (leaf 128108608643271) (.fork (leaf 137825513366366805143617672) (leaf 112713432342661)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 132386453901671256282153110) (leaf 127005875364007))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 125905692565637) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 134705544192197)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 4309321) (leaf 4334095)))) (.fork (.fork (leaf 4325657) (.fork (leaf 13745036271621) (leaf 13745036271623))) (.fork (leaf 130307497681093) (.fork (leaf 4227353) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852209159)) (.fork (leaf 35736342749209) (.fork (leaf 90068884532266470469812234) (leaf 59927477723179)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 4210991) (leaf 111225898279995991999184944))) (.fork (leaf 112710479126669) (.fork (leaf 15944596496389) (leaf 47830836387863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 792320313167227029817276104736)) (.fork (leaf 34636696870935) (.fork (leaf 115457138711701987074490430) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 61027123585063) (.fork (leaf 88255274414894044026257412) (leaf 68723839311925))) (.fork (leaf 68723839311917) (.fork (leaf 4243835) (leaf 4243749))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 81000834017446539126980612)) (.fork (leaf 68727732019293) (.fork (leaf 68727060930605) (leaf 4456849)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 105181121531399715726917660) (leaf 4243805))) (.fork (leaf 4243797) (.fork (leaf 97) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 110016824868412175078228012)) (.fork (leaf 4325697) (.fork (leaf 4309361) (leaf 21441483431939)))) (.fork (.fork (leaf 4227369) (.fork (leaf 64328209031205) (leaf 4407755))) (.fork (leaf 4456855) (.fork (leaf 4440451) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 4211047) (leaf 84628054252200188107194376)) (.fork (leaf 67623924883483) (.fork (leaf 67624193450011) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 123709085524113) (leaf 13422362635))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 131177380490087439629828242) (leaf 83418980840616371454885892)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 68727731888189)) (.fork (leaf 35738356146207) (.fork (leaf 4227393) (leaf 4456897)))) (.fork (.fork (leaf 4424117) (leaf 12645390409731)) (.fork (leaf 4243757) (.fork (leaf 140200686117047) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 55528088969221)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 67627146567723) (leaf 4407735)))) (.fork (.fork (leaf 4489615) (.fork (leaf 106115288719513) (leaf 145079400388508748315492512))) (.fork (leaf 14698315828) (.fork (leaf 14698332214) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003542139035)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 106115557138589) (leaf 106115691372719)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 100615985504407) (leaf 139103322218653))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 125907840311429) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 86321394720901) (.fork (leaf 4227373) (leaf 4522433)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 143871470688569400049107100) (leaf 125132013540254747425161358))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 132384387839312852956790934) (leaf 103915996995733))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 136904298930329)) (.fork (leaf 4407719) (.fork (leaf 4407711) (leaf 4211023)))) (.fork (.fork (leaf 4211019) (.fork (leaf 13087653934) (leaf 139105067245789))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 140204444672183) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 135802505322647)) (.fork (leaf 40134925950981) (.fork (leaf 40134925950983) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 4424185) (leaf 100949364644900102929465414))) (.fork (leaf 1171471) (.fork (leaf 4522393) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 123709622395033)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 4424169) (leaf 4555257)))) (.fork (.fork (leaf 4506089) (.fork (leaf 4538777) (leaf 17248559281))) (.fork (leaf 140202833862871) (.fork (leaf 10671595675) (leaf 4473289))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 149311710749391465442230478)) (.fork (leaf 14362894422) (.fork (leaf 13423370312) (leaf 136904298930391)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 142056975131983386175389846) (leaf 4473303))) (.fork (leaf 48934106505241) (.fork (leaf 1777753) (leaf 1368103)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 149311194236051052899713198)) (.fork (leaf 1957999) (.fork (leaf 128759233702948603344208010) (leaf 4407807)))) (.fork (.fork (leaf 4407791) (leaf 4407723)) (.fork (leaf 106115557138605) (.fork (leaf 1302559) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4260127)) (.fork (leaf 4210975) (.fork (leaf 86441664369572614550765582) (leaf 46730922074117)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 4362575905) (leaf 46731190542357))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 134702859460787) (leaf 122713866609000723063652486)))))) (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 14228676692)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 135802505322675) (leaf 1286173)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 4473269) (leaf 1220629))) (.fork (leaf 48933972287513) (.fork (leaf 4309323) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4325755) (leaf 8657575969)) (.fork (leaf 35737953443865) (.fork (leaf 4211071) (leaf 33538124898341)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 24741763391493) (leaf 1941613))) (.fork (leaf 2072701) (.fork (leaf 136905775554777) (leaf 2023543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 4522493)) (.fork (leaf 4407703) (.fork (leaf 4506061) (leaf 4424141)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 126945623549545180858433668) (leaf 122109329903209914249134212))) (.fork (leaf 4456871) (.fork (leaf 4424101) (leaf 4424085))))) (.fork (.fork (.fork (leaf 1646665) (leaf 119691183188135269071143044)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456905)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 12953559217) (leaf 12953575601))) (.fork (leaf 1450033) (.fork (leaf 141303956119745) (leaf 13087473688)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15369789635)) (.fork (leaf 13087334531) (.fork (leaf 13087318147) (leaf 1990851)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1925315) (leaf 1597547))) (.fork (leaf 15033983072) (.fork (leaf 1597627) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1597459)) (.fork (leaf 1597451) (.fork (leaf 15235309731) (leaf 124808731320451)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 1597507) (leaf 4440547))) (.fork (leaf 4407779) (.fork (leaf 4473271) (leaf 132386453901671256282251430)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 14362632278)) (.fork (leaf 124806583574659) (.fork (leaf 124805778268291) (leaf 124805644050563)))) (.fork (.fork (leaf 128108474425509) (leaf 128108474425541)) (.fork (leaf 4505989) (.fork (leaf 4456953) (leaf 4522421))))) (.fork (.fork (.fork (leaf 125906229436549) (leaf 99516339626117)) (.fork (leaf 136905641205941) (.fork (leaf 1761367) (leaf 4538755)))) (.fork (.fork (leaf 4555235) (.fork (leaf 86322065875085) (leaf 4424189))) (.fork (leaf 4424093) (.fork (leaf 4489629) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 4473239)) (.fork (leaf 4489727) (.fork (leaf 128108608643239) (leaf 134702322573477)))) (.fork (.fork (leaf 4440571) (.fork (leaf 136617030286625992909299906) (leaf 4424133))) (.fork (leaf 4424069) (.fork (leaf 123710025212121) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4473221)) (.fork (leaf 109961363914776) (.fork (leaf 4456857) (leaf 10939990040)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 79187223900077411688054791) (leaf 43432789794823))) (.fork (leaf 47834057990151) (.fork (leaf 22541666164743) (leaf 4210951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 1253401)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 140848787191137255437123730) (leaf 123710025212113)))) (.fork (.fork (leaf 4489725) (.fork (leaf 15369789603) (leaf 15504023779))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 4489695) (leaf 4473299))))) (.fork (.fork (.fork (leaf 134702322573461) (leaf 131781917195880447467733156)) (.fork (leaf 15504007331) (.fork (leaf 4407767) (leaf 4407763)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 123709085556937) (leaf 123709085556881))) (.fork (leaf 4227401) (.fork (leaf 139035177109789777520525452) (leaf 56631493189671)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 21442960056323)) (.fork (leaf 11677425710) (.fork (leaf 17043571204103) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 56630687899719) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 61029808365639) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 14227767355)) (.fork (leaf 14362001467) (.fork (leaf 64328745918563) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 4211031) (leaf 99135164195684672269221896))) (.fork (leaf 40133852274697) (.fork (leaf 35736342700049) (leaf 14362001475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 10201096216)) (.fork (leaf 548923) (.fork (leaf 548883) (leaf 548875)))) (.fork (.fork (leaf 54431396159491) (leaf 54430456635395)) (.fork (leaf 4309289) (.fork (leaf 89464347790445215167578120) (leaf 14362001443))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 483363)) (.fork (leaf 286739) (.fork (leaf 286731) (leaf 54428443107331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 59930162520101) (leaf 8523833451))) (.fork (leaf 117659421818926) (.fork (leaf 117659287601196) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 11677884462)) (.fork (leaf 14362239062) (.fork (leaf 14228021332) (leaf 1335411)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 111225898279995991998988336) (leaf 4362543137))) (.fork (leaf 11543207980) (.fork (leaf 942139) (leaf 876603))))) (.fork (.fork (.fork (leaf 1335355) (leaf 95667712540696)) (.fork (leaf 10201489432) (.fork (leaf 10201423896) (leaf 10201030680)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 116558433779736) (leaf 14227767315))) (.fork (leaf 14362001427) (.fork (leaf 10200743955) (leaf 942099))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876563) (leaf 14844950634499)) (.fork (leaf 14844816416771) (.fork (leaf 4496449539) (leaf 11677319179)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 14362001419) (leaf 14227767307))) (.fork (leaf 942091) (.fork (leaf 876555) (leaf 1335307))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 4496384003)) (.fork (leaf 10200743947) (.fork (leaf 62129454243881) (leaf 22541666164741)))) (.fork (.fork (leaf 1892455) (.fork (leaf 109962840309806) (leaf 109962706092076))) (.fork (leaf 117661166649416) (.fork (leaf 13422362643) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13422649416)) (.fork (leaf 13422714952) (.fork (leaf 69826975162455) (leaf 69825364418591)))) (.fork (.fork (leaf 4292929) (.fork (leaf 68727732084829) (leaf 102762974708232082422267924))) (.fork (leaf 56628003282983) (.fork (leaf 55528357437477) (leaf 52232641437727))))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 2007157)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 1810525) (leaf 112160387203096)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 112163608428616) (leaf 112161729380396))) (.fork (leaf 13690830859) (.fork (leaf 13690830867) (leaf 13690830907)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13690830915)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 13691150412)))) (.fork (.fork (leaf 13691084876) (leaf 112161863598126)) (.fork (leaf 4292991) (.fork (leaf 1876069) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 11677818926)) (.fork (leaf 116559910174766) (.fork (leaf 14227767363) (leaf 14227767331)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 1946378251) (leaf 1946378259))) (.fork (leaf 2080612379) (.fork (leaf 1089541) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 4473267)) (.fork (leaf 117659958689846) (.fork (leaf 11677491246) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 4260143) (leaf 112162400469046))) (.fork (leaf 100065759117336) (.fork (leaf 95669054717996) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 1908841) (leaf 116560447045686)) (.fork (leaf 100067101294636) (.fork (leaf 100067235512366) (leaf 12214755382)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 12214362166) (leaf 12214255651))) (.fork (leaf 12214255635) (.fork (leaf 12214255627) (leaf 12214296630))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 11678277678)) (.fork (leaf 12215148598) (.fork (leaf 4522419) (leaf 4505987)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 62129856897103) (leaf 90673421238059478307651620))) (.fork (leaf 61027123585067) (.fork (leaf 24740152582149) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 4522489)) (.fork (leaf 22541129293829) (.fork (leaf 22541129293831) (leaf 94568200896536)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 11543085091) (leaf 95118293082253))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4456895) (leaf 122609976533143)))))) (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 95117487743109)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 129363770408741611182047372) (leaf 17114833147)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 105014032031895) (leaf 151125025714356761367576756))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 39033669476355) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 4227381)) (.fork (leaf 96216999387271) (.fork (leaf 129968307114532419996532878) (leaf 91819355463811)))) (.fork (.fork (leaf 4243765) (.fork (leaf 69826572574799) (leaf 139101174472861))) (.fork (leaf 121508719730843) (.fork (leaf 139101174472877) (leaf 4260137))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 4260121)) (.fork (leaf 11677319203) (.fork (leaf 106115691307167) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 4260159) (leaf 140200686117023)) (.fork (leaf 37934560485379) (.fork (leaf 93089501971846011145191444) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 97926681079912863791333380)) (.fork (leaf 18144022454295) (.fork (leaf 92487031319406406267060242) (leaf 67623924949019)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 29139004497941) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 69823350956063) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 134200063987519584241811612)) (.fork (leaf 4424125) (.fork (leaf 140204578889967) (leaf 4440493)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 103915460059277) (leaf 106115557073053))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 135804653068487) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 140204578824415)) (.fork (leaf 4456879) (.fork (leaf 103914386186381) (leaf 4440509)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 1417261) (leaf 4473335))) (.fork (leaf 4473333) (.fork (leaf 4456927) (leaf 4440491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 134705544192165)) (.fork (leaf 4440565) (.fork (leaf 4440453) (leaf 4407731)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 4440541) (leaf 62126769446957))) (.fork (leaf 4506027) (.fork (leaf 4522395) (leaf 1548349))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 7147429601283)) (.fork (leaf 4227357) (.fork (leaf 4227341) (leaf 46732801187861)))) (.fork (.fork (leaf 1613893) (.fork (leaf 35737953542185) (leaf 98966247473176))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 4473237) (leaf 142057860602721072089546902)))))) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 17248559293)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 4440557) (leaf 10939850883)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 116559775957036) (leaf 14228414548))) (.fork (leaf 15771828248) (.fork (leaf 15772442787) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 138005287166179)) (.fork (leaf 138005152948451) (.fork (leaf 136902151184537) (leaf 136902151184567)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 134705812644067) (leaf 90719709601923))) (.fork (leaf 4473255) (.fork (leaf 8246941245443) (leaf 81604190059559036492267526)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 56630151028807)) (.fork (leaf 55530236715013) (.fork (leaf 68727732084845) (leaf 37933755179011)))) (.fork (.fork (leaf 2089087) (leaf 97926681115943859833552900)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 4243781) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 103367511405016791359471638)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 69827243728991) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 4227413) (.fork (leaf 56630687948871) (leaf 118208171548823))) (.fork (leaf 116560312827956) (.fork (leaf 114912724066449) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 69827243729007)) (.fork (leaf 4260215) (.fork (leaf 4243811) (leaf 37935634227203)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 20341837570051) (leaf 15772254284))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 69825364353055) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 4407743)) (.fork (leaf 4325685) (.fork (leaf 4309349) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 105015105904783) (leaf 120899075936032527735685256))) (.fork (leaf 4489645) (.fork (leaf 11543666732) (leaf 139105067180253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 139103053652125)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 135805190037703) (leaf 139104933028069)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 127007083520135) (leaf 4440573))) (.fork (leaf 123158724870216) (.fork (leaf 109411541508227) (leaf 4456951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 1712209)) (.fork (leaf 4424181) (.fork (leaf 4407783) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 4407799) (.fork (leaf 129363770408741611181998220) (leaf 126945623585573977877397636))) (.fork (leaf 4473253) (.fork (leaf 117877573070759544562450567) (leaf 4407687)))))) (.fork (.fork (.fork (.fork (leaf 4489663) (leaf 135805726941411)) (.fork (leaf 135805190037671) (.fork (leaf 136905775440087) (leaf 4440485)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 123156845821996) (leaf 123157382692916))) (.fork (leaf 15033172035) (.fork (leaf 15033172003) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 876579) (leaf 54428711542787)) (.fork (leaf 127008023044231) (.fork (leaf 100067638165556) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 4489675) (.fork (leaf 1105927) (leaf 69825364418639))) (.fork (leaf 4260183) (.fork (leaf 67627683438675) (leaf 67627952005219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1237015)) (.fork (leaf 48934106603593) (.fork (leaf 14227955796) (leaf 117659824472116)))) (.fork (.fork (leaf 123159530176596) (leaf 123159664394326)) (.fork (leaf 4522451) (.fork (leaf 4456919) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 4440517)) (.fork (leaf 15033172027) (.fork (leaf 15033327712) (leaf 15033262176)))) (.fork (.fork (leaf 4342101) (.fork (leaf 4292957) (leaf 4358453))) (.fork (leaf 4276533) (.fork (leaf 12080537652) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 12080144436)) (.fork (leaf 12080021539) (.fork (leaf 4276531) (leaf 12080078900)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 54429248413699) (leaf 22542605918217))) (.fork (leaf 1351717) (.fork (leaf 46732801122309) (leaf 47830836371463))))) (.fork (.fork (.fork (leaf 1433647) (leaf 8255332411)) (.fork (leaf 7718330403) (.fork (leaf 12080021523) (leaf 2348965891)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20342374440963) (leaf 64328208916533))) (.fork (leaf 109963242962996) (.fork (leaf 8657575985) (leaf 8657575993))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 8657575999)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 4243741) (leaf 135804653068439)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 136902151184565) (leaf 13087719478))) (.fork (leaf 16308944950) (.fork (leaf 15772074038) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 1155085) (leaf 35738221977629)) (.fork (leaf 12953559225) (.fork (leaf 13745439023113) (leaf 4325683)))) (.fork (.fork (leaf 4309251) (.fork (leaf 46731190509573) (leaf 88859811120685952352403462))) (.fork (leaf 469803011) (.fork (leaf 110510650499205) (leaf 99135754527523827993837576)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 4243821)) (.fork (leaf 4210983) (.fork (leaf 110510650499207) (leaf 1122313)))) (.fork (.fork (leaf 62129856946257) (.fork (leaf 4292907) (leaf 12214951990))) (.fork (leaf 12215017526) (.fork (leaf 8255266875) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4243739) (leaf 90673421238059478307651596)) (.fork (leaf 4227421) (.fork (leaf 4227397) (leaf 11677319187)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 1630279) (leaf 103367511432038939215151126))) (.fork (leaf 4211063) (.fork (leaf 64328209031237) (leaf 44535120453641)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325717) (leaf 123708011454609)) (.fork (leaf 123708011454617) (.fork (leaf 1318945) (leaf 110511187370117)))) (.fork (.fork (leaf 110511187370119) (leaf 106115288703129)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 137826103698209809360273604) (leaf 61026049810471))))) (.fork (.fork (.fork (leaf 4292909) (leaf 4276565)) (.fork (leaf 40134926016521) (.fork (leaf 6913040483) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 4243829) (.fork (leaf 125907571875973) (leaf 118210990497927))) (.fork (leaf 44535120437257) (.fork (leaf 4227445) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 84628054144109948558278664)) (.fork (leaf 140204310323415) (.fork (leaf 78624276406403) (leaf 4489631)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 103367511432038389123694614) (leaf 106114751783085))) (.fork (leaf 114908697059465) (.fork (leaf 118209782210711) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 69826572574823)) (.fork (leaf 65427854876743) (.fork (leaf 1275125763) (leaf 1275109379)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1812094987) (leaf 45631544647683))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 4489647) (leaf 4362477601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 41233498071043)) (.fork (leaf 14844413698051) (.fork (leaf 67624059232283) (leaf 4292939)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 34636696870927) (leaf 84023517546408279781031942))) (.fork (leaf 4260119) (.fork (leaf 59927477723173) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 12080799796)) (.fork (leaf 69827243663423) (.fork (leaf 11678146606) (leaf 1204339)))) (.fork (.fork (leaf 1204283) (.fork (leaf 98416693764227) (leaf 85222285795459))) (.fork (leaf 85222151577731) (.fork (leaf 1204243) (leaf 1138747)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1794163)) (.fork (leaf 1794107) (.fork (leaf 1794067) (leaf 1794059)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1531963) (leaf 1925235))) (.fork (leaf 1532019) (.fork (leaf 1990771) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1531915)) (.fork (leaf 69827243663455) (.fork (leaf 4456943) (leaf 4522491)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 68727732019261) (leaf 105785658228184424664186910))) (.fork (leaf 61029271330887) (.fork (leaf 4260191) (leaf 4227365)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 48933972254741)) (.fork (leaf 47834326425623) (.fork (leaf 12080021515) (leaf 2105473)))) (.fork (.fork (leaf 4362592313) (leaf 1515577)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 102158438020456222074355730) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 4325715)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 90671650296583557193433100) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 738254851) (leaf 738238467))) (.fork (leaf 1204235) (.fork (leaf 23641312026627) (leaf 14844279480323)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 2348900355)) (.fork (leaf 1275158531) (.fork (leaf 56629748359175) (leaf 29138736029701)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001394393243) (leaf 15771992108))) (.fork (leaf 21442020302851) (.fork (leaf 91277957943850287122137102) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069837)) (.fork (leaf 125907840344261) (.fork (leaf 139035177109791426989293708) (leaf 141304358969537)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 13691412556) (leaf 1990803))) (.fork (leaf 1925267) (.fork (leaf 12550627475) (leaf 13087432835))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 145080544100153216969933008)) (.fork (leaf 14698086424) (.fork (leaf 14698512460) (leaf 1990875)))) (.fork (.fork (leaf 1925339) (.fork (leaf 1794211) (leaf 1794195))) (.fork (leaf 1794187) (.fork (leaf 15772008494) (leaf 15772319828))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 15772336214)) (.fork (leaf 17114816747) (.fork (leaf 16980599019) (leaf 15772475619)))) (.fork (.fork (leaf 1925139) (.fork (leaf 16846250203) (leaf 138004481728715))) (.fork (leaf 138004616012003) (.fork (leaf 1925227) (leaf 1925187)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 121509793800333)) (.fork (leaf 17248559289) (.fork (leaf 4538829) (leaf 4555181)))) (.fork (.fork (leaf 4424073) (.fork (leaf 118482109776551452418818180) (leaf 61028197556295))) (.fork (leaf 68727329300565) (.fork (leaf 95509714816837451367415836) (leaf 4227389))))) (.fork (.fork (.fork (leaf 4227349) (leaf 152334099125940578825339096)) (.fork (leaf 140203773452463) (.fork (leaf 16309190740) (leaf 16309207126)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 16308879406) (leaf 16309313699))) (.fork (leaf 14228611156) (.fork (leaf 14228283476) (leaf 14228217940)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 13691740236)) (.fork (leaf 16846315707) (.fork (leaf 4489613) (leaf 16309125196)))) (.fork (.fork (leaf 13691347020) (leaf 122109330011298504530632850)) (.fork (leaf 96218744414351) (.fork (leaf 108311090339971) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 14362501206) (leaf 13422977096)) (.fork (leaf 16309092424) (.fork (leaf 139035177109791426989342916) (leaf 15772221512)))) (.fork (.fork (leaf 14362828886) (.fork (leaf 13423304776) (leaf 14698594390))) (.fork (leaf 14698578004) (.fork (leaf 138003407790235) (leaf 100615985488007)))))) (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 4522397)) (.fork (leaf 81922811273347) (.fork (leaf 7181459523) (leaf 483347)))) (.fork (.fork (leaf 483339) (.fork (leaf 1990675) (leaf 1531923))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 109410601984131) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 1138707)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 11543928876) (leaf 61028197523471)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 13087703092) (leaf 4473321))) (.fork (leaf 12080930868) (.fork (leaf 11543863340) (leaf 12080734260))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 85221748859011)) (.fork (leaf 85221614641283) (.fork (leaf 1990795) (leaf 16846315739)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 1925259) (leaf 12550783022))) (.fork (leaf 12550602776) (.fork (leaf 1532067) (leaf 1532043))))) (.fork (.fork (.fork (leaf 14698111123) (leaf 4362543153)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 7181492323)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 31337759301653) (leaf 40136939708425))) (.fork (leaf 31337759301641) (.fork (leaf 31337759285257) (leaf 114910844559497)))))) (.fork (.fork (.fork (.fork (leaf 97316510998665) (leaf 103367511432038939215151174)) (.fork (leaf 4260223) (.fork (leaf 21441080778755) (leaf 4309291)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 1482805) (leaf 4210995))) (.fork (leaf 79791760533807327459983364) (.fork (leaf 4227337) (leaf 1335403))))) (.fork (.fork (.fork (leaf 13087563907) (leaf 1187857)) (.fork (leaf 4292925) (.fork (leaf 62127843434513) (leaf 37934023614467)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 81000834017453136196747268) (leaf 43432789811215))) (.fork (leaf 43431850270727) (.fork (leaf 11543601196) (leaf 52232775720983))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 118209782145159)) (.fork (leaf 4424077) (.fork (leaf 4489711) (leaf 4489693)))) (.fork (.fork (leaf 4489643) (leaf 4227361)) (.fork (leaf 4325665) (.fork (leaf 3959676955) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 4211039) (leaf 62127843385361)) (.fork (leaf 4211007) (.fork (leaf 2080595987) (leaf 4407751)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 17114816755) (leaf 16980599027))) (.fork (leaf 16309346531) (.fork (leaf 16309330147) (leaf 1990763)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1990691)) (.fork (leaf 16846315755) (.fork (leaf 138005018599603) (leaf 876611)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 123156980039726) (leaf 106113677893785))) (.fork (leaf 106113677910169) (.fork (leaf 11545744547843) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1204331)) (.fork (leaf 1204291) (.fork (leaf 17248559265) (leaf 34637770711055)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 4456903) (leaf 70926084186193))) (.fork (leaf 136905775554793) (.fork (leaf 4473287) (leaf 97316511015053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 15772418144)) (.fork (leaf 15772459235) (.fork (leaf 1925155) (leaf 16846250171)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 138004750229731) (leaf 17114816699))) (.fork (leaf 16980598971) (.fork (leaf 12550660251) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 14698373275)) (.fork (leaf 12953526433) (.fork (leaf 88521357615255) (leaf 4506083)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 4489677) (leaf 106113677861009))) (.fork (leaf 1532051) (.fork (leaf 6778806307) (leaf 2348851203)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1531939)) (.fork (leaf 1204259) (.fork (leaf 1138723) (leaf 1335331)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 4243725) (leaf 22541666230281))) (.fork (leaf 70926084153425) (.fork (leaf 128106595131529) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1335363) (leaf 54430859288579)) (.fork (leaf 15033917536) (.fork (leaf 11678081070) (leaf 14362435670)))) (.fork (.fork (leaf 10537361547) (.fork (leaf 9329221763) (leaf 15033524320))) (.fork (leaf 1138755) (.fork (leaf 12550627467) (leaf 1990819)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 15033720928)) (.fork (leaf 1335443) (.fork (leaf 1335435) (leaf 16308928564)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 16309379299) (leaf 136905775456441))) (.fork (leaf 15033589856) (.fork (leaf 10671579283) (leaf 9866109059))))) (.fork (.fork (.fork (leaf 10403078283) (leaf 12953460897)) (.fork (leaf 1531971) (.fork (leaf 4489661) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 1138795) (.fork (leaf 16309289056) (leaf 1990843))) (.fork (leaf 1925307) (.fork (leaf 15034179680) (leaf 136903761928345)))))) (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 13422911560)) (.fork (leaf 13087367299) (.fork (leaf 10939883651) (leaf 62126769446929)))) (.fork (.fork (leaf 143871470702081848601378972) (.fork (leaf 136903762043081) (leaf 100617059360903))) (.fork (leaf 4260111) (.fork (leaf 12953559201) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 11543273516)) (.fork (leaf 6644326435) (.fork (leaf 12550766636) (leaf 12550832180)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 9866141827) (leaf 1794155))) (.fork (leaf 116008879808643) (.fork (leaf 97316511015049) (leaf 192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 136353133035596)) (.fork (leaf 68725718556701) (.fork (leaf 136352864600136) (leaf 136351522422836)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 137826103662177163849269384) (leaf 147498100659037338362216616))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 136353804124246) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 16643981347)) (.fork (leaf 16643981323) (.fork (leaf 16643981419) (leaf 16643981379)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16643981371) (leaf 16643981331))) (.fork (leaf 16644333688) (.fork (leaf 136353669906516) (leaf 16644989048)))))) (.fork (.fork (.fork (.fork (leaf 16644923512) (leaf 70926084202605)) (.fork (leaf 16644530296) (.fork (leaf 136351656640566) (leaf 136354475212896)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 62126769446959) (leaf 139104664461493))) (.fork (leaf 135805189939383) (.fork (leaf 114908697059469) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 1564735)) (.fork (leaf 16644792440) (.fork (leaf 16644202616) (leaf 128106595147973)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 140204310192311) (leaf 48933703852041))) (.fork (leaf 18143619768329) (.fork (leaf 69827243532351) (leaf 16644137080)))))))))))) (leaf 1252872095844639916863203786938))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4101a0870c4010e0256816fc0244000102db8ea08190404221ac1076081e0418621ec1016bc2804086208508169c19041a8208310d28800c43fa1025b812d82142059f0bc100118180205970fd103e8401be09020f01064080e043a420d81003740b1e36821b908161c08cc128102bf8e0082d8436c102bb87a886f4417a203d0815bc774402c70163072040ace36820a208157c35041482008f006b8250205570b9106088023c072102a787608220205471d4106a0837440ba20a20814fc3b040382020e814dc083c13a1029787608074201ef1f01007d80e041e0209010f6887a04354205a1064083684068203a1007b40a4e1da21fc1036840a3e19021fc10d6880c84035d028b878082402050f0ec1016840a0e15a21b60813fc3b041d21027b816886d8204ef1cd10510409ce0c820621052086e4411020cd1076087244038204d101078214204df1d9106c88234401a20ec10fa8409ae1a021ea100898010204cf0f5103a886d4416a20350808fc047c3aa1026386a0835440aa2095100a84097e0c820d410f2883944128206510d288294204b7025104104095e00061ea08129c19840f021a610db04093e10c20be08125c2e8438a1024786288250204870ec106e0408fe041e0490811dc114410a1023783008014414010233876080842045f06010fc883e441401022b83c883402044f1c0101b08086a044706410310829043722039104408087e1d820b90810dc6d0419c20240810bc0e4404271d9106c84083e3a8206410f48816441401020b85e082644032206008103c2904128100978ea081904012e0a010f48812441d221fe10101c3b0438020c1100ffc084406c200a680f5c24840d2201ea80fdc2f0435220a910300407de05221c910648407ce092201ef80d580d8203d7089100484079e1d820dc103004078e3e220f1103884077e1782020105b08076e0166060080ebc6c44162101d3818881902039f09210e88800441a220153028881282039704e107304071e3e020921070081f8412220d610088878441c220520804dc025c0126009b00e1c184414220ec103c08304404221c110053406fe3f0201bb876083042036f062104a0406ce178202010ff0818040822081080d7c758400c101538490800440242015280d5c70043fc101a78e0083f82019f0e0103f08033a03471c0100cfc2d841041019b82d0804dc1b421ba100cbc0e841501010b8f808042c10c200fb00c9c2a040702002101d083c040e021fc106d086f840b420be101f0824041bc20ae100c7c3b843601010b8f8081a04030f00ff0ef08061c1bc205e1048083c040216038104c083402030f068100c3801cc35021b010e9080e8419020da100208168403170d0104f082b82030f1f0103408060c1a02004100f0832043f821aa105a087b8415c21b01077081b8203070681014086b8415c21b0102c0805fe070207008085c380409020f01064080e043a420d810085803ea02f70921005080b8439c1017786708138411c200e10db0804bc1cc101738fb083a0202df0e01002082a84190206a103d0874841d421ea1054086a043742011a808bc1a041f4201170f5086e8413420a8103508768202d7024100b3c398402c703610e0083d8202bf07610db04056e36c20e4105b08055e3802036080a9c75841ac1014f8029834020297046102b082582028f068100a1c380413021e6100c08360401f60d010d4083e8417421ea100b080002027f0381009dc79843d410137834083804354205a10640836840082034101d08340400020ba10d40404ce1cc208210097c19840f021a608073c1a041c020a610073800020257026100004049e01e60381007d4048e3e0209210e308318408c2086105408036c00c1011f8fe080c8201ff06810700803fc15021a810dd08045c1a0200410550832040d4207a1075087a8402371fa100004045e0d020e0105d083e8400021ea101a08044e190207a0807fc03fc0d01010f81c08060202171a810dd08041e174200008081c340405021a80807fc748407421da10640836840d42004102d0826841a0202a100d087a8201cf03410750832040d421aa105508039c054100fb80c08360401ef00030540403ce12421ca106508128401df08a100508388201d71f210790832040e4100e781408340201c71b2105904037e0c820d4100318027c1c8100db805780c8201af06c10e008170201a70c810e904033e1a4205208011c27041a820dc100118024a019709c106a080704012e0023876081f04378200228063c248402421e2107104030e0c420a208053c018c014d000b85e08002c3a8100bf8e008080200bf0bc10ee08017a01771b410110802de38420c208059c1084104100af8fe08008201571fc107e04029e13820d41005186f04011e006704a04028e0c8209c106a080204048207c1004fc05041281008f84e0835043782008e804dc2f043a820641004d8180407821dc10060801fc3e820a008049c190413820d4106e08080437020ec10e0081e04110205c107c08024a01371d410e20801ec00fe0a00804bc190413820d4100e0830043d820ec10e0081e04110206c10d608024e00c6094100a08019c0482008f856087e0201171d41016082802010f06810041c730419820d00803fc1904098208c10060401ee0c821f4107a081d0200ef1b410120401ce16820701064080e04068201810037c000c3501006b8ea0835040a8209408033c190402821e4107204018e0c821a4105208090200bf1c4103004016e18820440802bc21040c010053864080102009f1f810025c18041f02004783c086e0200870b810540400fe19020381024081c04007709010ec086c02006f0d810001800ba00671f01078081c04120203010d80400be0b02098100c0800ae3d020e81034086a04150202810e4083402004f0c8102404008e11020080800fc7c041e0207010d8082c040602001b8e8082402002f0d010009c14041201000f8080878020007000307004002e0c020a0101008001e38020c008001c10041002) (ReplayFast.packedGroup 6 0x1f010490814a408360c81024080dbc120209290094809241f821e290fe0836841c520629071080f8e145206b0820dc1a04124202310e9082dc415020e2105c0808a4049103e78f8081a0412421c290614810a4105200290fe4874c41f920c8101c0808c401f60b810f5840ffe0d0207c90de48728419021fc101c086a843dc203ff007d40d6e3e0206810320824841ea20bc90e3080f2418c21dc906e481724139201c90f6483b240d921ac9056480b2439920cc90264823240192035b0fa483d2407ce07490da482d2406921de104b0829c40b12041b06f880fc41a2200f10ea487bc419021fc101c0835240082034102a481604030200fb0d408088c1de203ff8e4080cea0447068107008340405020ba105708000437420948820dc052401c208e101fb8027c08360889011180ffc1c1203e281ffc1a041a02004100f080eec19021fc10ef8879241c92023103688192401121a49052487c240f62024907c482c420447068107788088a013f064106a086904013d022386a08380408c2079104308048c07961df10e2480c84189205f1064087f041b4204490238874c406821d510010821243e1207b105708714416220771002487e241f120e71000081e24012209410dc48088a07ef021102e083b04380202d10139c077c17121b608111c19040c420a410111809cc07ee0c5101c48762407fe039387608362207cf03e706f88074c083606410470816240725037b817786e420727064106a080e4c3482014104c48250404220e5102e08062435820ec106208700439220781074887a2404020e890f608082c06f5041b83448222206f70bc10ea08274409221a8901bd800dc077e038105448328408360289005d805c405ee08890e4487424046d00bb8450832240911041b85e0875043d420cb10038804dc1d020771020d829c4082e0e09050083e4419c200bb03004105e082e0680820dc0ac4083603c281bdc75043be2088902f880fce361203ef8fc8828020727068101c980fbc07e61cb1020d83404069e1db106d08168406f5041b870081f84008201e10550832043f8206a103d0833c416e206d1004483a843d4200710000839c4070e1f0903e883c2409e2070881c3c77c4070d01f7827087e441cc201f7024840fce0d0203f3020bc340403c204138fe087b840dc1040f8d848274208171dd10203c07dc13a104038e4880a4207ff06410748836c43c020b0901848124413a203fb820887424001503f78320816443f220d090284824241d820c410748804240416049081f9c32c406f60e010d50875440b420c810fe083684068203210ed887a841c6200010d5880f2c08c103ef8340838041d021aa102d0832041b4200410f0480d043b6203a10680832c43d420e31000080fae35620a810e28877c403e103938340838040fc20e090f1880e4c3d420609003880fac1d021aa10640831c414120721010480d043812038f06048000435c20e710e708102410120ce10004809043fe203610e0080384033d03eb834080ac4050209e1053880f8c1fe207f1001b817c407021bf105f840f9e07e203c681f1c2f043a820ce1010d8032c0046036101078280404161c010ff083d8413a20e6107c880f7e0442060081c9c76c4077e0da101f8877c40b420df102f880e4c1d0103db84f887c8207af0d01015883a0207a706810ea8800841d0202810e284047e3d02011f003040f3e03e21c5081e5c1e4400c103c7801b8344407021ef081e1c7784069e0e8081bdc0dec3d0103bf83d0876c413420c8106d081a84008205a10ed0800aa07170681077880ac41d0205a1009b836840715038787008010415420c81035081e843a420ea10f5086a0400e203b783788000206b7035b0d7880edc06a70681043880eec06a607e105a081c041ee20af100398320407020da1035080d0401f602f10e7880e1a077707e1002082a84190206a10e90833c416e20ea10d4082a04070f04f101d140ede0d0208f10688803c43ee20c8106d0801041ee20353858086c040762035281c9c1dc4072503838e1086dc206b7068101ad80e0c15620d01002082a84190206a103d082dc41d42000301db80e1a016f0ce10270802dc048103b781b880e9a07671c210eb840ebe1ae20571016740e9e074e1ea1017b825c407570171045040e9e1c0200710f38800041ce208a081d1c38041c4206710d3880e7e14c2000081cdc05441401038381c180e1e10e2037681c1c0e0c19020b4101c340e5e1d821c01010880d8412820d51072040e4e05620a710670813843682021b005bc22041d8202710e38802da070706810020831c408e21d3101a08340400061e3101c140e3e1c020e810dd88168417420da1000080e2e3b6200710f5040e0e07061e6101c081c04070f08710d8040e0e1c021ea1003887ec400020fb105d081ec4069e1bb081bfc2ec438a1035b870080ec41962037b0f4086a843aa205a1064087f041b4203410df0876c40006035a81bdc1e4408c103778580805fc006d03738108878041d820db081b7c7c040d020481002080dae120205b1068040d9e3e020ed107e082404136201b10f5840d8e3d420e31000040d7e1d6206b081adc7a8417c20e3101abc6ac400010353855883402069f06810158872c41a020cb10f5040d2e0962085081a3c1a041c0208b1005887cc41e6207310d9882cc4021e001e81a1c007c07020331019fc1604067706e1057040cde3a8206410fa0813041401033385a0832043a61032f8dd080002065700730d80409de178209c106a082e4418221f810047834c404ee03908193c27041a8207c10de086e4206471c21029840c7e12621b6080b3c059c1c81031b874882742062f0da101d040c4e10c2019a8187c3b04061702d1041040c1e3e02034106c08320407021aa1078087a0406071ed1048040bfe350202fb80988340205ef06810700878c41c620d01000082a840d420ea08179c3204068102ef86a88250205d71e010dc880b9e00b606308171c28c40c01027b8760809ea04af023107e0832043f82)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64104e08135c13121a9901078070418021ec10760870040f020769044081b04358201f702698125c143200e90df44125e0936049704148032c09961de1038c4134e13820d4103e086f04153101f784e080a6439320c99026587784113208e100ef81ba43ba104d78ea081904138204d7014c8726419320499026587784113208e102c48102c03be1c010600807dc140104d785e0875040c8204d70414802643fd21f19026580d243bc20f19038c823840b1203f700118032c013e0a0102058180400a200b30269806ec05a1040b8e8481ba4081504d785e0875040c8209c1026b8286401d21be903b4832441d821c9102c480fbe0382029101f78124209af1d4104e08350409ae0a0100e0830043d820ec10e0081e040ed20881036086b0409361bc10d8c823840145049b84e08125c013e1dd10730839043dd2049a826bc19043f2201f3026b83b041d2204b6826bc3044042204d680f9c190413820d4103e086f0411c2058900f98020209af0497004f8134e0c8209c102c4812443fc202910e008724406c2061906488390410421b61073087da4099f0b190fc04132e3d4207a10ed8832041b42036f02d087a02098f0bc10ea081904138203190e8c834640a320919008c8786411c20589070c80b440c320ec10e4880704052204c385008083c3f220490825fc16240c8104bb85e0875040c8209c1050c803a404321c19060c81064103200190ff483fa40fd21be903b483d841d821c0100e082fa41fc20a01006087e4407d21de8825bc1624092104b386f483902095f05e904f48012e17821dd107308127c0dd201e90025412ae3dd20ee90fc04129e0dd206008251c3a4405220ec10e48830441922049f84e0877441cc21ae9024dc2ba43f01049784e080ba439d21f808243c33a41401047f8da0813a208b70bc104e08238401c20081044080d841d821c01060882d841ec21b6104108398411d200e90fb487e0206870611050883b040f0202110e0880d0a08cf1d6107b440ffe07fe0467022d410ae013e0233811981da208770ec100e04119e36d204608229c2da408c1046b800080b7e3562044280d3c2d84034e0740822dc1a0412420e01022d80b7c10c21c810d5882e0438d2046b023b8114c07020d8102548000439c20467058082d0415e20c81035081f2439e204a10241c05ec0ce1046784908119c094207c90640833c416e204828233c248402f60369033882dc419021d6906b48119c0875046b8f80824841852042900558107c10d2046b011840b7e3e020921070080b7c38520c290214815a40156086901f380e041b02042b0640808c419e20b7104b4805c400020e710241c19c40fc20bd1027840b7e3e0202df05b8838a419021fc1024086f84090502df8f80824841c0202df00b8811dc0ce2047f01c083ca403020d810334800040de20487025080ca40d421d290241c120c120100bf805f81702092708210247c2504046602d08245c0a9c038104878f8082484195204830480812041da20c810fe082d040da200890fe482c4402d20b010f844120e1252047a823fc7c0412420e010780822a41f921e690df887284003e090106348128412520ca9028882c443e12046903788000406820c810394811ee0b620be0823bc24841c020e7101d48000409420d810239c0e04394102df80798228407020e710014839a40302044380f8819a208b709210d34829a40a52045b0450839c4088602de822dc7c0416e20e29064087f0409020fc10480824a408b502df8f80824841c020e210063808a408de090104948092404620a89064080e0406820269016f411be1c02048107808320407021b2906c080b7a08d70c810215c74c4085600290fe44119e38d2042f8634811a207cf08a907e483ec43f9200290f8440ffe3e020681049080ffc1852042901f3802ac1a52086902174118e05e600f0822fc01a43f01045b80948092208270c4104844111e17821d4106e087ea4038206010500801441f5207a90dd482ea20687009f07204114e12421ca102298128208870921070086ac40002034106c0832040702023105b8872840942052902214108e1c0200fb054080e043a4200f30640805c40682000081ffc7c0406b603ff020d8108c0752034302238104c01f5034381d882c0406ee0b410ef08320406de03428055c76a407620b01020f802ac1b510457843880fc40b51041381c083c041202092902d882f840e521be1064087f041a9200410ea8870c40825044f864086aa2088f068104308720435620b8102238114c0702044e8229c7c0412420f0104d483f2403520ca10079824040ce20ca90f5487f2415521ca903584113e0662058104c08798408270ae101e181b82088f1f0101f8877c41d52043b064081aa435421aa905b882b843d020aa90ef08111c0d62041304804111e12420e0102238000405520d810fe080e040da20089022587c2439520b11065481c22088f04470384872a408960381019881b82089708a907e487c240fa104478490832a402f604a901c0822a41f921f090588410ee12420e010224874c406821c090f8482c44000200a90e70410ce3e0209210700810cc07e21df10f94810ec190204810224811c43a6207c901a080dbc12021f090250824a402520529012482a2404ae03810ef083ca40f620be1058886ac4087f0e710000410ee3e020681049086a840e52023103d082dc436521ea10ef0810ec094205290221810fc0492092905948240415c20413820983b42087f1f01049083804025202290088824040e120091021f4110e3e02068104908380435620b810124804a4045209010384810fe1e020e7101c0836040001043b8f808380437921ca1019487f04070206a103688192401120d810e9487c240f6209010588824a40b620e71021bc0d5c17c104338f8081a04124203ff0211830a4085203e70694810be08560c810118874840086041e8215c11243a6204278f8483ec208470921020d81282083f1f010490870a408521eb081ffc728407fe03810ef0800da0837) (ReplayFast.packedGroup 6 0x901024083c0438f20c8101c0836841c92023104c0831e41a0200b901a48106a0aaf09c106a0825041aa21a790dc883b640aa70a790fc0414ce0a9e053282a1c35c40c01053382998150a0a9f1f010340824841c021c290214876a410e200ab06808010403c20aa1064087f040d420b410118874840da20ea10d80825a43502027900b880eda014700a302a74106e0d0200fb020d82e040a95054f83208153c0b12054282a7c7c040d020fb902a181ee407721db90ddc87ee41772047904808778409020f010e3c874a41b720c8101c0836840d420e4901188748416e2098106c0831e4065205030680802e40a9e1eb90e4483fc43be208e1025c80ebc0985054f8340824840a7600fb05c087ac40452034905244152e14921eb082a1c7c0408f206b90480821c40a8505478ef0821e20a870681024083c041902038105a08260401f60b01029fc2e041a01036781d186a020a7704810780801bc1902038105b883604074600fa8051c7c0400f20f390fdc8028a09df1ed102774028e01460fb903dc814ea0147064102c4814ca0a771bb905dc814cc07721db90d5c8778406921ed106dc816e40a7604ef07f8877c4137200a3025c413be09de0366829dc1a04037208e10f5c80fc43a220367000882184029e00f0829bc778406920eb88299c1ae4357208710297c7b440215052b8ef08266209df086100cd813ba05670bc1030080acc0211009786e0808041d821c01074883004047d02b3862082ae4056501f3868081bc406ad02078320835041b82020107608700418620881060081704041e009f01034101e05721cb88285c6e040c0104c78ef08226209ef1de1049c4149e3bc20cb8813bc09dc178104f3810f80b420a0f068105a081c041902038106a4801040b020d010e408141a08670411025c4148e09b208d903ac86d640a460b5881b3c1a0401f60a8101c087484004208b9064087f04017200410df080d9c1a02092905f0407be3e02068100f783404008201e104c082a8419021fc101c081a8435420b41011881e843e721d2105b887b840da200890780872841d421ea103a4810cc12020f3902738140c09e60a8107f8877c40a4e04f704708131c3bc2050b0eec4131e0c82058906708131a03770e9100dd8137a098f0bc10ea081904138204c7039c86ce4167203390f488101c03e603190e9c86d84361205128203c2f0413820a19069c8101c3ba101f38ef0807ca080f1b090203407ce178201f3064c82264361209d1074880a441d821c9106e08186403b501f380f98025c361209d1074887f8405220ec10e00872441822021101b08324409be049b038c4025e3e320539016781044012d01f3804c824e403e6041101674149e0c8204d9046c8036437a200190fac83d640b52013903ac877840692058905ac86d6409ee052383208028c0a3f045f01d78146e3d22031a8051c077c38020c01010780c6c09be040f005140c6e182203af076086c24063505178f1c818020a2709d10201c100c0c3101d781d48075a0a1f07f1034487c6209e704f70279819041a820e0104708143c3502004901d18144c0002078900b886e84114200f3011c870e4107200390eec87f641fb207d90fc4838e40b121de101a4828e437b203f700ef80abc013e09410e00818840c720c508289c24841ce206f1045087c240a520b110654812820a1f0ff10ef8819041a821de101a48142c147202390e1c830e408720839001c877643fb20fd903ec86f641762058903c480fdc03be009f04a0870040c420c01016c8083c10a2030901d78028a0a171ed1019d413ce09e60bd8827bc13dc17b21ed10283c778406750503849080fc415021a8101d1813fe3d5203d90250413ee0a5204a0827bc03843bb204f38ef087b4409df04170570413ae12420e0106ec86e841d5205d90000827641ce21ce1038482c4405c207b08273c21c43a020b008219c7c0412420e010e14830a4085209690fe4805c4087d01ef8e4480ffc03a60ff1043880fc43be201ef02198139c3b5200e10f944139e08260ce1027382d62040f08510dc881944040d041385e08190419c200d90de8800643eb20f5902d481d641f521d590005818040b2204310fc8807643db2010902098342208670ce102194139e3bc204ca813bc370404ee06008261c750409be04c30271c070418020ec10e0080b44040204d2826fc3a4405220ec10e48837040c3204d3826d820820867064104e087ca409b208d9006c86f4400321f5907ac816a40eb2058901d78117c0996043301a48778406b21b5905ac87e0409a60ed9013d4136e178209c1036c802cc3f02031f0300412de075204a08051c134c04fe03fa824bc0d4435b20ad905a840fee092209d10fc880fea09a71d410320827041a8201c10108836241402020f004f87e44086204910ff08700405b2036104288194412821cd905208314437220cd9006fc04043f0101ef8ea081904138204c70f948136411b200d90de8800643eb20f5902d481d64099603490ef086d6416b2058900ff80ebc08be0433006580fdc06b20a01010787e043f2201010248807bc01bd045f84e08356408bd03af8ea0830440d820ec10e0083a44180204c280ffc2f0413820fa90eac81804059e1b8106ac801a40f0204a387c087e02098f04c70251807fc01c20599008c80eba03ff00e1040c40ebe075e04d7807083e62075f08e101d74128e01c21d9881d7c03843b520559026587784075e09988263c2f043a8204c702518135c12b201590f2c839640cb21a59052c8132c06921de1012c8716411c20203024f81da41ec20ec10e00807fa04070d41060881b041d821c0104408170400c602ef006f4128e17821d4103208316408b20859002c87e641f3207990dcc823840b1204a304084135e09ae1da905cc80e643b320d99040c8166409961de104cc8238400960769010183d8209af04d705e081904033204190f4c83a64099603490ef081a6409d208e102c4812bc0ed20661076081e041b821a61005986d8403ef0b8903004135e1782))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70301e741c8e3e0209210700800dc077e072701c083c0411720a8900d4872840f0a1b85065081d1c170a07230e7c81cbc1ff200790534815a43e521ea10e5881cec0a6607328391c3804000202610f50818240e4507478f8081a0412420e0103a381d2c00020261039f87a820e9709210700873e400e201710f508388439620533054086ac40e9600f3005c808a412d1053381d081c2c1b42074b02d0814ca0e8f0747039580e140e16050305ec41d2e3e0206810490830a4030a00790534815a43e52074b02f387a841a021cb100208034c0e75074b870081f840512016105408748419020721010480f6a0e8f068107008000404c21ea103a1c1c6c004203a10fe0836843b0a05a10442836143d01071b834082a04350207f905d081c6a0e7f038b065883404026e004100f0832043f821f390e908161415021a8104c282ec40d0e0c2900c287c820e5706810dd082a043a4203a1064083684008205a1074087a040562022a8399c7c040d020921070080efc0e4e07330391873e40e5e0ff90e148061400f20a6902b487ca40bce1ea10e5881cac0e770e01054086a0437421a710f4282284078e0e85034241c8e3e02092107008000404c21ea10d42804dc3d0206730542830a414d20723039bc6be411410733814286d640e160502838dc1c6c1a01072f8385819cc15021aa1002981c0a0e571d210010832043f8200410e428340436f20b208393c0d041d420c81035086a843a420aa1001541c8e1c0202610642829843e421a81038fc034c0e41066f8700872c41ce2066e838dc0104110a0c81024241ade0d6e0f98838bc15840f2208848389c021411a1070f8e0083004041d070b8e9080e8419020da100208168406d507078e9082a020dbf1d41032087c141e0a06de8381c1a041c021ab100b08179c1a01069b8dfc81a6a0dff0ec1010881bee17f20940837bc160407ae06f383c887a020ddf0543038286d820dd71b05030041b9e0db21f808371c19041a820b910108825041482062101c841b7e1a0a0a01058280c120db70bc10ea0811643c0a0304836bc16841d0106d385c080c5c3d01037f864087ce43a42037e8367c1f2419020cf08267c133c372106cb8ea0835043a0a0d04811dc75040c820505011d41b1e0d7e06c3848280d420d7f0f5105a84144e0a261b60835dc0e843501065383438754403361fc1043081e440ca506b785e08750408b20859008241ace35020a8100f9c04c403e506af85e08750408b21e05070241aae1a021a810353c034c008106a3832080c4400090573870080d043812057282dbc16dc0262006e834fc181413a1069b8d58802420d2f0e010f30836040cdf066f0f5041a4e11720fc907e887f220d1f0001050287a820d17014f03d0417ae0df200090054827c2022f068100b783404180a011702f541a1e0d0e1f00830dc186c1a81061384408184a0c370b9101088186a0d0f0e810f40817e4060506838108819fe054e0240830fc187c042102e7872080b9c34f1067b87608310418620205033bc701410a106738f8083a040b9605f904804179e180a02b10f508179c1d0105af8ef0816bc080905738e708000201870c410402416be0c820d4102d78001405a21ff90760831041722021103188030c1282065102b9419be1ff200008335c17841bc209008333c36040cc70357007d4197e0d02065b824083c041902038103d0803ec0caf07f90f504194e37c20be0802dc18c400b60e408327c1a040c970e0103fc86fe4076e06688323c6da4007103d7834081604130203d68321c0ac41a01063f830487a820c770d41027080be40ed20f610760870040422036104a0818de17f202408319c0d041b020ea1064080e040d421aa1078082a8406d5062f862080fe20c571f010efc83b841bf1036b8f8081a041d021e8102fc80ac406d506278d8082c040c471f01074087a041dc201b104804187e1d8209f8830dc25040187064105208030a0c2f05610f4040c5e0b42031705404184e04361f58800dc7c0436020b0100fc8006a0c1f0941006bc035c3f01060b8e68803020c0f09c106e086e041d82078103b4822041f0202f9072087ba43f01021f84408087c3df1022782708089a0c070e61077c803020bff0c0904f881be20bf700c702fbc6be401e505f38340817be028e0381038086c0435c20af902f5c6a043d421da10350826820bcf1db106d08168202af015700404178e35c21a808113c0be4044e0f6082efc24841a22051100084176e0d02048107808320407020b410e9082604160205d7829f82a020ba706810490838040fc21cf90fd087144390208610590833e40b9f0111027c4172e11f21e8082e3c2c0402fe00fa82e1c7c0411e20b010d8086a0401f202790fbc834420b7f0e0100208078419021fc103d0874841ef21ea10d4087e840ef105bb8340812041e020c8101c086a8413021e810dbc834020b6f0681070083c0400de03810378826041b0200fb02d9c0d5c1a01054385e0815c40a8505af81a482de20b570349012c4169e0692037882d1c0d243af1059f81a481a620b370bc106bc815e40c0100a380f78028a0b2f00b90f584164e16820701057883204070206a103e480d0403021cf102814163e17821d4106e080704090f048703004162e1382045f0db080d0c0482082102c3c2c640b071e790fc0415fe01e21ef10fb88320407020da103e480d04030209790281415ee11c2017882bbc070418020ec10e0080b440d82045f0db0415ce1aa21a7882b7c1704013d056b8f3c809020acf09c106e08080437020ec10e0081e0405a2088102e083e0436c2009f02b1c7e0416320e4082afc1e843cc209a1064080e040d4207c901a0832843b4205028277c6f04010101a785c4839e4034e1b60829dc24843a52053b035080f643d52041b81948128201470681005187a8404ae07a10ed8832041b42004102d0834040996053383408107c16521e808051c1d24014605330070811e43d721de101f88106c09de1ab882adc19e41db21a78820dc7c040d02) (ReplayFast.packedGroup 6 0x24082b7c370404020ec10e00822040ade0e4083e3c17041f02078283e1c1da41ec207a70760870041822021101b081e0a0f7f0543073041e8e1b8207a3010041eee104a1f8083dbc109407bd07a3876087004110205c103d141ece3f0206c103d7c70040b8206fa83d5c20941cc107a783b483d841d821c01010880d840f47009f01204090e0486088083cfc7504004a1fc483cdc00bc02fe1b008119c0be40466094083cbc2f040482088107608370438e20793830083f141841078f868482802095709c10ee8812ac1cc1078b8760870041822021101b081e1a0bd70681049081f8417420281034b830240bd50787812081e0e13820d4105fc829e4128200670fc041dfe1242077f070041dbe0d020b7103b78053a0eff05c504e2822820edf06810650873c4070206a100c082bc435021ae10d80417ee3e020681049083804028e038107a281c040f8a07850650817ec36020b0100fc86b84156209e103a286a04378a1d210010832043f820a09039080d04390a0001038886c840026063b8450819c4178a1af88009c3804078a0c850022837e207d7068504504010e00860b0083b9c1a0416521c81058082a04021e070083b3c77141b8a06b88113c24841c02077b011381714138a01c507a4821c4005e08a101c0832820ef70681049087b141d8a06c507a4821c4005e0381078081c0436020b01031181b4c354205a1064083684008203a102f183402044f02270d62822241e92077b001b80e041e020701045c83f24158a1f0103b380a24350a060900cb8092c1fa20e8102e5824041dc202c507d881ae20ecf0767036980ddc1731077b843882e620ecf076705cc4175e13c20d008113c7c041242022702eb801e4398a0a6902b4876a41e920871001b80ddc070206d307a281d140be6035302a74175e0d020e0102eb875e43e920f4903bd83bc436f21e810d50875440b420c810fe08368414121e0901a087214198a1db101d087a840ee61cf901f541dee3e02068103bd87a840f421db10640836840902004102d0834041d0205cb000941dee1c02077b031d83a043d02076f02b080dfc0001077b834081dec03420fa10740816841b4203a10e2886e843bb1042b8270810aa0ef7068106808010419021aa10f40815843bb107778ef8800a4098905d78340824840bae08c9006483d2410e2003701df80ddc07021ea1038086c0415f206d301dd834020da70681059481b4a0baf068107a4821c4006e03bf01bb80e043d420f01038086c040c460af90d508168419020da1002080e840bad07738700804ac0ba700010d908174a0ecf087103b340dfe0d020e0100d087e841a02037f002041dbe0d02076b81a083a84190206a103d082a843d4201a10680404ae1c02063300958132a0c7706810347c3804354205a1064083684008203410ed881a3c1a01042b8215818ea0ecf0681001b80ddc0be6075b81c0834040b76070103b1c01043602075f864086a840c4502278f2282314051202270ef8800dc0e4e05b701c083d140e021e690df881d7c0ec61f49063481d6a0ec71f01034080ddc049602450664825840c12074483afc7c0400f202850ed486a140c12074501bb41d6e3e020e010125875e41ff21a850000804dc018a06f107408172c3e8a0ee104804092e0d0203770d8080914032e06228113c7c040d0202270438800dc077e072701bb80e04048a0f45045481c0419421b0100cb83a043d0209e10770806c404f203a703a24065e1c0205a1009b8368402c201968113c190402321d790ecc836641f32055901cc820640b321f490ed483fe4350a06090da28238419c20311032083804044e0633039980f5c00020381012583c043942056103438138435421d51064087f0435a203210eb082d1400af00b7004f8012e042205c10760870040ed2020102a18012a016f09c1005b81da41ec206610760870040f020dc1060880d8434c2024103778154a016f0921002580be40a86034503038358406b21f1102504089e3a820681070082664004600cb0eec815843d021aa102d0832041b42004101a080e841a020001070482e8414021c510ea2837640eae0bc10da08089c016e06e9002b41d5e1782064104c48027c042205c10760870041a8a054503b481b0402a2049f04a2825420857042b017c40f4e09020041000b41c6e37b2060900a241b5e143200e9017c4092e0d02074b0d4280f5c07020f01033986a843aa20c810fe080104148a0d0105d88092a099705e70f508132c3b6205f906d081b5a0e971e4503a581c6c10e21df101e941d2e196203d701c083c040e021ca106508140c0e961f01074081a1c06d605f90020807841c8a03870480832043f820da1027387ce40b0a0645060482ec41c020a810e2883fc4130a1f210ff882f6437b206410d2287f641fb20757025f877620eaf043903ab805de178209c1018c8786402ee011883abc2f0411c21dd900708208405a20b61030c869841d821c010e4881e0403820c11010880b640522066103a7825641cb20659052c81d4e19c2049e83a7c7504041e09d1024886c2414021f91011d812640132009e8121c090c0a85074b8f8081a0412420e010d508754419021fc10020831c4141207210d6880c84148a0d0106048758405620ba1037c80024071e1c510054832143bf20bb10250824043da20eb10294835840242070881e9c7c040d020921070080f4c1de207f906c28091438a21e8105308261435421d5102c0832043f8203810240811c4141207210e2283114088a0ca1060481be41fa21f2102fc824040896074b038486be411220845035841d2e12420ca9002240f4e07ae088501c0812143b0a0f01064087f0400821d5101b541cee12420e0103f0873e40e06073b01448058438a201f1015880f4c1d021fc10d5087e1419020c090390808240bd5073b82f3807c40e761c508399c7484004e070a8397c3e140e5e05338fe083b420e771ba105ec41cbe3c120f85064087f04354201e101b541c0e1ff205e702dd81c2c0ce61aa10640801043c12)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf0100198251e360208230342424ee3e02086703388218c360209790480839941b421f710e5c4250e3e02092107a8833840cca09430d948699419021fc10240838a412020933049d8128212871f0104908250c09421ea9049d824040902086306408319401e21cb884a1c0f64126601eb04bc80044127f0da10fb8424ee14ca1ea90e5c87bc4070205810f404249e16020b4106d4832043f8203410df08249a096f09210433824cc096d0937813287a1212671c6501ec83882125f0c6502324247e1c020f51005d805c4123e0000805dc1224017600b88493c38041ea2092300008249c125708650f924249e1ea20be103c887c9212470f51048fc38c400c9091b87008098439620001005c869c4091105cf8490838040fc20cf9059087e940b9d091785d286c8212271b690e1c4243e09560e408485c6da43fb109078340824840fc21ab10e408241c0b9e0b208483c1a041c021ab10e408000419f202610d904240e1c02089907d2810de04c21b79021b41bce0de61f24847fc3414060908fb85a88189211ef058103d287984374a0b2105d287a8211e703a50ed283694392205a48161c0904072602c30440423be34e208a08475c13c40ce10597813c86c02118f06810700819a40ff20b810d5887a84118e1af90000829241c6205968473c7c0406021df9035281de20a671f0102408112412020301029981de20cc70e0105a081c0400e60c8101c087e8406820662846bc7c040d020921070082c04360203e101d882e0412020a81007d80c043a4203810640822a40f0a0ca1040b801040e4209a503388235c05c205330e7c81de211c706810f3082684070206a1038087684008508bf8f808237c028e038107a281c04110e0b01045f806940e8908df8340809140ff205c6839bc7a141a2108db83408236c0702011b05c082c041b520af10fe081a84088a1cf1039b4236e0f0a0ca1039b4221e3e020921070083c040e02078506508205c12020b010450869a43d4a0886846bc248411a608a10d3486be211a70681040b8204c07020b0105c08046a1187064107828230a119f068105b88328439e20c8101c081a84090200410f048060415e20b010d8082e041197084f02214230e1d4a0c508299c7c0416021b010427814cc11860ee103524231e0d020da9038087f0407021c8500c0833e4390206688461c7c043bf2027881c9c090418a203930440422fe0d020b010f388228416e20c81045dc12040082001b0680422de3e0206810d92876041a02004104c08320407020b4107808139c120108b38db486a92115f0c810fe0874841f0a04428455c7c040d0207a10e188798419021fc101c0812040082044503808328416021b0104508221c120201f9068080ec435f102cb8d8082d0419021c450e9880b2a114f0681000f832c407020981068082ac436020b410578832040d421d310e7881f441e1208a08425c2c0410961b008451c006c07620d008425c1a0410960032844fc04943602033303e8402ae196200aa844dc6c0406661e24816fc380439f202de8437c2ac40602086e82c7c2f040c82084702cd82d140e820e19006082a940b1e02a50528414fe0a7e0668844bc0e0416021b0104c08213a1127038107808188a02370e010f30806041b021ea1008d819a2111f0bc102b887744394a1b608445c2c04109e1b008443c740435f105338f8081a041a02027901f081b440a6609008409c248416820af1064081a840f921cf104094220e124204810e94832040d420b7101948204a10ff09c106a087e0418220ca5076083104110204a50120822940149087b879287c9210970ab104254213e3e0206810ec08213a10df084b04804207e3e02068107008207c16d2086f0480807e43b020d01043bc2e04048a06690f50821ce3f4201f08433c2bc410ce06a10f54873c40ce1086f83408380416021b0101f08340415f21ae10f50819a410d7016105d84219e12420b410578832040d4207c90e788128407b20670840fc1a040b26081e8431c248409021d29064081a8416e20329027f819c210bf0bd1001b4216e1e4a0616842bc3284102e1ea903384214e3e02068101a0836041d420c8101c081a8416820f01055082c043602084f848086c94109703e106804211e0b3608208355c1a041c020bd101bb81c9c0f3606d3000086c940de206aa8421c74040e49083f81108398210771b250680420de166207b88419c20ac0f31082f85e880e04005d082b859282492104f1f0102bf8164c1a221b010580803e410471d8104804207e160200fb05c08051a10370b6907ec4043e3bd20049040b8043c35010817849087284194208138250819c4178a08a08407c1284190207c88401c270410060e41044083b04182205528401c270417f2080302e0870040d8205528401c350412820803019281d441d820c410608811040f0507e784e083d240fce080b8fc0830440d820ec10e0080c94110205c10403c390404820d4105fc8250410071b9903ffc35040aa20c25031241fbe36d20fd883f3c0d640fce045b8ee281ee20fcf07e70720822041d8202710e38829e408b6087103f741fee3a4a1b0106b481fde19020b4083f7c3f64104a1b6901c181e6c06ee00490369801bc0fe7019b03114116e0c820f9902c48116a0fcf0d4103f3829e40f4e0241044083b0404e21c7105f4807440422094103f981e643be207ef04128135c1cc107ef83f781ee20fd70f5105a881faa0fe70ae9066c824920fdf0d41041281fbc1a4a038283f7c24840a4a09250ff881e64005201250d8082d0415e20c810350871143a6207c90e7887894094208a1029483f420fcf0d4102a88309414f207a701208110418820e2503a881894144a07e683f5c1894144907e7841280be20fc7022504a041f7e0ac20cf883edc2f04138207a703d1809043ba20e610440808841d8206010608810943f0107d78db4808e20fa705c10e00808040a8507cf85e08209414f207a7012080be411021c25076081e5c04e21c2083e5c3504184a055102ec412ae0956) (ReplayFast.packedGroup 6 0x38106a480d0437c205810f3087a84130e00010469c6ac408f5094787008257c128e1cf9046980f14115608db0f5080ec404c21fa1058082d041b5207010578832043f820381035082824388a03410e72872141f820cc502228060402361cf10d90802ec10c2090700678231a128f09930d588251a119709210d808232c101e0b4084d5c6964082a0a5884d3c26e4082a04b884cdc7054082a072484a3c251c1c0208cb0467803bc1a42099a84d1c3264082a04988221c10e4082a0c388457c27a4082a05e884cdc6da413361f010340822bc12020443059486de416020b4106d481c0419021fc101c082824388a1e0901a0873941f8204450f3080604181201f10463422be090208af07684267e01320415060a4266e024a1ab884cbc1e9c02f10993870080004129e0d8104b98263e0702003284c5c00641a7204150ff4425fe1782059b030086c1436c1097787ac86e64082a07988493c1904124e031104bb41dce11c607730f5080f840cc60b008221c7c0406021d810770825cc08861ab104a7425de3e02097700d280f8416020b4106d481c0419021fc101c08352406821be102c0879843d42097f04c3c1a041c021cf901308046c39020983837086e9212ff0e01000086ac406de0be08309c7194018e009082a5c2484075206710654878920b9f01710124425de0d020e0103b98259412be09770e7c8234c078a08ab046d87a8407620e31013082c0416820da90380832043f82038105048711439ca1c8507e08331402361b21005c8720410c205cf02a5425de128e035904658205412ee00150309425de12ee04678db481f6212ef09c106a0825dc05321fe507f287e6408ce0bd1026c4119e3e02068107008052412f604990ec08214c12020001024083c0435620c8101c082d0435521c4905b880f9416021de5007782ca41a4204670e1c425ee09c2046b849282fa40fca0ec1062081da4021207be84bbc380412ee0033009280e041cd2018106c0811aa12ef097304a781e24077207b904bb4123e37ca039284bbc7ee417720976846bc31040ea21ad88077c03bc1241097784bb87c040d020e01046b82f9412020293024083c0419ca0c8101c08253c10c60b41072483c8435521c4905b880f9435620b010db28779411420b29069082d9408ce0bd900a28123c010a1bd8846bc7c040d020e01046b833943b0208db048086ac409020f0104318320407020b410d548712416e203e505808779411420b2906908119c12f6014504738123a11e702e504794123e1a8207af02a181f6c36c20bf902474235e3e02029307708235a12f71f0103408380419ca1d8103388228411b609010f54869c41a42048107808320407020b410d548712407ca0b010ef28758416520f6905ec425de0c820b4506f2425ce1c0203b1058082d041b520c810fe08711406820fc1005c825be0002017102444235e0d0208d7058082e04165204438dd286a840b420c8106d0878240742044284b5c2f440a671b6905ec40a4e3e0209010149809e212af0be9076080c9211af0e0105a081c04190203810f0480d040302046a8473c2f04138207050d828013a11971f01070086c0416820701064080e0409021d6906b487824068201810480800043562066900f8831a419ca05e502624184e178209c10e8c82794123201e50ddc83804006603810f30836043d4200010e5881e24080a061b076082f440c250947849081284128e07c90de48728406521ab1064087f04070206a105a0874841f0a09810e9482c0411961b0084afc248434d208d304a3871943562046f04678228208df095b00638024408de1b290d32809a419021fc101c08010406ca0da904258257c160108d383408380439f208d300b2829843d421e6104d080e040d4207010ed082c041702066883b9c7c040d020921070081dcc11c605db0f50824040cc60b010d8080ec417020ee101808760401f60a8101c087484004207650e5081e14370a0c810fe0828240e4209a50e428239c34d2081700b281a1211cf092107008128401e61b6502fb8348416ca1cf906048239c11ca08d68493c7c040d020f5101e887b941dca06e500e98249c3d4207a10f30876c41902038106d0812040e0205a1058086c0407c2093b8594824ea124f1f01034083d44124e1a8901f080ec417020b290d728255c08c707c90194832040d421aa105a0874a4031d093b849d8240212af092107008255c39f204630d34814cc12ce067102888165a12cf1f0105b88328439e20c8101c081a840902058105788063e1202018f0dd24165e0c820921070083d443d520ca9017081994168a05970640839241e420b710db28228413b20d2105b282b9405ca00850ed2827e407f20ec10620837043ff205430db04165e3e020e01024087d94141207210e228269412020fd102cb83d94374a08e70ea88160418121fc101c087394390a00f30db28348416c905978f80817e41dc2089b03bc414ce3e02092101d48339418ca04e50472814cc120204810768832043f820b4103688165a0a67053301c08160401ca0779049d86c0416820c810fb28258e0bf20f64849dc24ec3e0107af83d7835020a671f01070081c040eca00f30d80834841dc21b650dd286a843aa20c810fe0801041412072104d2872140a660b65060441ebe040207af03d14118e124204a10e328118c12b600c70048811bc36521a650134832043f820381002080d941b52003304afc6c04109e068484adc7c0416e21cf1064081a840902036505788240436021d81018081a1212af092304a74254e3d5206710eb282dc419020d6484a7c24841c02000104a380d041b021a69064080e040aca05f68231c7c04102e0813044180e043602090102c0824ee1dc21ba484a3c7c041c02000101a080aa41b020c810fe080e0416821e650780800cc128e081684a1c3d4412ca094304a5833840cc9094b84908380412961ea9049d8059418ca00010231872e212971f01049083804094203d9049d805940002034101548360419021fc101c082d043cca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a8901f080ec41702024504af8128406b2090b06a08380411f609410108817041d821c0104fc832540d82042b046d8276401e600ef01c08046c39f208ce8215c2704092a08950e0a81c9413361f810d74810aa11b70bc104e087694060a03190365423ee13820d4107a8802541fca1f15078a8326413460305038a86c5438020781058a80c5411f5003b8340824841c020853001f8193c07c203b105c0809141652095f001d8128419ca0671046d8144439f2046f046583204102a01250d508748436d21ba5033481dc400921fd90edc81e3e3a820d4104a08394435820c4103c0824243d82078e8327c380416020b4106d481c0415e20c810fe080e040d42048106a4835a437c21a6502c08060439e2064f0f508184c35620001048387604130d06138f80838040cd2011b0fd08184c11a6082304654207e16020da9038087f0407021be100c08193c17c108778340838040f921bc900f5832043f820b4103d0874841f0a087705804187e0c3e094083b9c2da40ee607c90de48728406520c810fe080e040d420b4103d087ce43a420f8504c0874a41602081f0d8041dce0ee60b4106d481c041ee20af10433832043f82038106d081a843c1203410df0824543cc201810fb8873c4073e1ea1049b80f8412b5039f8340838040ff21bf901cf819a212b70681070082e04048a0669008d8298412b602de83b9c1a0412420b010d8080f841702024504af812843d520773064086aa401e20b710f42824bc0ce107738f8083804090200410f048213c12021df9073281dcc0cd201f104c28298412a507738010806043f820381048a87bc43d0a0464846fc237c0ee5091f8f80875040d02092107a8874541a2a03d10f7283b940a2a06e5004f808441ca205c10d6083b0418821c0103c080b4413f20909010081b043d820a01048f86b9412961a8901f082e04048a0b2900c787a840dde066502318259c36020b4106d482bc412460c810fe081a84129e04810d32873c40c260901025082f9406b200ef047381baa12cf0bc10f8083804102a096704c986a840b020c8101c0812040082036500198215c1202084f00b282f940d0a0601007786c140dd709d90ed24264e3e020e0107a886e940ee20ee106848240410c61ed900b28264c14290463823187c020ddf0bc1037782702031f1f0103d0879843b620c8101c0836840902070102d08063a12970bc104e083d4416020b4106d481c041ee20af1064087f0407020da1035081204008209a503e480d04188a1be1048a816043cc21f710e788252c0cca06ef83778150c3f0208210db0804540dd5094b83408380410ce094b0792824dc3d421bf906c28165c000109378f80824841c02028900b280004126604a10077831943d521a710232824dc17c1094b8340838043d02036b06c2816c43d42094b00b2812dc0ef1091f81d8832c416020b4106d481c0415e20c810fe080e040d421c4501a083f043cc21cf1048f87a82124f096504938250a0de7017100004250e1ea20943058081c04070205810379425fe1382097f04238166c022a1b61049dc1c143f010943834080f8417020245059487a04354205a10640836840f921db104a187a82124f08df03314251e0d020e0104a3809140ff20cb10dfc8361416020b4106d481c0415e20c810fe080e040d421ad103e480d040642044500c0873c4124e00008407c3c943d0105978f808248410ce03c5025080f641c420891042281ac408ca00cf04804249e124e1d61049083d440c7603c5025087c94018e0f6903fdc224414520e208493c38040cd20a61031dc18ec1241094784a38249a0cc70965047187a840cc606d30580410be19020706801fc7984007e038101f081c041601068386a082504055e06828161c0b0c1a81085381a08214c19021d810455c2d04360100cf8f0a86e9212570a79041286dc2017702b90250400fe3e0207a1001f87982128f1f010490838041ea2094701e887b941dca06e500e9802ec125600cf00f5800ec13261cf90062819c411420bc50250822ac0a221ea10fd0810bc12021d8103fd410be1da21c790fe0836841c2a061502174264e1242099304ad819c411420bc502cb8128200771f0105b8873c4190206a1024082bc400750597849083d4401de067100b88144435ca046f064082d040b2d046f8f80812043ad20d690480831a43b0204c482cbc7c040d020b010d8086a2416521d81048081204190207a102cb87a8212b7092106728256c08de04a080f5c1f2439420329064080e040d420b4104c0874a4111500cf8f8081a041ea20a1500678264c03d6080f05b88328439e20c8101c081a84090205810578824ea101f0f51010a810540cca1ea9033880ea400c9087b87a8821ea03d71f0103408248403d6046f025081f2406520c81035086a8416821d29049dc2c0412761b008237c719408de08a080f5c7c0412420f5105b8838a412f2095b064087f041b420813044181f2434ca1f710d8082404094201eb073287194042a0091020a8048408ca06648067c1a041c021cf90067873c40d420af1058082ca412cd00cf806787c0412420e0107a8804ec16021b0101d880854082a0665040780f640ce20e2100b2839c411221ea10149879841cca03810f7881192101f09210700812840f920c8103d0815943d421af900b28228202770e0103808204c07020165009d4033e1ea203c5033887aa40cca03e3820a8085212571f01034083d4417020b0105a081c0415e20c8101c081a8409020d6903e480d9406821e610e78824043d42092b050a8248c07c5092b870083d443b020907049580002120f09210700805943f4208130338814443a4900bb81f082c0416820da9038082bc419021fc101c081a840f920341062286f8434ca1e610e78802ec3d4103e3870083d4400021a71010a8228401de04150342812dc0cc900bb8340824841c0209230000802ec09421c650309838843902022901f1402ee1c0200ef0d38811ea128f1f01070081dcc128e01a501f082c0416820da90380832043f82) (ReplayFast.packedGroup 6 0x2010410804bc0c0201b3008a878e43caa1f8106f28035414aa1f55048d8187a0dcf0fa90eac8002a12070d41076a8396400b2032702458083a063707b901dc80c6c0daa1ad5048140c6e06360fa90eac8190413820fb90fdc877840692050b0327836e40b720dc100848080401260ec10620870041b620c31044082ae415aa05c1004f8137c08620207042880b540202021303738288209bf064106a08002c061208510310825040aae0d51033c86e4206371fb907dc8778406360db9026f8103c098509038481873543f720fb904c341a6e10c204228063c7c040a760433866a8126a130f0e55032a811e434aa031b04c3810cc018e013b85e08370409aa021103008027c3a1209d10289820143fc2029100dd8310438021c9103a88235406c206190463c04bc1041098785e082704092200970748820143fc2029100dd83b0418821c010e488135404220751046a80d840c320c91004f8208436c2012f03008045412361f81052a81c141bc9012f8e84804ba12370bc10f808270417ca01150f1c87e04163200d5072087d5412ca1eb9029d8126e1eaa09008097c2f0413820755018f8729417121b550f3c86e440f9608d08481c240c3f720e55032a83ee434aa031b0097810cc3f2201e706f282954093600c7876083a44093f040f01fd4126e17821d4106e08070404220601050082d5413a21fe10148806ec38021c9106dc80d841922049b030fc187c3d7101e785e08795413a20513074886c1403cd012f85e08270409220097074887f84052201bb07608700439220db9010880d840c320c91041086d8409361eb9030f829541bca08f78d8281c140467060104cdc04543f01049b86708126a0c3f014905e881c8a0a071a7100004240e1f521d59007083ee4120500e38490813fc10ae0e210e5c8004418ca08910250413fe09fe09208481c2f040c020dc100848080406aa0ec106208700439220e9102a2827e412120c010eaa87ee43a82064107008240c3f220d55072a8195408f21eb903658695410be0a0105e880e0439120727078087284194200e30540837640a060555052a8379412aa01510702805540d2a00850f40816e43aa201370fe087e94390a0b648071c7c040d021d2101d0832041b42004102d0834041d021e81028080c0c357109038ea081904020a1b090f2a811ac14020e55032a811e43d721a55042f82f44070207270e50832840a06073306dc87b6403b204310684411ae14aa0de48327c2f041f521d5903004142e17820f81018d81e041f521d590285423ee12420e0101d4839c412bf04a10e32800020077050f001d8095408560138801dc10ac0eb105fb864c809540931042b85e880efa117f01b10dd241a2e0d02076f00a380e041e020f45038086e1416021b01034587c040d020e01045f810ac364a001b055886b840e8a1a8100d8800843f821d8502fd873e43d4a00ef0342417ee0bf608848215c1a041c020d0100208078419021fc10e9083e1435021c550530807c20d171ea102f981a2a073f0681057c81dce0ee60d0081cdc75041102044107608310403820c5501cd41e3e0db2052480d1c068c06c106af854287a82023703950300421de36d2014703cd80ddc1127019b044941dce0ebe004082e1c38e40941014f834082f4410be037703cd80e041e02070103118092c354205f300a741a9e3e0201a5007c8177c1a2204550d9280494109e06a702e1422ee117606808135c1a0415621cb101354247e3e02068106808010403c20c810fe0879240da2074500d2809e210d71f390e90821aa11bf062f0ffc421ce10e60e0082f5c30140bd61ea10435c19a410d60e008493c19fc38e109478340819041de21c8904a38690402820855002a87e541f2a098904938237c123d081f8340809140ff20d85040f4237e11be0773043b81f5c023606af03c780e7c08560659001d81362073f0d19001d87d620f1f1c19001d8006208571d4103408270412420d41021581e5401b21bd104a0808440b821ac10760870040f0202d104fc80804192a06c10f60828040f1e09d901cf82c0407c20245009c8257c372a08fa83c7c1a041382092103c781d6410a6003f032786a2407c202450ed28257c0e0a08fb82508012e06b21f8083c7c2f043db208ff03c781804172a03950db041e3e3d2a1ba903c7410ae08ce003a8357c2f043b2a0c590fcc801ac1b2a021102e083b04380209f9036081aba023703b1058082d041b52070101cf832043f82038106a482824388a03410e7283f04198a044502c0879840302011a8357c1a0413820921035781b6c13b20ad10fc080d640942039f058080f84048a095e81cfc2d041b5207010578832043f820381035080d0434ca01810e7880e7a007709c106a0800ec08560b0105a0836a40e020af1064087f04070206a106a482824388a03410df087394390a0fc106628111434ca05810f308060439e2039f04ec8046c0096029902ca87f941fca1f1504ca83c54093208fb064c8268c1d2a046b0760827e4052a0695004283e94350a1ea1048186de4032a00e28235c2f043a820dc100e081804140201e90f4a811aa0097004b0ea0835040c3e099b01198027c3a0a05d1020c827a40bd208af074a823dc1d820dc106088150c0dde012f024f423de13f20769014a812bc0d2a00850d4a835c40d3202b30d4286de411ee04e88119c2f041382021102e083b04380202d103b4808040d8206ef050c803a4131602f8830fc2f0413820d41018c82a5412320495030f80a5200970bc104e08350400960319048c812540c3e1da48025c266c178209c106a08012c143200e9020c8262c0465004b8ea08350400961d0500634012e1a8209410108817041d821c010168808040d8206ee84cdc3504392a08950e0a81c941336004b04a04046e3e020e0103f0832c402e205290f508046c000208610e348246c130e04f90d9080694118d00c78182827e407f20ec106208370418221ff9037740e7e12420e010077822840942039f0063804ec0d3600008215c1a041242)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd6903e480d0439e204a10077805c400020c6901e28219c0a7e06708419c248410660e0083f5c190412420e01002a8027c04220ec104fc8099c1b2a07b90419c007c0702098106c080ffc36020b410578832040d421d6906b481f2439e20c690250803bc075201710433819c40002053f84bb814440de20bf081ffc1a041562030106808251c19621b4901ff4099e1382026707024200e0c82031101954099e15a203048195c0cac1f320f4901334202e0b4e1de101018775204cf04bf03b182f441eb2010f826b809fa0657032b00878099c0f72080b01ac8200c1d820be9029f87e24005208328405c202c1381032b800180d041b020ea1064080e040d420b4105508212c0f71010f871c8043a04ff064107cc8208c100e1f95013f4208e0c8208b50d4c82042100f0e910ff080a441d821c010e488304406c20c9104874041e0d02010707004236e128e08768087c1904021e096503b1816241f3207b9067083d64083608f28087c190404ce07ef03b1816241f3207b90087823cc37320f590d748236c064a0751076083104042204410403415ae19021d3105884043e39aa010e8133c19043f2a07ef03b14043e0f72041b07ac8043c3ba202b7005a87904188202670dcc4043e35d21b98820dc24840c261d29043181a840752041a8403c090400ce0bf90035412ce138209f90440812cc0c69053f83408205c1106081301c086c041602098100c08213c0f320b250ef481ee400920ab1029f4200e11020803012041c4e13821cd5041087da43e6a0e61049283d640f32061303f38218a0ec707630dcc420ae14ca09008361c13fc1c4106bf8309823ca0ec709c103b1820d40d7e06c3004f839440b820dc50620870040fca06c10fc080d6403e6082b03cc407ce0d0201f3070041b0e138206c30e6a820dc0e260359040383384021e0ec10168822040ad608208087c1a041c020be9008781e6403e707e7040b80e041302018106c0803ec03e61a8083f3c00a40f71010f85748043a0e2709c10fc0830441d8202d106ea81da4064a05d50fa8822041e6a1b6103898201e1eb2053b030941c4e19c20e410389877420d8709c106e2823cc1eb206c30fc0830440d820ec10e0080c94110205c106708201a0d871f0101ac81b0c1d8202710e3882fa4104a010f03cc816dc19c207e705a483f643842092b0085801243da2082301954043e021e09248361c270405a20dd503b480c940baa1f51044083cd40d8608210db0879e43ed21b910faa81c4e0ffe071303f541b0e1a820f51036181cd4092d06c383f3809043bc20ac10eea423ce0d02059302bf8038c16021b0101c082604030200fb0d4082e0435c20d00835fc3e640d7e1cd5026b83d643e020921047981b0c07aa1dc5001780e041e021ca1027f800443972040f0481c0ae4366a04a1059a82402081f040f03cc41b0e0d0209c107008038c0702098100c08360401f6002f0d40837640d861f8101ac8240c03e607988361c30441d820dd5019281b0a04ff064104c4809fc013d06bf84e0820441d2208050ff080a441d820c410e00872441822021103a886d4411aa033501b0818643f02009f041086d843cf21b9103ff81afc0c4a07138389874d20ec709c1069a838e40ec60799041a819040b6e08d7014182624013e0473013fc084404fe06b68141c0a0c39aa082707ac803840a6a04d706e281b9c024e038103a8800bc18821de102208086c3ba908278490823cc104e06c701ea8217c07021ca10250813fc080d06c783208049c064a0751049a83b0418821c01026a820143ff20441009a81adc161206c703518038c0702002f02d386d5402021a790f1a86e420d8f0ed902d38217c0f72038103634209e12420dc50413807ac01750613830987c0211af092101a286ba41eb20fd9028181284057208d70f54838d211af0681007887bc41902038100208060401f602fb8d408218405f5076384e0824840ec608d701418035435d20fd50db083d641fb21ff9030c8140c18821c91025080fe40ea20291031a8189410220d9506ec83e64146a00fb021180e04078a08568141c0a0c10220f9906e28049c0ea20c410ffc86d840e0a0ed906ca80de40c1208ca8309c08d4386a09008465c3f64119f0561008540a0e1382080501488310439220751030c80a0c35b108d784e0830d4086a0f99035b8144c100a00d505688235a0ec71cd5041a81d8a11b71dc500934261e070200e38e508328401c5040f818d83e6211e71ef102bf80e0407aa002e8281c1a041c0207c90e508320407021d2104c08360401f602278d408041e10c21ba10083834020dcf0dc50093803cc006a09d90e48836940dce05a7011341b9e1db2010101d2411ce013e021106e283b04064a012781a886b641bb209d9009341d8e0c8207b903b1869041312009f0108839443b8a0ec1062083a440fca04a5035b8029408e60925027083d620ec7064103b180f540dce0f59026b86ba40b4e0ed900808140c0702001f06ca86e5411e5050380c0803ec35020dd9002480d44064a075107608310417d204410ef487f541c8106e784e0815fc0d8e038100c08360401f61a8106ec801240dce07c9064082dc40a060ec10192818941faa03508281c380417d207d50dea87e24014a08a101128140a0dcf09210250813fc0bbe1cb901a282f5406a209570ef441b1e39420ca10363411ce3e02068104908164c0afe053b058086c0415620301048080f8401f20d0102ef8260408e604a083b1c00bc07020f01038087bc439420ca1036383d6409ae0b3101bb81d8c109506c78ee28038a1207064101ea877840b4e1dd500478240c1d820e910363826240d6d090385f4820ae164a082b0087c7e24021d06c786ea80c940baa08810dc8835440d8d031b832080c6c13121e9102c88240c0f7206e6830fc13fc397106e787dc81b9a12370d5104ea41b9e3f720bc10ea0827040dce0e55032a811e40daa1ad50d2a82804075e04c300e0807541802057706dc83b0418821c010ef080b440ed203250fa8822043daa) (ReplayFast.packedGroup 6 0x1c59060887c841d821ff101854259e13820d4103d98259c0c1f0e4101208124c1aa205f503074259e1382088101b083b0438021c71060882d843f02082100c7c7da43cf20c2081d9c27041fe203b3044080d841d821c01060882d841ec21f81041087da41cc103b384e0839040482049306a880abc3f020c11065283b04188202d10f6a86d54104107b383d980ecc13ea01f50f7a8063a076703b3031b8259c03ee0e4101208354412a50967877a81bd435ea096684a9c254c12b60493057a87dd403321ec9016080bd4037d07b384e08350439ea0cf5027a823d403ee07b280c7c750413820d4104b38125e02b20659024b81ece1c8202410249835440f65049784e08220406c20ec10e00871c418220b610fc0820843cf2049684b3c3d440766063704b383454031d096780c7803d4393202c900df4063e03ee0e41012083544031e095384e0835041ea2051504a94063e13820d4100c787dd412a504638640871241ac1018f84e083504031e01bf00cc8254a031f09c106a087b2412a7049303d940ece3e0206810320827041a820f7503ba86dd416ea03750eba807dc1c820241024983544055e1f8106ba830440d820ec10e0080b4418620c0102e08208436c209410ff8802141cea06d502ba825d402ea1cb1042883ec4186a020f0e98879d419020b41015a406fe13820d41041a818dc125e00950f8a8265411be0f1500df8208436c20b890e1c86da4076604238ee2876e207670bc101d9839041cea04230300837040212020107608310438020e910618837540ed2067506008170412a60e610ee8828940e9e0599010d81384098e049902db819ac11b5074f83a78025c1a52023b811d869d212a7095304a5c24dc0b31095384d1816dc0cd6021b02638236a0cd7066b0f8041e7e3a8206410eb88086c0f3e1fc5053a8214208470bc10f8082f9408421e390263876e408460ec106ea81da41cc20179051281a241346059902db80494120205e103cd40ece1782088107608370404e21c7101d94108e04e21c710e108108a037f0bc1016882d840c321a610760870043922078106e08070406c202910330870e414aa01bf02cc8254c1296060105f286da43e0209a302db824043a02021b02638178406ed094b8f8083ce436d209a302db8240404360de10ec08131c0f35095387308774412a606e9064c4254e07be0bc080dfc2f04041e093707308774413a204910302809d40c0108df83208021405ca1b61046f80a52125f092f00fbc2704110201f700df424be04820a7904ad40b7e0d1209e884adc2f0413821f810608832940d820f8107608310438020781016887a2438ea1b81041086d8438420b8902118180208d71dc50235418de17821d4102a087e641b6a063706088329404060ec1062080b4411021ed504108124c36a9063784e087e04092608810760809c438e21c210495401ae00d60225031b4124e13820d410720809041aa21e7904da8124a126f0689064c40ece0c021cd10f1c80eca120f09c10fc0807dc1c82024106a88232e3a82064104e0835043f0209b50f3c8208405a20b61076087004042202d904a0831d41ba2085080fbc2f04110203610760870041b820b61041086d84022a01f68211c2f0439a21e390eb8402ee16c2031f00ef4056e02020ed900ad4101e1c82024100808023a0d8f0bc1060883e041d820781016881da437020127841081b9e1cc2088f028b4209e1382008f0fc0809040db201a2835bc199c1a01047383388388412bf092107008031419ca095e8141c1284078a0000846bc220406c20ec10e008304416c206ee816bc75040c820c11036083b0438020c3106008083c05ad040f85e8837c2092f0bc10ea0811d410ea0074829fc6de419f1048b832087ed4041e048b01204120e1f0203af03c086e04041500c38d6c82744018607508333c199c1c010973867087ca4103f096501c280c5e10c20791018b8203a103706d301bb422de0d02098107da83404180a02b1037c41c4e16e21cf1064081a840902004105788222a0de71ae100f8403ce1c020981055080e040d4200f3075081bca091f0bf9024741b8e1c0200410550832040d420b71075081bcc114108a385808228c0d0102a7803180a9c0dc5060b85e08211c0b36060b0daa412de3962026b0f5086c0402fe1e608195c02141c090393818c874640009087f85e082c940a4a07b50e6887f1207ff064101578188407fe087f01c940ffe136a0cd901c940e0e00520816831bc2f043a8209c106a08765418b20459042c87814376a0bb501da827243b6a0db50d9c818dc114a0d250120822041d82087f0138871c40b6a03828259c3fa403690637831b827041102036107608700417d20c110ff082d841ec21f8101ac826d40f7204b307cc80ffc065604b70340838040052081701c08260403020d81000086e640d120f5905e8803ec10661a8081ffc190439aa01b50f5a80b0c009203ff03cc800a4102e03810e5a8219c03e61e31075a81ad4376104b3825981c4c065504b383dc812cc1b2a08b70e6a812dc0052081701c086d84104206d900428775406f21cb10d5a81a5a116f04b7009286c0400520812825bc1e6407ff1be5059282ad209670e0102598007c0702098106c080ffc00021b0105a082bc410260c810350800a40f921cf1025b825da096704b3045b825da10cf068107008260403020d81068080d5c0cd108b7820d8184c0a5203d90240838840c5f0c8105b8412ce3e0206810092800a410260883040b80ad4070203b10e8082604396a0d010480878c402620cb50dd8420ce02621ab1068041fae0c8209c1069a838e4062207eb0419836540e0a04b30760813540422062f0035822dc0c6a03f906208219a116f1b950dcc4219e3ff2044103518018c36a9062f83208019c34a2044103178099a106708330433822dc12ee081b0479422de1242085300f5822dc103e04a104a380ec412e604b50da482c040de20b410578832040d421c090e788120a10cf0921070086c0416820af1064081a843ad2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d101f98124205b7064106a08214405b601b684dfc6a141a01066783338051a1377043504dbc14ec0d7d09b38ee282ee213270fc504c9426be12fe1b608375c193c0dd608208149c771435a909438ee287a320dd706eb0db0420be0efe082f06504165e17a2077a84c9c3a340a1a008f076c8364209271f490362807143b521e75041a82f440925060b85e88261a12ff0bc104e081d0412fe060b0552834d414a106eb85e08124413a2068d05ca8180207270bc101c982702129f1dc50ddc40dce0c82005501b98027a05570bc104e083704182202aa8313c320407020da1024081c040b42062683e5c2dc4114101338158800220a7f053f0d4640a9e0d020e01054680a343d41053f83d2822dc350a053e843bc124413a20bc10ea082c14391a0236848dc03140de204688117c2f043a820411011740aae3f020c8d03004043e1df206008401c2f043a820459042c87814376a1db506da86ce41006010e82d5c16ac066e01c1060083b0438020769044081b04121d080384388200a0b57034300604233e0c5e1d308233c2f04138201cb023383b0405a2088101208086c14f21f81065283e04188207810f6a86e040a861dd1073080884043f06010daa872941c3101cb848b8150c0f6d091783d7879040add07b785e0877440f6e0e608233c270438e20c11023387e02033f02bf04e08067c0d8e1f8081d9c2f043a82064107a881234111a0959004687c3408ea0f0d043a805640e1a1e5904fa8172439ea03d100fa87bd4361a0b0d018680c44076509ab834081584054202b10eb08340410c21d0d003087c443bc904ab8308828441d8207810608808443822078681a1c18441fc20a1101a183b0438020781060883d84382204aa81d9c0ecc39aa09ab041a8245c0c8209c100e58703410aa0055004f808441ca205c107608310438020db1055c87a240d821f81010f8233c0b561de1068687164352a050c810fc0aec08cf0a79041283082039701cb0d788000c08ce09c103198087a0397046700e580aac01c20559048d8251c10ee07d88155c6f440afe00e301c08246c10bd021f8e2c8087c3f0202ab06084087e0db20ac1010f8090212371de102d587164123602a703414072e13820a0d01ea8072c3f020c110360800341d821c010e4880c94110205c104868390404820d4106e2829540ab20c0d007086f44006e072701c087bc4394204ff000886964068a1e550099804340aa207cb0f06809541c19013386a083804128202af0112871640002072b03ec4072e3e02092101ac8072c0ab200e10de8800dc07020f010f788728409421dc5027f8696400221cb9059a82404366a0a59002dc09540635091b83208194412360d51002d4072e16620fb884d5c38e4135502ab87608220400ed092386e2823ca1357083504d58245e07e208710de8803840ab109ab84d58119c122e0e410220831040c62092302d583d2405550923876c81832122f06410e0680154013e02ab0108816ac1d820db104ea419fe1d820211004f40aae1242003701c083c043de21ca1015581282119f07ff046740aae119e02ab0070837140ab102ab8f8086f440bbe07d90e888240414ca061e8467c233c130e1bd08467c03840fb208db02ac426ae0202025902d581f6436d205610f4086a840b420c8106d080d0407420003018982a020767064101d9828343f2a020d03b082d140b120fb90606815641e9204350438826ac05ce025903048119c119e07d88173c04041db202e684d5c119c135605ab0ef087164040602ab0047819fa135709c104d58124c122e1bd1052c8248c04820a790fc0830441d82076900e54248e1382088101b083b0438020c1107b087e0415d20e6084d5c124c37a2091704d54063e07020f0103354245e0b6e0125033581e6a076709c101d987034013e02110728817041d820c410e0080b440ed21e8903608208436c20695041a8245c031e1f808249c0fc4130d091784e083b6401aa0705012c816ac181a07d903048295436d20561048b83fc407e21dd10de840ece07661bd1041a80aec0926015b02d580fc41e920923072080d8438020b610db081c14181a0a5504c34124e09260f4901f88261c0fff1dc507dc4261e018e057f04c3800ba0b17061107f0828441d821c0103c08304416c21c1102c54124e0b561de10e2c8080c104d028b8f80836040c66038107aa8335405150917807f8218415021d21001080e843b420c810fe0836840d420a090e428168413420b2101508245c3d410923849182702076709c101d98056c04b202bf07f88124c12470b190db08259e05a2078b05b04124e1c8203610e0082d84106a1b6103ec81c1436d2056106068182414aa0f4900858124c0ab102bf84e08094c1c8202b701b080354057d025384e087ba4163202530ee840ece138203b3012c8259c1fe2080704918067c3f020c110760821c43be21ff5016881da4064a1f5102ac8296434b21b6107308294411a21e550411810340ffd019f84e08067c1dd21e7900994067e1382024103d380d841cc21c010fb48067a124709c107208059c1102036107608700418220b610fc087da41041096784e083d2412ce0a7901208220406c20ec10e00871c416c208210fb48308212a70d4105fa83094060a080d05124259e13821f810608832940d82000d07608310438021c910ffa80b4413f20dd503b4822043d120ff502e08755436c20e410120816ac0d2a0a510dc4820d412ce095302aa81f64037f1b6902b082d941e421c85064087f040082034100108256e150208ff808386a0212cf0d4107a8817d40fea1bf500bc83984082a0a2484a9c350412a61dd1037d8350417ea0c2505128259c3caa08fe84a9c259c092706890d2c4259e0ab207d90db48158402161d710d428138410ee0a5902db819aa076709c103f082e140766096701fa86bc4080200030154877d43f820da102c2837d40c8a0c0902498220406c20ec10e008304416c21f8104138208406b21c590ff880f6a092709c107208090409260d51020480abc3f02) (ReplayFast.packedGroup 6 0x8210fc0872943ed21f54854fc7234360a0512854dc13c4139909fb85e0875040376049104e887e44172a0f9104fd403de0d020a81007b82a2e3a4203a1064083684008205a1034fc3a043d02050101154201e17820ce1040381f0c0d3e1dd081fdc0fec0b221e91010782a2c00150a9784c080f9415270d0101e5c21843ac203ca8547c2f040c0203fb010782a2e03820ec103b4820fa07f70bc1046580fec1d220805014883b0418821c9106e0830443ca2061906488180436c208210377878e414a21ae90faa40fee17821d4103208274409221e550d8480fec0876013b03008002c1d8203550228807343fea02d10f66830c4064a1c91042886d84121a0ecd0528838340d9a1ae901694232e17821d4103208266c13a204910d84810ec02760601000583b04370204510168830c411020781042886d841f020e75032883b6411961b90821dc2f043a82068d0028820841402043b01684266e178209c1074880a441d821c9106e0830440c3206010db0820841db2099a841fc3384107d0a8785e082754154a1a788541c742417120512853fc370404020ec10e0083a4418020a5e853dc3984359a082503ed408de17821d41032082624013e021102e086b041d821c0103c083a4404021ec104e8808dc092106b38340838043be206b284d5c2b34120200270166426fe0d0209bf01c0806a413561aa10ea8832043f8207210e4282c8405121a8503218002213570681015080ac41a021a85059083c84399a0c81035086b44199a09aa84dfc1a040b0207a5015082c84056209be811bc742436120236853bc338409c207c30730429ce045e0490840dc33840765075f86048002214af085f01c081c0414ae075f040d429be13a6066a8535c083c0dd50a6783ac8297c0b510a6384e9810ca14bf020f024f41d7e099a000301bb86c040ebe0340852dc1a041c02098100c08021c145f08b10058821320ca70653038581a1c145e0196852bc2cc4357109038f8082484002209030e5c4294e119a0a80803bc3444119a0ae08527c0f54149d056384e08370437020ec103c080b4411020f8102b186d82147701ff051d40ace186202d90760870041b821fe105b081baa05cf02e701594194e0d0e065303698066a056702b307d4801da056709c10173801dc0c9e1d590dc080acc0f0206d90251401de03ee00768527c293c019a1f4d05214293e080e0a4b834083804148608b1054080604148f038104f74290e142e0a3f8281813fa1477020301cd40c0e3e021b01008587604060504078490838041e9a074d0da682d3403ea034d0d7a875341a9a054d020380ffe06921de10d468393404060023006580e6c03fe03ff036240e6e07ee009f00ad8209a07ff068101ff80e041e02070103c286e141942084f0d8080e6c008201e1064087f043a420f85037986a020737084b04e781a140c7503ff85e087c043a820681032082604030202fb054086a04129a1e4d06ec8218400920d01070486b8403060a010d80805543da203090da082d0419020481048082f940c020b5505c480ffc1312009f00a8808441d82054481ffc0bac1aa2010101ff81a0a080f0bc10f80875040d0206410d4c87e540ec2058905a281b14029a0e55000f80e040b02098100c082a0435021e4d06ec821841a020e09014086b8436020b4106408120406921de1057086a341c9a01550f688080c004600cb04808101c14020be501cd82d540c010a3784f081b8214670e810f0a82402145f08610540428ae0d0201e101908340410c20b290e864289e0d021a810d708176a08c701c1060087b041d821c0103c0822040d821ac103c34213e36020b010f8087604109e0901002087444036204628511c304404220782850fc2a9439a2060082c3c070418021ec10760870040f0202d10440808040d821ac102c3413be0f8204ee82c3c027c0482058707204286e070202ce82c3c27040aee0587042340b3e1b0202ce850bc27ac13a600030509c0d041b020c8101c0803c43942082a8507c344401e21ef1064080e04068202cf80018053a00ff045506884037e01be0d4080e1c070c01821d41003f80f0413ee045f006580b3a01bf00df01774282e0f0607a2827dc248439420ca1042b813fc075204fb07104280e0d020e010458802c40c9a1a4d052687cc4049a1c4d06268113416d20dc5042687484140601808483c7c040d02004d0fc681dd436ea0f8d03c686e34171a1e7505b4837140b2602b48243c2a0410c2076e84ffc19fc13fd095b83908161419021fc10e90807840552095a806fc270404820e4104da8037a127f1d11027380044127e0f7084f9c27cc35f2038103c24162e1b8a09b684d7c08441ca205c107608310438021ff5016887b54040206c1022f826ba0cff0611033f8162a140f0a07004f808440b821ac10760870040f020611010087b040e82048700604281e0b16074100608281c08be015b04834281e0d820f810e0081e0418021b81024341c7e3502071f00044121e17821d410152839e4090d09ff84ff8030214070c8101c0812040c2609ee84ffc750400fe03c104fb8117c09c602cf8167801ec140109fb82bb8280213ef0bc10ea081b041f021c0103c08300437020a01003d8180213e7068104c08060415021a810430834040ede1ae1071086c0435f20da90fe08111205f7068104c08060405f60a8084f7c7bc401c506b78340815fc01c6038104c080604350206f1009881ada13d70b6902818053c13a609e781c087bc4105509e3870080e343b1a000084efc16dc13b70c39012a810e201b70a81006d8363213af0689012a81d6205c70bc1022f8162c18220f81006083b040f020e910dc080b8c036909d38780801bc0702098106c08041c01f509cf851a8228a10571f010490800443972058d0e88820ac094109cb8d9a82402138f061305b483c040702014e84e1c7504131a018d01a84053e1302018106c0823fc01f5081b85e88206c029d016380708238402c6057a80dbc350411c2057b03b481bfc0f4d0433821987c0207e7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f881f9c03843a821f5503b4832441d821c9100e080a4407e50a8f8ea082a3c39aa038f0ef080d2401c21b5905ac8193c3ab20fa900ff8370404021b810760870040f020db1061882204180205c107c08083c013e04df039c8104a071f038f007082cb2071f038f055182aac1be1038f849682aae04160a0b86e08080437020ec10e0081e04110205c107c08282a15470aa305558038417b10aab8070874b40a5a1f29009c81d64155606178ee287ae215571f0104908380415560be500d28185c1d021aa10ea8816040b420c810fe080e041b42064f0eac8010418e21ad10f0480d0437c21d85048a80c8419421db101d08370404021b810eb083b04380207810748836c4186208810600817041f02020f004f87ae4071e080703a58779414520891034881c243a1a0e71019740e3e0d02079102b08340436b20e090f1887cb409be1ea101c782d640e760716830bc75040d02064102fc8140416b2064f0eac807fc08260dc1010081ce439121e910760870041a02050b06d8830c4110205c100208027c190204df0d508185c36b10aab818387c040d02064f0eac83ea41b8202010dc083b043802078106a283a440a8a0db1061880c9411020c0102e083e04041e009f0f5c82aac09d60c810d5087a043da2079102b08240436b20f0101c0826040dee0d0105ac8382409bd04eb8f80827041242048106a481124008204710e9881f24381209010f6887a043aa2058102d087f0407020da10df0832840742080703a580d141d6204a101ac87e04122e04eb00eb80ac43e1104eb834082d640dc2041304f080a04361204eb0e2842aae3e02064104e0824841a820e810d50875440b420c810fe083684090200410390878240f921be10ed880e8412021ed1040387a840e961e45075882144094203590fc08245c15560b590da08188408261b9104a086c2404c50aab870081cec36220aab00004282e19c20a0a8403c75040d0202890f188340439120861050082f843f221a8900824120e39621fc88551c038400590a8f8f8081a041c020a8f0551822c401620f2d0d26829343e62002d039686cb438a20237053f8120c3a420021064087f040902032106268201c17ca01e9048087d543da20345003042a3e17820b2d019681f3414fe0237040381d54151d0aa38551874b4129a1e4d028d8120c0ea5080785e08201c0c010aa385518148c000e01e30143804b410521dcd02f880fea050f028705e0406ce1c021ba10f08834b20ebf0a09039081d7a03c7052d06f88078a000f088907e683734000d05238ef080d240a461f19029c806cc099d0523811b8148c0e320f19054bc077c0e1e08ca8291c29fc151e052280f1c2f04000e092d07e6804b4050f0a7f01438180209070769064883b04392201c101488297a0a370641028d8120a050f0ce103e1820fa15b70ec1062083a4403aa0a5e8003c0fec3e521ac50414808dc14fe0a8e84d5c26ac3e010a9f83d887f22099f1d4103208270403be01bb0e008300405b2036101078124413a21f910117828041b821b810f1683b040f020851016883e0410421b61036c80944099d01b3832082624013e021102e086b041d821c0103c083a44040201b30f60829ca07f703fb011b82a7c027103fb85e087c0407f6013903ac829fc156e06010f5c82f6417ca1dc5000382d6439620adb04d587c040d021ed1071681d2c054202b10143832041e4207a10e2487a8403c60381054b4078e0c8209c10490822a411720fc90e5087c2403ae04a1071c8078c36b2099b04658297c3d2201c101d783b043f0202d1008a8208203c7060900f183f440c5a0fb08143c1a04138209210224801043a6207c90f848340403ae1c89025080ebc1c721f81008a82084050e044683a5c380435421d51064087f0435a203410190875841ac200610dc487e941d521b910000810241ce20572856dc7c0412420e01018382b6c0dee072f039981cec09960901034380e040002074b0f6886a843aa209a907a2872841ce21a850304832043f820693051686b4406420cc50d8887584038e035f02504001e037601df00038297a15b7048107808320407021aa1037b87a040ac2052281fdc190407f60a9f853b87c6215470bc103aa82a8c15760bd8856fc08b4070a1aa5023082e3415bd04c382af8130c041e06d50e5887a840c120a9f04ba4130e0aee06d50d82872c40c7e097484fdc190413f60b090f4880b5c09850adf856f86bc407aa03490e1680fc4089e082d00634113e13de03810616816041302018106c082a043502082d029dc7c040d02092102bf814ec044609010e4082b843c2a0d110e5c8187c145207c9022787a1215a70ad3032042b7e0c820f4901f882b4c1c020adf056d810b4159f0acf041742b6e105a0ada8571c07043fc20b61053542b7e08660481064081e8416e20ad7056d8250c054d0adb830587714156609b8856bc2b3c0efd0ad384c48027c042205c10760870041d2202d1010081baa156f088101b083b04380201c10ff08297a0c3f03f1030f42aee0d020e0107a482aec116200b1032686934149a1f31012687134005a1c5101f88748403020c8101c0812040f921ef10219820ae09fe082a855dc2aec156e1fcc855dc2aec156e0138855dc0fc415760ad3055b8793215a70ad3055b83f3215a70abf055b81f32157f0921055f86f34158e0acf04178778406920bcd01e680fdc013e0ab306e642b3e3b8a06548565c083c0a250ac78219812041e020c8101c082dc405f6077f0ee68373415871dc5018d42afe13a60503050b82adc35890ab38e8482aca142f0433027f8285a15770889055bc7424046e0ab3855780a6c1565012383c88048a118f1de1034342ace1566020f00e0807540aee0ec1062080b44064a1f51044087b54118d0ab384e883a441d82013a814dc06ec09c6029a8557c30440d820ec10e0083a441802029a8555c17341bf10aa384038027c04220aa302e042a9e0f220ae08403c201c041e01c1060082a8e1d821c01016881da40d820bc104e080c7c36c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cb053b41eae0f5607b68401c73540c820f490401816240d8908038438819ac1e020381053b80d1e05f6094c8209c190412420e010209809b4379a1c6d063683d24068e058900e240d1e10e2048703bf4104e1e920681032083804082608b1005881934149a1f310e28874841902048101a381624089903478320819ac168a087101a34104e0826064105a28200c3f9a07cf043880b3c0702070104218735408cd084385808210c06a6003304dc40d4e06a609208401c2f043e0206810401811b410da006d04d687dd435aa1fad0551813ae1f5a0ce103e1813ac03961dd1041f8129a15470e0101a48182405421aa10ea88168419021fc106d080d0406421db1055180d8a1007080303e78248408ce0a1b01ad80d4e14d2056903d680d4c08f1035b843880b3c13a608db023fc0e0416920701008580c0c3da20033023f4119e3e020de102f08119c0332035a8233c24840fc204670534815a408f20871016780e04375a0ca10278819c400520a7704144119e3e02035b8480821c413a507cf8f8081a04124203c90ee48232401921a5505d6821c4059e012301dd81f3c07020d01009286fc402620bf08401c735410061a5501ad82eb210070803050dc0664392a1fb904388286c003d0803850580ed419c208028209c12fc1f321d990ed487d24075a04128549c2a4c0d010413867081f0c08261cd503edc3984104a07db0ed6829ea0827041303b8829ee03960a7b02334104e0c820b4500e586d140d720a7707308104c08160399041281bc40262002903db81b8c057e052b034f81aca08170e61020982094350207b702958133a057f06810e9080e8419020da1002081684154f0aa70680406ae3a820d4100e080844140209410d848354403561b90823fc29dc097107cf8f648695406b605f10e6a829da02e71f010770805ca152703410efa83a8419020da1035082a4a0357036100d58208a0b3f081b0f8081a040b3e07cf07ba81dd436ea037507a48190408fe056106d68691404fd04a38251813ca08ff047f027941f4e1b8a02b48279c190406220606823fc190439aa047f0f408160407020701027980c440fa504f382d6803843ce9047f83a4877841aea009382a1833840125059f84d687dd40c820311013f42a8e374201ad0e8641f3e0c82031103e742a4e389200ad055082a4a0f9f07cf067a813d404ff051b030341f3e0f9e0af50e56806643d9202c1017a809fc39aa0aa30ecc8190419c20f4902cf80e3c13a602cf04ad80e043cd21bf1065081b1c08fe04f3014780afc1312040b00b5c77143f71040b82058045a057f09c1015f87e0414f2082500b540a3e3e020791043082a040742028f06d0838b40b420901065a80a820817028904f48380408160c690257826ac0dd605e900d780cbc04a7092103788031408d2067102888205a095f0bc10f808380417ca1ead0fb083ab4196a01e70300837e4392a0dc1003883b040002076904c2832140d5a04ae8279c1a0406820ea1064081a843a420aa10d4082a0410c20d010098817a40dd704e10375411fe138204e9023f813cc0db21f8101298055a15470869033582a8c13a5027f8670809fc35e2069f0001409fe04fe1d99055180b3c070202a3039dc2cc43f7102a3846d82d2402161ed1001987ee204ff0e0101c78167c099e069f007b86a04374200010378809fc0bd1059f84e0877840b3e04e9023f803840d8e04f3036c87e04020201568279c208409e602a283e7c3d240f9d069f834080d041d420307064081a8435420aa1034f4055e36820157005d41f3e0f9e07d3039d86ab40a370ce10251c1f0c039701cb04e041cee1382073b04e4833840f8601cb82a18072c094504eb83d7835440add04a38dc081e8c0f020a79025141cee141603b503b141f4e071e07d283e7c181c076a1aad04e481d8c071e07ce83dbc27043682002303ed81edc01af00d7004f4222e0cd6088a8243c2dc419420c8101c0812040302066b024341eee10421b61005981b64009d060784e08181c013e021102e083b0438020769010081b0419c20e6103db81eea0b4703f702d141fee3e020921071681fec3bc9074b8ea08370402120ec106208073405a20675041086d84016606d90d3a8239c0e721fd08403c0a3c15010aab8f4080c4c01ed04cf8e9080e8419020da102d08133a0ec70bc10ea08116410b21e050dda80d34155a1db506da86ce40ec5062781538189c0f42002703354189e054e07a10f308189c3b610aa384388766208270a770ef880e620c0f0ce100cf4076e17820c1107c083b040f0202d10dc08076a06f705c101bd41f3e10e20f9883e9c206c10e21df107cc87664073207d30670813840a8607cf030341f4e0fa6009e8505c282c0a85038f8434805dc055a1cad048c810643d320e99006c877c40bd20ce1013fc138401c206eb8320827041cc2076907b0832440cc20ec10e00872440f020dc1060880d8405221a6103758208413120241015f8160a156f1de10269813a2009f0bc104e082e241db2004e80bbc0fcc02ee1f5881f7c75040726051301688186436120ec10e4880fba02ef1df100bb40fce13820d4101f9832b40f821bc1072c8016411b21df1060a8026419c20081044082adc1d820dc1010540fce07e6065901d980a7e19c21bd082e7c01c40b9d0adb869a86d5207e709c106a080fcc053200950ff283f943f3204d90ef883264093200e10061c2f0414fe00c303008104403d2092505f482b6c0fc900c38e8481ba435b200c3014f80c92099f0e810f4087b440f2203cb8f8080f4c0d0101af8f8081a043da20e2d0256806bc051e1c51009881bc407960d008147c7484051e002081e5c380407960c810d6880d043ac20001003086fe418920be106d0822b207970e0103948712407960be1005686fe41b421df50000406be00820e45064083684389200ad00d7427ee13f604ce81f9c2f043a821df101f98316408b2085907ac8135c19c2027e81f9c2f0413820a8f050c803a41a7200190ff480fcc041e01c1076081da419c2) (ReplayFast.packedGroup 6 0xdb10618813b4180205c107c08083c12821f81026f8230c06b21f89040b4113e13820d4102bf81adc01c6035301c080b3c37b20c390227827ec107e0f39032783ea437220dc100848080437020d51008083b0418821c0103c0836c4186204ed0600817041f02020f04a087e0409be0cd9046141f8e01b202e782bf8038c070202cf0fec4210e3a820d410421831d41ba205d1006c813a40d3202e701a94210e108607e3052786d040046024101adc220406c20ec10e008304416c204d28527c2d6417a20a4f051c41f8e0fc60bd102bf8038c06a603810167807fc147107e385ac807fc0b510843843480d4c3d72084305ec4286e0c1600d9046c8286c0b5208db05ec407de02b601f6850dc2b8c14360bd9070086da413a602cf0329803dc0e4e038105ac86e843cd21bf10650827ec18d20001012981d6214370d4107008193c04021c0102e08286c16b2002304b281c9c17b200c3007b86d0436b21ba10dc8800041aa207e2850dc072c17b10a93809881bc41526000083afc7c040d020041068080ac405421ed102b0824043d5a075e81b1c042c045f1ed1001987ae20cbf0f0101c08199c028e0261032f420fe11020361017bc3b0438020dc1060882d840947064f0269428ce10c208cd0f688066c14660d1084bdc19040b120b4504bd40d4e17a209b7006380d4a12f7096b04bd4123e1a820e010fc4800a41ce2075900008123c0945097b84bd8031c0b52066b04e982f6212f7035304db87ae40f2a001f01c080b3c17b1035382d4815fc01c6038101678776210cf02c9026c82f440846086680a7c2cc43b71095784ab823b210cf00c702bf8038c070202cf0e1c409ee13820d4107a88052404f60ef5004a87f941fca1f1504ca8196401ea1f990eba872640dea02c9047a86bd41a2a0835009381d2435e20b4901ea80d241f4a0867013b8053c11be1db9078a80d4c07021e690df88328412f60599067080bdc041e083f040a808bc0f9e049884bdc25ec003d03538e1c8119e36d202ce80a7c19040b120b4502cc876e41e2a014f04bdc03b43eda010b0e1c4053e029e001e813bc190410e2027702c48166210cf1cd500708166410e21db90e1c8210e36d2098f808580b3c3da2098e8093c049c141a08430e6a83d2410ce00e103578166210cf087102cc8082c1eda076d06e0804241d820c410ef880c940fca0c99024c86b6436da09248421c210c10ce087102cc4219e3be20c99024c8338409c20bc1073081da4016a0ec106208370417d20751049282db4082204a70d6c4210e0c820f4902c4816640d5e066b07808053e07021c390db48053a024f01d307a48087c04ee012702118210c0b32066b024083b441e021c79064087f0407020da105a081e8416e2008907c28260418f20ce104338205412f604990092876e210cf068103e98219c3d42024504898051a10cf1db90340878c41c620d010433807c40762002907e88152c11050843867080bdc041e083f040a808bc0932084301c08260403020d81048981aca10871e690df8832843b7207cf8490800a4070606710288831a40989022f8270839840ed20c910760872441b820291011782742024f04230093420fe17820491004b80a44392206190648820fa03971b6904e98194a05ef0bc100e0830041d821c01016881da40402083f8447820fc0c0102778438877c404ee05988093c049c0b3202f70ef8809da05ef1db9017b83e94387200c38db481584155502f7846f870e41e2a1b69026782aac0d3e00f70d4081e4437420107064c80bdc070e00c3024c409de093200c3064c4087e39aa00e102cc83714024f08710357c236c387108b783408160413021e61045b8340405620c05035786e9204f7064104e08350404f60a8783e086f041cb2005901b6875b406220a8700938150c1b820ec10440833840101012783208049c3f2a0327044080d841d821c0106e08135416c20f61067080adc107e021f05e042b8e110203610760870041b820ae28093c2f0419c20081044080d841d821c0106e082d841ec201268543c1904150e08550fca833840102088101b083b043802027705b083d84111d0a8781938220406c20ec10e008370416c20f6102a18190419c21dd105438083404ee06e9060a42a1e111e01de80afc190402be01df0106809da02bf064105c48057c150d027b87a88167c04ff03d10f728145403a6027e8027c27040db204210fc08013c04f60c108007c2514001d027f8320809fc3f2a0ce100e541eae06820ea1064081a840f420aa1021f87a8205370aaf014d429ee354205a106408368406821db10401c278c3d41077387a88104e3b8a00648279c186439220291043b410fe0d020d6d02b6834020947078904a0416ee0d020f0102dd80e041de203d682cfc20d40b3e09650db480ecc0fb70fd90fec819040fb60311025141f6e0c82096d0fca8072e0f8601cb03ed4167e0b3e0b8d03ec81184385a0fd901c2820b4354a0c4d0fec808b4087e00938ee286ae2087f06410188810fc3bc20093051c410fe087e1cd50279819ac10e205b70209413ce0c821dd902c4813ca087f064107a4800dc3bb20589021f400de0d02087104a381e6c06ee0037034580e0415f20f0103b9410fe3bb200e102794104e14ee0c3882cfc7c040d02064102cf8283412da1f95040d8104c009a1f8d03ba86dd416ea0f8d00b681e34371a043e84b7c2484094207c90de4832043f8202310044825bc0fa21ea10038811da12df0e010144838c412dd043f8320838040b121e75036a83d2410e202b505a081c0415e20c8101c081a843a620341007d873c40a961ba1021f8204a08270413057a879b4355a0e6d07648200c39aa0f49053d81204190207a10153877840f561a6c853dc19040cd6058903364200e1e9208030153876c41b4205a1074081dc419c207c3053d4200e3bc21a6d0049c024c0f570ce103e181eaa0827064104908380408261ec5076282d3414da034d01608200c1e920b4502c4805340d8a0e5504388007c070202fb04a6833840f86)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba8087c2f040e82010f006041b9e17821b6104108287c1fc21c0107b081b9a143f0bc103a08287c01810a3f8fa88220411a20e4084f5c27ac16d20a3e82cdc1f1c0b35030f847d83882121f0dc10dc083b040f020769044083e04121d0463823180cda0f8f0dc1010086e040f460ec10e0081e04110207c68511c288c048106c38e50832840d8502ab84e087e0405561f6901874068e138203ed0f9a8068c048101478f308060401f61a8103408199e1c02066700a387e840cad08cb81c0832841c4206710294805c408ed010f8ef68043a02271cb1058887a8402261d3083a5c750414020ded003d4077e178209c100ef8076c0c021c010271837040212035503a5817b405b205c1076083104392208cb0d84807343fea02d10192819d4121a1b6103a78383414a20ecd05688035405a5033385fa821420507052900b880a0a0ec71f0103208248413da027b0433807b438520c2900c2810a4076a01990f768726400f21cc50f9482f440ec60a0d0055c02ac0b121da88055c190410d202ed05a2811e40f5a00ab03b780b6c36920b490199807ba05b7042b039380ddc074e079a83b1c1904062207630ed480bb405b6042b042f81c9c07020f4506508141c166204788283c0ddc0f3606d303a280e9c08f1054f80388153a05b71b4905a480f543bc20349043c80b6c0509011b804f808440b8203f707608700405a209f9010083254023502db85e081904138202db004280b9415be047901998141c1d820eed0168836c40d461b61021081b64001e06ec8283c2f0413820dc10d7681b2c0a0e03f9038a8310438021ff9009a81a8c36c20421036c81804001f000f0fc04141e1c0a1a8905808141c0b8d0adf8608800341f020ec10e4881e0405a209f90eaa86e0402361b60816dc1eb4014604790199c2ac406650abf84408110406c20ec10620870041b821aed060880fe416c204d3008dc2f040c820479036580ccc156201ef004280b940d460e0502108046a03df01ef03d640cce3602033307d841d8e10d20ad3057181d8c36920b4901ea8778406920879014281904157e1cd50327875641f520dc1010086e041d821c0103c0836c418620c0102e083e04041e04df0704810c410a202e5005181eb2157f0abf00ed8138c041e08cb0d6241d8e0ec607238ee2811e20ec7076301c281c8c36820241040f8066c358a085b01428085c157e0a96810bc193c3ab20fa906e08042404021b810760831043802078106d8830c415720c01056a817041f02020f010b41c8e0e460878810bc75040c821b4100ff86e44103e019b07408216c0ee20285026f835440e720431010b80b6a0ec71cd503b142afe17820755055f82b7a0ec7038504ad80b3c07020a8907e4804cc10f2029b04fd86a2410521ac50f2a811e40f5a00290f5880a243f910133823c872c4026603e680cbc065c1d0108678ea08219c0a8209c9002c87e641eb20bd103b183e6405da092283b1c19040b120641018881d8a10cf1f0103208248410ce097b0e3080f2418c21dc90f6486b24199204c9046480324081e0df1011187d240b120641018882b4c0ff603c70e6a8286c07020fc90df881e14194201b30225c771434a901b38d2a838040fc2046100918256c03360889032f817c413f60a71008b872c403660bad0304801c412c2044b000080d0405521df50750832043f820da1035081e841bea0645055080d3c0bfd044b8112839c411420f09022587f240fa20e0905d087fc4102a1a8104108748405a20c810760815cc081201aa80d9c1a0415da1e5500d98320400820d01015880a840296008502bb82b2a036704850e248748403661a81031d81c5c01cd065f8340838040eee0029075a811a411420d010378805bc0dc61ea50d7c41fee3bc20349053882584143603810f788344439aa029b044487424152d0a1b81678118204470681017683444078e00f10ea487bc43ee203d501a4832043f82038106d0801040682054902c08060401f60f710d4082c041702022284bdc25ec141a03d5030b82f44143607fb021980bb413a61dd883fdc217c07020f010f788038c14ae1dd88071c7c0415560a33007b4286e0c820311050d8217c07020f010f78872843b8a0a17027f8240c1872031b021c4286e086605b704e9830e43b8a031b04dc425ee0c82097b01888286c39aa0843006c8236401c60b590ef081fec15a605a90335814cc0cbd07fb85ec8380436d209d30167819ac070205a900d481e141942028f00cd8045c0512075f06408748415021a810dd0804e40ff605f7055d829fc15260758855dc2f043e0209c1007f87e0406b20817007387b4412020be5055d818020bef0e3902fb8182436b20ed902bb8083c136f0a830465403fe182206c10760870041d2202d10600829aa01c700e305ec86da413a602cf033580e040b52029b0da08293c36b2034902b080a3c01fe060903ca87954027100e3804f808440b820ec10e0080b44040202e783608134a10870bd100634286e0c820a1b0d208050410aa098904218036417a202e68421c3504108609410108839440b82018907608310438021c91074880b44157202010360873b401c60ad3001982f440c1609b70295400ce16b20bd90ef08072a01c700e30569816a40a5f1eb905ec86da4059e08db01c082d240a5e00328071c2f0417a2060b02bf8038c136e034901c0830b40b02098100c083604059e00fb0d40814ec1e72060102d181a8c132604d282d1c2f0419da068d02488168a108708d905e8815fc01c603810167808e214370d41050d82d243bc20349042183b5411b20327057180d4a1087084304b281f8c089e0b5902bf8038c070202cf051c4081e0c820dc1010086e04040e0ec10e0081e043e0a067906d8817041f0205568227c6d04089e1b5905ec80b3c07020a4f01b1816a2149f064106a0820fc37220d5100808293c07ee004f04a0820840c4202d105b083b04380201c1030d80b64041e026f04284293e13820d41032783ea43ab20dc100848080437020ec10620870040f02) (ReplayFast.packedGroup 6 0xf10194813fc00221cb902c683194094101cf85a083dc403170c8106d081f243ee2082a8553c7c04154e09010f688062c16020b4107b8832041b4207c90fb88073a154f1f01034083b8403f20aa680c5c1a043da203e100c541fae0dc20c8106a441e2e17821d4102978116410b21e0502a0801643f321db506da86ce41a3a0f5907a4833840f1604d703f583714138207e70fc08202c11b60fd883f3c0d6412ee07e7040b8204c1106089683c5c1e2c0c820d4107a8807cc1f3207eb041b81b6c14f2024104408110406c20cd107608310438021c91028e8304404220b61030e81344104e006b0db0812c43c3a025f033b41fae1b8a07ea80f9c1fc40f3201f300ad8169c06f200c307ec407ce08b606db01ac81fbc03e5078b848e81e2c1f320f49049341e2e09660e9103c587f82124f083706a081fac0f8606db053c82094048201790440811041d820c4101388047404220e250035878741ea21c2105128249c082a1bf4836dc27041a821f8103a5830440d821b610760870043fea09f90440817041c82006b061282fd41aa206db0528414be3a820d4102c7814bc18ea0dd10f4c83a6406720e1d006c876641e92073b010f827b4029e0ec106e08304406961c91030c82adc11b61fd881a5c19041ea2061d026880d2a029f064107a88053a043f064107a88150c0a6a0dc107608053e143a0c3101a5414be0a5e04d902cc83d24029e054306e083b041102021f010d8131a029f014f013981aba0a5f09c106a0814bc144607c1069880db43ada032703a5822040882036107608310438020dc103188150c1e9205168493c29e4124e092a8511c3d2419c208d783e38150c014607b3029b8235c133201cb0eec4235e1b8a09c104a38236c37b20a39046b8390404820a23020483b04116e02d101c086d843cd21bf1065082c64147e078907008110c18d2085301298000211af08d7038d812dc357107b384e08350403ee015b030781eca058f0399020a82e620acf056704e04028e06b6021a8297c16a41e920dc50297417ae0d020981010e83ed43cc21c1d00c0830740bd60d00800dc3c04115207010d80822ec003604e70640809e4083a1aa102fc8252437490a4f85ec808be059e010b01c0808ba0b1f09db02c78038411b200d907a4800cc03fe09650da082f64059e038100d18158c07aa0349052786d620ac70e0103938133c01ee03b78d4086e84076d058f87a48163c05be00d882c7c163c12ca056306708236201c704f701a48038a0ac70ce102b142aae3e0207cf075a8207412021ed1055586d24169200a303494158e0ac6035905ec80b3c07021eb90ee280e0c034709d7009c4158e0ac6074b0410800cc009e01a282b1c27040ac61b61058c800cc107e02c682b1c2d8438020361001980b1c020201a385ec86d64069200c282c7c163c11b2067f00d18158c055e015b0dac80c7c05a20b610760870041822021101b08029c0065031f85e0827041c021b61041080c7c0d2a0b19038287ae40c020e41023581e540842068d044080d840c120b59076087004356a1cb100e087f8404ae1ea10107806d40f421e610d4483204070205cf0eb4835a406820ca10000831a404a6003a8157c190413820d4103a587e0410420c11036083b0438020c310440830041c8202410107800cc055e025101994068e17821d4104e0834d40346058301208122c0f460881022080d84107e01f707608310438020b590dac8007409aa1c7106088074404221e510ff082d84356a1b610410825fc3fe208f70f5c811ac14a207950e5882e540c1201b503d58205402260029024781d6408a21fed043f4160e1582003282c7c1a2413820d4101a181f041a62036d0eb680c9c0e960881022080d841d820c410e00818c40a2f015f027b824e40396023880afc057c1fda03490061808e2068709670db082084138205ab02b180d0c0a2e1f810608832941d820c4106ea81da43daa058f02c1805e20b1f0bc10e52828920b070bc10f1c86d0436a9051785e082704163200d504988145c02c5034385e082704048207a70440820fc1d8204d5060886d543f021e39006a805e20b570bc104e0879e43ed2011503d181e9c02f21ca503004159e1b8207a302b383b043cf2030a83a5c270405a20b6107608700418220361019387e0213b70937026c409ce098e0349010d83e9406c21c0105b0809ca01c7015f07f6413ee3b8a03b8848bc3d2417a20916809fc1824027e04fa848bc162c14861dd9048b80f5410be0381078087bc4394200e3027f8240c13b5091784f781adc070202cf04ed41e0e0c9e0de5050fc6d8411ee082084fbc1e6404aa1b988255c12ac0f8e01fb04fb41a8e178209c10fc083b640d460ced0daa423de178208f704e0412ce096606408423c211c143e1b608231c3d240ec505d785948175a141f0b69050741ebe0f5e04ab0231827de178209c1006081fb437da09f7008783b041102024103c1829e435821f8103c08245c3d82074a8087c2f041b8201c103a541ebe1782064100a082624013e07af010886b041d820781030887b04018207ed0df681d2e0e96060080e1c6a64038506c7832087e54131206c7032082624013e021102e083b0438020201030881da4021d01c385e082704038605ab01a18043c0ed200b507b0819840f4e0ec10620870040f0204d506088794406c21a6107208160c1a6a0b19070c8734436a9058384e08160c0b1d010f8ee88043c1cc106c785e087504067200d903638069c111e0ec106e081b9c0c060b610d30870040f020fe1033081d043bda1dd084e3c271c0471088f86a28184405a2076903a08223c17d901a780d38180c1b820ec1016881da436c20e61076c80aaa0c070bc103738180416c21a610e0081e041fc2066103014037e1b8202010dc0815bc1d821c0103c0822040b820f81006f401be0d02048102ed801bc11570c810d70822aa0137009b029a8161c066e019f033f8281c135e009e83a7c19041e0a1cd906844195e15621e3107d84107e1962041e805dc17043802)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfa8255c37b4095506d785e081b5c1381039786a081da4072e0f6080e1c18840385051783f78145a0d9f1b99034483e640d5e07b8828bc145c07020981079481e9403020d81025481b3c16e21cf1064081a8409020af1049586da411c20bd883ebc238401b1092b81d98044c147e0533049581f5c08c508df83e38150a0faf1b6904458090a0d9f06cf03eb828fe36d20b8c8367c13bc37a107d78485814cc0fae01138db4820b20faf08e10320827041a82031103eb8044c05320095064c8118c0d12059903678228400521db88367c1a040c820e0103678000438ca0d210f52869c402e20669078a804c4168a0d01051f8237c36f20be101f080d24144609470db2819ac004e0e48851fc7354128e01eb0da4876e412be0a3e8367c2484018a067105e281b3c02f61db88089c24ac08c61b690089428fe024a02ca8077c388401de06ce8089c1f1c0f8605430089800a4357101138490819c411420bc5036780d64195202430d5c8380402f60125000087a9402e20113051f805cc013e00a3051c405ce04220e5102e083b0418821c01016887b540d821b6104108136c02e61b54851fc1904168a01448121c77640d12043880bdc1bc41c62017a8089c7784022506cf849081f84094206cf02784145e1e0207010f3486fc4194201d3028b806e40ce2002901214244e11c204d88121c23843d71051781d98145c39aa053304958090c1226054300708259c0f8e1d99035787ee212cf1f01034081dd416021e74828bc7c040d020641028b81dd436ea037502ce826743aea092d03e9879d40b120fcd00cfc1a24046e019e828bc145c12cd08b780ce822da12cf1b690416822dc1072064102318259c0b121dd884b3c259c129604d884b3c2f043e0209c10d5c80e0c0f9e081d01ac824041e721fd902b38180412ce1b610410878e417b20a3f006f83b6401ad0a3f84e0828fc1d821ff504fc837540ed21f510440805cc0af606c100068035438021c910528817043aaa009f03658390412a608d0851fc30440f86017284b3c0b441d820211004f8259a116f09c10656823641b32046303448305212571b69041c4145e0cd61b01009286da435710a2381a482d920d5f012503e74267e133e08d88139c049407021e690df8832840f9d02ff834080d041d420c81035087484154202fe802fc247400bd05a787a48162a04670ed905c4808ca0cef0641016882d841d821c01028e80b640ced067b8320837040cf60108802dc1f2439420329064080e040d421aa104c0874a406d50a9f841a816dc0865090382db81acc086603810f788728409fe0902848bc245c08c5011f8335800da02e70bc104e0878e4022a0179006a87e02119708cb052d412ce146204b28167c2f043a820a0105f687a741d3a04b2852dc296c059d05e38e9682da435490a0f8f808248438c203c90f9882b2408c20a0f06f84070e37ca0c508487c1a040d3a1a9d06804026e0c82009b04878070a0e6f0f51068a8008c1539025f84e083504053a1c208389c214c03d607130239413be11c203b28121c090c138204ef06a04237e13820d410f8a83c5411be0fa481f5c03bc07d504c787c2807c20de706f30d8041ebe11c20df082cdc166c0f5d005f83e38017c0f5d03b3872c819640765004385e082704143200e9020c87274036e00188567c6da4070900df806f82b3a0d67098100c0836040d6508178490838041dea05c504e283274093a1ef505568227405ea009d0f8e83c740e3a1b1d058e8205c0a5a004303f083d24005e0a9b81c086eb419420a9a8021c19040e921af101ea8778406920bcd01e682384008601c502c48338414750acf82a181eca102f0681040b80714159e04c7007887bc41902038106a4801040b020181012f81cdc1a021af102f14097e3e02068107788097c1dc20173057086bc439020a80812fc0dbc15c21e810ef081b82098f068107a48131c1de2025f008f86d2407aa1de1054f8320416e2077e854fc112408e21d31054f80c72023f1f01001780e041e02011f04804097e3e0201a5012f8016c005e03810780806a40b4d005b81ea81dfa098f0681019f8278435c21a8100c080e8407020da10650816841d0203d5045040cfe3e02068106808010403c20981064087f040702041d0d5087ce43a4206d1078086a041502089700d2839941dc20173068882b840692033e844bc7c043e1209010fbc8225a159f0681032082b3c0e921af10da480f543bc2034902c48131c00b601b9041b82dc41c520ca104bc832043f82038106d0801043a3a054905228160403021f71068086a04150200110140804c415c201f3019fc23341291005b834081dfc16e20ca1064080e0400821d3100c0834040fa21a8100988773400b60dcc8263c1a041de204c70fb88368412f2077e8263c7c04098e01a502d881dfc16e20ca1064080e041a92033e8263c1dfc04bf1f0105b8838a419420c810fe080e0409021e09048a8060404be09008493c01ac35010acf87a482b3a0e6f06810078875243de20c810fe080e0400820a4502c0806041a020e810f4080f2c05021ed105d886cc2023f05b10f4086a8419021ad10e16821843a221d61008f4169e3e02090102d383a043d021e1503c881cda0b4f1aa102d0832041b421e0901d08097e35020a81043087a141a22006b8d9a807c2104f1f01074087a0407961e150640834443a420a530f4241b6e0d021aa10ea88168419021fc106d080104148a03a1068086a041502013100f9420de037209cc80f9c7c04034a0455044bc34443a220bb08015c6a843a42002a803fc7c04034a00f9003f4205e1b8a0f4900214175e0d02048107808320407021aa104c083a040bae1e808405c1a0416820701064080e040b020e810f40805cc13c2036e8021c1dbc0efd06bb83408188c0da605a106808368435c206ba8513c120401a60a2683b7c1a0419421cf103b780e040d42018105788010a061f04810e948218c190206a105b880ca409fe030f003242a9e154e1b0083f3c248409021d290431832040d42) (ReplayFast.packedGroup 6 0x29052382852154f0f510553423de1ea208f70553c2a9c06b9086f84378019211ef0f51047b8231c153a083f01e18193c02120201062087004368204ed02e086e4400ca064106a0838041ea2022b024387e2400520e71050a800040f1201c304a04121e1a820e0107a8822840ce204ff0f5486f243aba1fc106d08192401120c79024383f441e1201710f508000406920225017782b92090f1f0103e887f243bf207b081e1c3d4400ca03c301158121c00520671027f87aa437921d5d0fe0836840c920089063c83f440c75022b834086d243c62022b0407418ee0fa21fc9040e81ec207871f010340838041ea203c3054e818ec0a5201710000811dc042a0e310338813fc3d521bc90eae87f041b4206490044838540c2a0c6902738285400ee090103d887b4416220a370570401de366a081d02624139e04aa09fa831dc3d44114200290243c285413f60255010a4062e16e2018b04bc423de1ea2009f0108817041d821c010168808040d8204a3032782a7410421b610032823dc07861ae48493c36740aba09ef01c082604087d0a038340835743e110a4782038085214870f4905218296c0aba0a46830fc272c0c3e0f4905018157414850a038501827bc07020a5a830fc1a041c02095d072e8197434ba066d021a83d241b8a07e704f78073c07021b0102c0839a403020a810d408187c124e1f7106d0825e40ce21c5500f84187e09fe1ea903e486f2419021fc100788159416e21e650f808187c090e063b02738240400d60ee1003b4121e38aa0684830fc049403e109cb83408380410d209cb04ae80a3402ba1e5d072e8197434ba0f49041a8187c090e04ff03e486f2419021fc1007887ce43a4206d1004483e1415021a8104a187a3403e2002903e882074112d04878493803c43de21f71064080e041b421e0900c0825e43502094303388121c03e109278f80820ac00221cb903e486f243a220c810fe0824043a420f8504934187e124204810768874a419021fc10350803c43a420f85019486a0409fe061f000881634094202b900f84121e00521e8c84e5c3d24106a0a43834083804148608b105408748403020c8101c0812040f921ef1041542b0e12420e0107a883d340e9a0a5d0da680974169a1c5d00fa80d3418ba02c10fa686bd408ba1d4d06a68153410ba01d3041a8165e0c820597036282b0c13960f490f2681624090e020f00e0830041d821c01072a80b44040206c103278128c10420e4d0ff88778439621f2103908161419021fc100f0800aa090f059b024383c040702002f017d87784129a0e4d012a8101c107e02f705698209a090f1f0102438253405f6038100d483e743de21e690df8831a413e60b49036d80cfc120102f7861880bdc05b106db8340874443da20d61006d8712406420861064087f040db6004100108040c15c1033f8d9a80cfc3a420021064087f0400821be1015f804c400ba0bf0815fc1a04057e0d01051587e74049d033f854086a0410c20131019f81ddc1ca909f38f8081a04099e0a810d4082184026209f28243c0954080e0ad3015982b8c104e002f01c0806a41f3a1ef102434209e1a8203490ef086a341c9a09fb032783ea43ab20dc100848080436820ec106208700437220db10484817041aa204df04a081d3e03b21f9103a74121e3e020681032083504099e03bf054086a0410c20487048082f94104e1aa10640801040e4203cb0680838241f421ea1037c879141c9a08510da0827ec0c421b910327875641b820201000583b0438021b0906a2815140b82026304a04166e1bda059a84f9c3404090e00410480832043542082684e5c06e43c9a0f490f808190408be05890360870041802020f02038253405f60381078087bc400221cb90e888272a080f0255028542b0e141a03d5026687934158601b90f80800bc099e0381054083c041f3a1ef104308121c397209010d9a8253404aa045f036081bce0e1e050a8561c7c040d02002f026780e0415021a810780806a41f3a1ef104308121c120208270d508320400820d0100988253404aa0ac28243c1b6c3da2080e82cbc21a43e0209ed07a4837140b2e048703fb86d24169203490ef086a341c9a06f30203806e41c4200110e5c827cc127e09010f0a839943602070101c08160403020a5305704101e3e021d410340819041a820407051386a643f2a020d03b082d141caa014d000f80e0413020e6900c080bec139e0a810d4082d041b520dd90024807c436820c810fe08382435c201830e98873941f8201550f688233412020a4906888004417ca0bd501ce82c443f12079d0045809241d821a8902a28220402a21b9105008354403aa1ec1062081e0409da1ac101234289e3e020a27004f86e74042203f7076083bb41caa084f05a0836a40e020c810fe080e043a3a1e0905228060405f60a810d408218403e201f300c18240402aa0be501b982e240dd9084f8f8086c041602084f055880c04145609010fe082e7400fd06f38340803c43de21f71064080e041b421e0900c080bec1ee206f30d404289e3e020681051382d041b520701064087f0407021d310e8e87824148a0181017d82a04350201f104308012436820e090d708060c03e601550466824041a220be501ce82f540bae1f890588839520baf008b076080b440bae07ba8045c2f040c8209c106e080704182201d103008022c171203090175804040f1e1f8082ebc27041a820eed0168822040dda1b9105c4804041aa20005036c87e04194a06c10620870043d1204ed0e3a81704064609410ece83142144f1f010d8082c04144e0d1107328240403620d610e248320408921d1d03534289e3e021d110480807e41dc202bf051582a043f8208cd0ea882b820fef048103fb86c0416020a270d788175a02f71b3106ce8213214471d2103f5c320409020432818bc0c5c07aa1de10d8087de4364a1a810e9081fac057d0317818b81a040336080f046682a043a420c81002083404364a079b02d6828d40e890a63841a8298a12570e0100c083604076e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60b032083d6411b205890239873540c9e02010dc0870040f0205c107c08027c08be078a8239c11cc0dba009f0231808440b820ec10e0087ae405a2020103608134c143e0795001982f641196028f01c38068a08e704730393803dc0f15047385ec811cc08be04ef060881b041d821c01074883004051e02ff04ebc275c02710473823180a3c034602ff023987ae4070f06810490800a4070607cf065483ad41a02016f014480e1c0d2509af82038117a140f1ca10355c32840d8606ab042b419fe3a821add033f81d0401820a0704d78027c0b0e045f060881b041d821c0106a283a44180202cf003d8063405c5058785e0875040b0e0567042380b443ff2061907608310439220add0148812ca0b1f058f02314275e13ae0a668141c248405060e008061c182c37a20f59046c8030c0a66014700c780e0403720f010335801ba0187064102d48162401861cd500658360407020f0105ec86da4051e02ff009c81d6413ae051f02314032e01960bd8807bc7284194204ee8065c380408ce1b6904e98140c07020ca102778118c0ace00cb05ac80a3c03360117014481d7c19021d21054086a0437420139000081bc413ad04ef80dc8117c08e604ef03ac82abc075e1b09009c4018e0ace00628061c2f64006604670db48133c0d3e00c3007b80e0435021b59065080e8c03720a3a8277c72841942047300d1408de0c821f95011b422de02920ce1045b813bc07561b99046f83e640d12026a846fc23840c8e018f028b81e62075703ab04708237a00df0147003781c9c0ede079b01bb80e040ce20e21040581aec0da61ca10125805bc0bd608fb02f9816fa075703ab05378145c0b6e018f0335806e40e250a6f84708118c14de044280c7c051c031e003681d5c0eac04d505638db48232a0757050f04708145c0b6e014701c0879a437e20ca106348094c07560563012140eae0c8203ab0344816240ace04390217814e4019700cb010780b9c06b503ab81d5826643bb2042f870080a3c05fe019b008b8000405121ba1021781d7a0757064100118776407561f95017340eae0c820e01005180a3c168a02ff035c86d140002002901d54143e0a1e02c6845bc3964116e08e102318267c0a2e05b7008f4004e013e0211076080b440ed205ab8410816ac36c10a73853982aba02e707f1028b830e205cf009f0108817041d821c01016880b9a0b5705ab00b9422de11c208b68135c238408c5038b8156806643d92060b006c827a419c2038b0344822bc082a1d9902a7816dc0fae011e81c5c1f5c08c5054f828b817a20d570921023983394068204a10640822443a420e35074286a020f17078b0231420ee0c3e07d88345c2f0405ba03e30fac40e7e073e068a81d3c6b14074e085f056780ddc0da6068103cd80eec1075085f85e88217c0d56079b01bb80e04024a1b25036983d140a9e074481d3c20a40c8e1f2905e8810ac10be072703b781e6c06ee0381036983d141152074501d3809e4180a038a82f5c17ac07020f01038081f14370a0ca1058086c0404d60713028b806e4006d026b813580a240026084b055880c04008201e10443832043f820e710263821aa00270013048f8182400350013834083804056201f90d708221c10d60c81039080d04002600010f5280faa04d71f010135803cc180a02b100fc829ec117e09008079c1a041c020d01048f8010415420c81035081e841d421ea101308000407d61c6500794088e1be2040f01114191e11c2041503b14236e024a077682d7c1e2c0ec503e385e0827041ea21cdd018c8746413ca0d19066e8146409ba08dd00e4803741dca01e5062e80054113a1f5d07ae83d2411c201d3041a8253c07c60b4902d78046410e21bb9001c86da413a6066b04c7416be0c82058902d740f8e13da0ce101f180e4c05a21ff9030c869841d820c410e4881e0403820e2501488198411b600e101078191c0ad60ff101c7415ae028e03810f3486fc40ad61dd107308124417aa0a25040a80fbc18d21e1903bb86ee20ad706890e9c40f8e0c820589046dc046410e200390537c6da414de08da8357c79a437e20ca10357421be106a04628165c27b40b3d010f856186a921007075d073683b24105a0b6901f88187a06f70d4106e0808041d821c01044080dea121f09810f3083604121e08028259c0b3c0e72018d02598043a08270f5104f6809ec1fe20413032083d440596086f04f180f8c36ba0aa681f1c0f8c0ad5086f81a0836041d420c8101c081a8416820f010550821ba0ad7056b0340819041ea2058905a280d7400ca1ae503358007c128e021501c08105413020a150680878c41025056b832083d440b120b45010a80d7400ca1ae5020a828541107002900928220a07c7064107a886bc43692058905a280d7400ca1ae501f18204e1242002900928220c0cd61b01038982d0410260ca902b54220e1242048107688220c19021fc10d3482d0416e20089007780ad402d2054a8165c33840595055b83208350410a2062104a0835443722055b004740b2e1ea202cb01ae81a240429006380658083c06b7064106a080d6c05ee0e4101208018c158200bb003382fd40e96025a805dc3504128200bb034140b2e36ba02cb03f38278c1b02018f042941f9e0fce07c702a18249a11171aa100298222a124f0f51005182a74124e00648165c3d4407c703e3050a421be0c820f510553819ac10dd09278014804943962092703358251c059608a7025b4249e1da208830fe08022403ad07e787a880d2401be0ae48415c3d443e4a064104158278c0fce092702ae80c4411ed0927832080c44124e018a83f3c19041ea20a0d03f3827bc039e038104c0821bc154f058901ae421be3e02068107a88243c3602086f0580420ae06820d81064080e0401e20f010e50820aa11ef064107a8823dc141a0b4502c481f9c13de1ae501ae8073c0702098104e7423de0ee6018b87a881f9c13de01cf01c080cc40b0209810f3080f9416ba0d8100c5823dc0372045f033881b0438020c0105538083c00ca) (ReplayFast.packedGroup 6 0x8210235808cc002705370009408ce1782023304e041d9e178209c103b3820d40a8606ef0db08208409a6046b00a3808cc0a6d0767841a81d9c028e0b490ef08248c12d60a4e8491c7c0412421c6101e48332404461f488527c293c0d860923052587762149f0b5902d48134c39aa0a4e8567c7c0412420f5100f6870a4185201850214830f4087a0e6d0526820f4007a1fdd003c8731414d20569056783fc40e4603f1016587ca20e4708e101f887ca2159f0acf0391416ae0a8605aa8391c1c8c1e920a5b03a48004e106a0146852dc190414b61f2904708004c0b121da9021a80eec08c6065701c081acc105204150d624195e15120fc9032b4004e106a001301a487784050a087906708008c0406054301cd4296e070a0a5b01c083d140e020a8907e483e743de20ca1041a8004c36920b4904ad8735401560547032380bb43b52028f0109806e408be0671023c800a4105204070d624084e0f7603f7017b820fc05a21ff9004f86d041d820c410dc880344182206310080835440ab6004f01098186a0c8f034901424256e0a8e1b4101a480a140156095b0ed48191c11420e2104b487e24037207ad055f8021415be011b04e086e4408f20101001487e04105206d90592800140a4a029701684256e08f21fc90014820a408aa1cb900dc8256c08c500ab8055819020c8f06470008872e4062e04548323c1e743f92047881b3c0d9c01f5088b8457816dc0d66066b01c082b840e02088a83e9c7c040d0207750dba81f4c3ce9099784898145c08c6049904cb81fc40b31099786e28265a0a9f054f0323827a211f70f9906e28145c12ed08ef828b8110a02e7009300b9427fe0b121add04ff4021e010e01468317c18bc090106c38e6a80c3e3e02068107a880c3c08da086d003683f7419ba07dd0dee82f7407ba0f49036182da4045906c3836180bb4075906c38320835041c0206c300dc813fc0f921ca1064080e0435421d2105b883604106a02a101a486a0415021de107d6801241bba03f7014780bdc0f76083f004f80b443ff20ec10620830441b12063102ad87c140ca2094101128290418a200010fc4823ba0d870e010fe681b0c11f6095f03e487284190203810d54803c438921d2105b8836040ce200c50000869c438ca02830099805ea12bf095f042b80e0410c5095f84908257c19ca034102508320438ca08910f10803c438921f390e90838d41ac20e8505d88213211f71ddd012a808dc14fe08fa8141c380434e20d210e86423ee0c8208fb061a8083c3d2202d700e080ebc1bba1de107608117c054202d10d5081604143e0c8101c087eb40f9203410141423ee0a16045f04fd86b541bba08350ef080a8435420581064080e04068208fa8361c1b0c0702058104318777404aa0237041a80a843bc20ddd01478139c0a16045e8431c20d41256022c8187c38041ea2030f07a480e343b1a05dd000083604024f03810780810ca061f0681070080c3c024e0869006380a3402ba0e5d021983354106a048107688218c19021fc103d081b440c9200890153877843d1a03a9001481ec4084d028f83208262405ad0127806380bb40cd900c785e8820d4018d094b85b48298a061f0f5102ee80c3a121f090f003240c3e061e0432847dc728411f5030f87a883c0407020d8104f180c3a031f1dc5052a81e0a12670a1f0d72419fe13c609ee8209c3d44082606648487c184c08360f0101fa8231435e203810487427fe13fe0ded033f40a0e14aa06c301418215a13ff0ded04ff426ee1b8a09ba8305c27041a820147014c81654012a1fe507f287c540cb21f990305423ee0d8608fb042b4106e1c020613020d812041e020863064080e041ce20b7106c0824cc0001060b83058136438721b6904898063c1296012684cbc145c1345014785e082704028e071f05e48286401d209dd0e0c8077408321c9d0f6e8072e0c82031104f68182c003208e1041c8190436d209d300c7820640b1200e100e58265c197101cb83208072c051e011700cd83384036e1e450144805e40282075f03b483d8419020ec10e0087484003a1c71016c80d843502004903cf4265e19c21b4104cb4051e39ba091900e48182c0d15071f80e980f9e3e02092101c58085c38c203c90ee481724119200c901f38118c0e3e04610db48051c07021bf103c28328402460889012a817c40cbe1a54838fc7d240e3e0df101768283a0e3f0149038f81eba11b71a55046d817c4082a0888838fc1f8408c2046701c086eb409e107af82308119c07020ca1033886954005205f103238222207cf01b901f38051c07021ef1071a81eba07cf08e102074085e3e0209210061870a418520185021487964076a1eed003c8731414d2056905678004a11d707e1067882dc411d5001380a380e041e020f45045481c0411720a8907e4806a439421b8506508004c10d202170f948238408c606890d624085e02920681032081624042e009f0108817041d821c010168808040d82045f0251821e408f21cb101f383ec435c209e1038f4085e042e006281f3c72c407cd0063803180e1414e604630340811e4358a02550414800a40ce21fc90144878c402de0d0104b9821840f220edd040340b5e0c820b09010787a4405ae045f02714018e00c60a7380dc8117c0ce20c11036083e041d821c0103c083a4418021b810107829ca02670e850f42838d214e704790014820a414e6095b812a86b1200c70063043c80e1412b60132810bc73540c9e0dc10dc0810ac0e4e0ec103c0822041f02045f03e380e14042e081f043c8066c10b607468009c1a043b520013017686c04160206d3042f81d1405b6027902f982784032d00138f948238407760ce1032b8004c39aa0543001180e9c10f10657834081904168a047903d68195c1a0203b1020f4004e0ace001303d980a140146087901c281584137d00c3845b8030c12ca014701c083c040e021e690df8872841942078b035f811cc0b52066b0d8082c040da6039e8239c21a408e506bf835f811cc0925078b830586f4208e7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf10e96800b43e521bd101888026e12d6053302cd41b1e0b3e06410e5e824740766053503638026a0b370ff102cd87a64059600d882cdc074c0b360f59046c86f4408ae08690255820d4151e1df103ac42a3e0c820d2907a481624151d04ab832083fa4027204ab011b8027c017e01fa84ffc19041fd209fe82cdc27b404f5019f8f8081a041ea20cbd025e802341fba09ad0fba86f74067a00f506368067c1fe2059b00a480b2a0b3703f1045e4067e0c82031100cf8259419c208bd02cd823ca033f022d00cf822f41206059b8e6a8190405da03ad02c480a4c061d019f87a4820d4033e03ad06e28166c04f61b690fe686b54082a1ddd0139824aa033f0641007081624033e1fcc848bc00b40b2703f1029f404fe3962013f06d641b0e0d0203f1030f802f414da0c6d048180a4c0d85061f84b38187c0b2d09eb80a487cf4105706c304814255e0c82058905a2811340e62001f0798403ee0c8205890075427be0a7e09030296417ee1ea2085d059e83cf405ae0664830fc0934389a053e84b3c3d440bba073d0d9e8259a06d7058104c080daa12070e0107a880b5c085a0c6d0dc682cf417a20835040b40b5e1ea202d7048187dd406ea0515030f87f62120709c106a083d4411e6029902ca802543fca0fe5032c803d43aea06f5068a820d41e9209bb02cc8240c093205fb064c8118c0372042302bf827bc3972001101c082f54068a0181007d86a041bb2004904ab800c211e70f51047980cf4133a1d15030f808e211e7064107a8823cc381a1f9507ca8027c042205c107608700405a202010360820ac13ea1e6d03ae8259c0bb9082b8415827ac0b260917066e820d4129e0986848bc20d4122e083b03b3826b408b6060a841dc0234107507678f8081a040ece046d0149819fc3d01059387ba81c3409ba059d041a8117c0b261dc5052a837140f061e7482c9c164c0abe04a30327835d436c20821050f81b54046609750e58818fe0c7e0dac84f5c24f407aa09eb03b183dd40e1a059d02c98117c09461de106ba41d8e0ec6091783ee8245a0ec71f0103408117c0ec6046d04368272a0ec7061f03ec825ac0ec6058b035b8169e13ee0f9884f5c337409ba061f001c420ae1ea203d10dee87b940c7a0ee50415423ce11e601d30f8081a0413d6046d043683f740526067f0e9e427ae1ea209eb02d387b940c7a0ee504a14169e3e02068102d381dd436ea0b7507c6813740b3a0e3d05c68177c0e2f1dc5036a4177e1e9205df0f3a810d40b2505df83208162413de067f01c0834f43cc20e6900c083604106a1e8102bf803ec35020fcd049586e84119a012d0439800440bbe02550f50806e407b2071704b780c6a0b4f061f04b3800e4107205a684b3c6ab411ba053d029f4169e1fb205a684f5c3d440e1a083b01e8423ce1ea20749049e86bc407aa08f3004681c3413ea03d104f581f6211e71f01034083d4411e60f75009e83e3409ba059d031e878f41c7a064102c98162413de067f02bf80e0406620e6900c0803ec35021de101a4835d41b5a0b8d07e6824ac0dc201f1009686d0415c20225012a82334002201b904fd80dec0c9d08f387a8823cc12ce0cdd046e83b9413d6003884b3c3d4412ce1bdd04a1c1774105706e504154259e3e02068104b3811b410da0fdd04e5c19fc15c10967829f8245e0c3e08388479c2f043a820f510eca8316408b21bb504d686ab43dca08f3035b827bc0afe0f9903cc80e0401f6091706ec86e640372045f012a8004418220345076080c9406a10593834083d441f1a063d02c98259a0f770f5105e88145205af0bd1043d419fe35420581064080e040682067e829fc25ac005a053f04018187c1899053f829f8200e16d20c4c829fc288c0a7d096b84b58200c16590207841f86e4414820207032780b5c0f75080383208200c0b120bd104e58250c0d850803833680bb41005096b82cb825ac0b4f064102d3821a413be0589041a8163c39aa021300dc8117c1e920c11036083b0438020e91060082f6408ce038106508185c07aa09d68109c084c0e3d07df8dc481f7a0e3f0f49030bc185c0e3d021381a48778436b20b5901478084a0b1f058f00dc8117c1e920c11036083e041d821c0103c083a4418021b81032782f6408ce038106508185c13af06710f5c800a413ad09df83208162413be0835048b8117c1e920a430360870041802020f0481810e4135e0c3884efc7354106a0a6304ef808bc08c509df822f810cc153e09df061c82abc0871022f84ef810ca0b4f083502d382f640b5209d307a4837140c160b490335808ba0b4f05a704a580bb43bb105a7830f8169c3bb10a0f8f80824841ea21c6101e4831843b920ec90f9881b2419920df1050787d24086a0453011180bb435e203c68507c103c106a0a0e83ddc19041a82083f017b80fdc0f761b91016887fe414820ec10620825041822063103288156a141f0681070081184141e046701c087bc437e20e3500dc83d240ec601230444809540be202ff048d8000437420a810e908008419021fc1002080c841a0200610098803b408d21a3d004342abe155e1b0901d7414fe0d020e010458802c402f5070f838781b02139709cb04164165e0c821c0d0fca8027c042205c107608700405a20769010081b0407ff0921070081d9c147a1ec503a682974369a025d022e875341a9a054d022f80ffc12ca00eb0e6a8150c106a1d2d02cb86a9201d704d3050f86d8410420e4d072a805340d2a1ff10119872c4351a1ab50304803ac047903ff82d5874b4106a0bd101ff87354086604d30db0820841e020e4d011980e043bc2053e81ffc0ffc0c9e04a3050f86d8410420e4d072a8053408d602330ef0872c4351a042b031f40ffe0d8a0dc503bd80ffc354907678490838040ece026d04e283274106a092300e28120e08be064f02518287c10420bcd032a811ac3fe20483046781dfa12470dc503bf82dc439e20c8103508120400820af103358205c139e0bd10e1e814b408be06ee83b3c117c0ece064f02518287c36c2) (ReplayFast.packedGroup 6 0x17302994120e11e202ed04814011e037a0a9f0481418be0a7a059283d5c052407e2082a818dc0774159d090f87a8818f40bba035d06e287cf4121d09bb832081624061d059f80a480f8a0d8f092107a480fc4141e026d03bf8071412060b7100138184a141f0a0f02c941f2e1ea207cb00a481b1c0b3e02cb031e4167e1ea2005f016587b9200bf0f5105678017c10ba0b3d02ee81b241e7a0412802fc017c0b3d06c785e083d44091a06c701e841f2e1ea207cb03868796413ea05c90e7a80f4403ea1ef50de880ecc1e9203f104b28240c137605590063c20d4018e0a9f0ee28296406361a5883e5c1a041ea207cb05678026c0f560f8d00b6818f41e9203f1031782b8c14d609ff0023820d409060fcc8317c79d4086a090683d5c3d440f5606c9056487324141d07ab849083d440f560a3d042e80fc40c5e08690571829ac13fe00470563879320c5f06c502f1c0bb40bc6010e83d5c38041ea202730e3682cf41e9203f1048181eac038a0dc50309818bc0efd027384b38164c13d607ab843481eaa13d70f5104f58371406b907cb87a883dd4355a0cf50f7280d34155a0f5901f8821ba141f03f105074259e1ea20593079e427ae1ea2082b04f580fc406b9053f8507814fa01370f510332837c43a5a002d0496814b4013507ab84ff82b4c15c60a6b002383d440f560ec902ee86cf40956027b01f88259a0f570921070083d440f56026d02e282714167a0f49013d814b407e209030219812040caa0c810ee281f2a0f570f5103d5809cc024d07ab87a8820d4024f0127010a410fe14da019e8563c38041ea20ac700938717410ba083502414049e1ea20127059e818f40bba06c902098120c04f60c3506ce87af41d7a055d049e835b4087e02b303d58010403c209810722832043f82038106d081aa43c920f2105b881b440b0a00890780822e4394206450219813fc0bf60abd050a8139c0c9e1d5907d4837040212020107608310438020e910168836c40d7a09090f44813b438ea0065024f82a740e6e1b21047982b9436821f2503ef86e42093f09c10490835041c020f5100ca8127c35ca01d70250838e40a521f81038487e241ce2000103c482504136a025f059286f9411861fc502984075e1c0201d701d48280c0e12062b00b8817340001049f8f80824841ea20aed0f2a828b41fa20105040a8075c1f6204a10ff886af4000a0901034a80214166a0ae5047c81ac209cf0f5104db829fc09ce0a9d00328127c1d22013b07608070409e5013b85e0824841d220805014883b0418821c91009d879440c320be503aa86d8414060a5100eb8170a024f027b041a8120c0eba0ec904b380fc416590ac787a8869343e620f3d0126871340956027b02c94120e12420f51013d8120c158e0a3d0f6281e3410ba1d2d04a682f4407e20f490d528043c024e02fa8563c3d44158e0b3d031e81b240cca0a15055e80c3e12061cd503b980c3a158f1f01056387e34371a092d05e880fc41e9209030e6a8245c053601bb01478795436121d090248810ec03bd091785e0827041aea1de1048b8370402120201004b83b0418821c010ffa80b443daa0c010db082084041e068d04db82acc03ce0adb05284245e122e01c102bb83b040daa02d10ee2872c4143e082102af825d40466063e848bc083c136e0dad0279825d40c120a5502af87a84396206d48279c13cc143d0ac7849083d2404e6026d029682f4407e209030563870b209070d2907a8809ec0906078d048b8217209070bc10f808120c13de1f8d0dc6824b417a20f4901f880c6c12061dc50e6a8157c14fe04e70185835d40a6e0dad0e588130c3d4206090300825d408221e55050f8100c1045048387a882cf40c7a06c903328120c153a1de104f14011e1f020047007f4278e13c6096503c34278e12420f5101458278c0b760ae50185873540c9e005b06e08042404020355027f83b0418821c010e4880b4413f21ed5060087554041e01fb003281a8c0d961cb101ac8132c09421e4501eb86b943caa032a81ebc380400e20cb102948000407ae0e7101c0832840e11030b853f826dc041e01c102bb83b040466030a82ddc1a041ea205bb021981dcc09020ed10780871e400ca0c810fe080e041b421cb103d08022413020697063c87a840cde02250f2286a140c120d0107e886b941c1207d10f2a819dc102a00bf0107416ee1ea2005b02dd813fc06d6067301c086a840b420ca106408368400821db1036f8070418020ec10e008019405a202010ee2872c40c9e0933026541b7e1ea2020f015981b7c0c9e0a5f03b98019405221cb10e488132c0c3209338304824ca0dbf0681032083d441b82035507608724413f21d550032877143962066f026581c243c8a1a8503048276410a20d010d7281b7c1c1206768241c3d44032a09fb017b807fc39aa064f0eac83ea412ca0dc100848080437020ec10620870040f020db10484830041f02020f047982b94069204828479c081c05aa0a8e8241c3d4415ca1b410f9286e4410b605610dc486a843aa20c810fe08282435a21c8501908291436421d61067c874341ff21a85015e4245e13de1f31012687134122d09ef8490827bc09560bd10241827ec39aa08f30f6280fc4021d048382418083c0a1600fa84f7c24841c02026d02e282714093a052d07a480fc4063609ef0ee2810cc0c5e08a0807dc12ac17a202730490838043d8a074d052e8097407e200fb0e6a8043a01f70a7f052f8100c01f5048384e0824841c0201c100ea830041d820c410e0087fd405a203250fa887b54040206c10327815dc143e08210097808cc14a20b190dc8810240906027303a68097401d50483849083804138a0c9d029683d2407e204828139c12ac11e703f10231407ee0c8209b703278370406aa0ec10e48827e43aaa06cb023587954010a02e50702429ae042205c10d6083b0438020781074880b4404021ec10535402fe03820c010760870041d22020103278208a0cef067b033b808de0c9e0a1e8547c137c0e9e037a8255c19040d8e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xec103b48338402f1060b86e28182c16920bb9041c86da4021600ed04c7410fe087e0a1681c9c371408361bb8850bc27b4142d043f8f8081a04177a00bd066e810fa142f1f010340819041ea20a170e0687e541312009f0108817041d821c01074880b440ed20201036080e4c3f1a0f7500b681c3409ba063d03c686e34106a09eb07f880fc404f6009a84f5c27ac125a02d70e6a8287c09a608210db0825d408d606d506ba808cc3bc2013e81c9c0e4c029203e3013d83fc4031e083501ff83804169a1c5d00fa80d340b2d03ff81ff80a7c076503ff870080ffc09ae1c6d021682ab40b2d03ff84e483b243e6203fe826bc2f043a8209eb022c82164355a0cf5026b821a41b8a0ce1047d825dc0fde06b303b780e043cd21bf103674135e1f3204d700da4063e1ea203d10f72827ae19c205aa81c9c3d440726085d059e80f443dca0ee5036483cf40cca09eb00c783fc404e5018f80c7820aa0727083501c98169c13ea05c90e7a807d43dea02bb0de88120c008e03f102ac8296412061a59012a8031a0b4f092102d387b14069a06c30e964169e0b4e061f01f88026a0c3f061f0e64814fa0b4f1aad04e4833d4155a0f5901f882f440906004702d38219a142f0bc1032083d44142e1d9507ba86ab413920cf50f7280d34155a0835010b83d6417a2048302d7816241f31021783208052404f6053307f883d24141a02170da481624168a0f9903dc8365410260976850bc7c040d020f51050b87e341f1a016d026e818f40f1a1b8d041a81f2c029202cb07f883d24021e07d3038080e04147e04ff049582e3209ff012d020a83f32021f068907e641f2e125a0bd10241879d407e207170320816240f960f4902bf8043c09fe0b8d07e6823ac04aa03810355804b2021f1ca101c082e3411d70fcd04958095402590a178490838041ea20a17051e87b14169a1c5d062e811743a9a085d041a823ac3a5a0bd102d780fc40c8205890087423ae029202cb07f883d2411d61dc5072a423ae0c8208eb02c4822cc0b5d08eb8362822cc0b5e064103f082d141caa014d0475832040902004103358273c0ede0f7106d080bc409e2031b0338423ae11d6031b801480c6a142f0681070083d44142e08b10058873d401ba1f31079e87134106a096700a480b2c1fe20f49033487484030203a1064080e041b42048103808168412ae04130db48313212af1dc507984104e0826044d0670819ac36020b0104ab8188c01be034901de4104e0d12072c84b3c259c00590a17832083d44142e05af05068104c03920ee502cf87d6409060589008c4104e0c820413041a81b1c0b92081b0de88120c0b1205588363c7c040c82092103638026c00be0ff1045b80f243b920ec90e648118408ce058901c087d2437e208da845bc1a040c820e01045b80a3402ba1b3d07a481624168a066d0f46876f41106066b03e681054065a0029044f4220e1106032d020a81f32116f064107a4822dc102e077f03d582dc2116f0681032082484116e058905a286d24169209d30076816dc08ce010b01c086d140d721e690df8832840a1e0c6903e78094c00520383075a81b8c34d2069b0680416de3bb2066b02db8110a13a709d30eec805143572081302214274e08ce09d301c081c043cd21bf106508158c0606098f04d34158e12421b45035c8143c0ac603830014832a4155506c780a4819040b1206c68209c3d44167a03d102ee81b2408260149032083d4413761f3d0553426ee0bf609bb04874285e1ea2096501d9814cc141a0a17047782cf40bba087a8477c20d417a21b6905ec8017c1fe2046107a4823ba0f570c8102c4812040cd601c48477c70b411dd0a1787a883b940b3e0bd10fac416be0b5e0a17028c8237418ba07aa82d7c2f04091a09f500fa81eaa142f0a1704e483b24159207aa850bc285c0b5e034d0281416be12420e0107a8814cc0f960a3d0e2e82174106a0f4902d781dec089606c5033583c0407021aa5017d80c6a0ef7077b0225c1a243c99077b8362837140ef60349022586a3206371e4d020a825320b5f1d2d02d78043e0d8a02ed0087416be021e0433078080e04354a02fb0f26809541299053382998140c0b5e1cdd0f2c80c6a0b5f0f5103d5827d411ba053d076481774367a07cb041a816bc1e920ff10187837140c4e034906de8112e19c200de8187c19b40d1207cc83d5c3d440f560b3d01e883b940dca06c9020981f2c02920ff1018741eae106a07ab05e48172403921cc903e5816bc1e920ff106708037c12c20349022580f9a0f570921070081eac0b8a09c5044e802741e3a071d03e583d241fe20817056b814b415360dc503358009c11d50a9b80e281fc43b9a07e10e1682a6c05f50ad782198120419020b71056b41eae178207ab044682564076607cb014f80524008e0483052c8156404aa1a5883d5c2f04138207ab050c803a413ba05bd0f6e83d2403960ff1043880fc407e6081880e5c072c003209b304154072e02920ce100e580be40f4e052704d98051a0a4f03490293826f41482039680e5c072c103200e100b1815ec00861b89033081e9c1aa207810da0826f410721a6102938004c36c20555034a806fa03970dc500e582d240a4e021b0da0822040f4e0ec100bc871c439aa08390db881fdc0092098b003980c0a0f5707ab0345812ac0b3605af07a4833840a5e00df0dec80d24012600c28297c274c0a5e086903358235a0a5f052f0e6a81ecc3b8a06b90344826e20f6707b302b38028c002507ab80a4816bc129f094f03d5416be0a7e0a1787f881f2a0a070bc10ea083d443b2a0c5905da80ed4355a09c90f7282ab40f96083507a483fc41fb209d302818285c1eb205af03f781a24373107ef87cc819ac0b6e09768299c3d4412ca03b3029981fbc3dc905338299873740635053387a8814cc022605dc8299c14cc106a01728299c3d44167a0ee50372821ee0d92087b0209405ce17a21b690345805cc107207ca80b9c3fc410720f490230805cc385a0533046b87db40c160dc50eec405ce385a) (ReplayFast.packedGroup 6 0x2df01c083c0412021ed10f4086a840b420c8106d080d040742054e8127c1a043f7a034902b087a0435421d51064087f0400821be101278340207170381078040a8e11c20c7c8359c11f402a1019380d680242030f1f0100c382184032602de80c3c7c040d0201870fde4222e10fa0561003e4050e0d0201430fde422be150200af0e424040e0d02058104c080604020602a0816fc06041b02054f800182a02059700d301a0405ae36420cf88041c1a0401061fbc83ebc2d040e020c8101c080d0403020903800186a020e2f0d8100178000e00061fbc83b9c19041ea207730e6e8337409ba0919077283174113a071683b9c75040c820f5103b983dd40a8209ad01da87b94069a0aad038b41dce1ea20773057a80ab43eea037500cc810643d9204f5028a87a6405820e99017a8240c01b20f4903eb820d402d603d5016583fc40a9e02df0457876620a9f096502a7422be115e0fbd00768222a115f08af035980e0405461fd880b5c0b2c1fe2016b01c54240e029203f1048181eec14c61fd883b9c1dcc1fe203930f2c82b3a07270f5101c981f7437ba033d007a80fc4083608bc81c9c3d440726059d031e826743aea03f10496823840595039381c9819041ea20ac3036482b24399207168561c19041ea20ac3041583bd40e2e0d148415c19041ea2082b0e8a80f440dca0311020d810fc0cca045f036082af43e7a1c01050a8085406ba0c0102c48083c080d082b8320820ac0c820293041b821c412ce04fb06cc8106a09f7041b0320827041a8207c10de0834c43e3a036d0eb680c4409f5096780e98259c07e2052c8561c3d441e9a1f4d0d7a82174083603f10e9641dce12420f5103b982b0c147a1ec5076283d3414da078d0fa686bd410ba059f03628106c0bc61d2c8561c2b0c149a03928561c2b0c159f01dd0e4c82b3a15870f510561816740c7a099d0eba8167c3cea0435020d824b41e9209068561c3d4415861d15068a81b940d92059f01ae8106c1ea205fb01768199215871f010561812f40fba00f500cf8208c11c20483045e4208e104603ac8561c19041586082b804e81c5a15870641049082b0c04da0ef50f8e80c44087e08e102968120c10550ac380e98259a1057082300e241dce0c820f51004681c343cb203d100fa80a4e3dea071781888259a1047064107a88167c0fba059d00ee803340dca1f4d004e80c441045059f82cf828340aba04cd056781c5c0526039303b98190412420e010415828f43d8a0f4d0e2e80c44087e08e10e9681c3c17a20ac28415c1904106e082b0e6481ffa1057082b013d420de0c821b3d03ff420ae0c8209210700805241206043302408320416e2082b02e2827143e3a08370188810fa0fff031103ff409ee0c82027b046c814b4062206d6813dc190408361f1d0188809ea0837064101888106a105701d303ff40e4e0c82024d018880e4a0b3f01d304e0835041ea20acf02cf820ac1e9a07c10de0834c4067a099d01a3420ae1056043e82cfc09340725082b87a8820ac0b3e063c8415c3d441056085d02cfc3d240b3d082b87a88167c1e92082a8567c7bb4159d034780ce86b243e3a036d0eb6813ec3a29082b859e81b2410550ac38d5282b0c08661e4d0780826bc0702034682cfc24841c020f5102cf87b141e9a0b4d0e2e829b40f1a054d042e810fc0372070f0035823843a59006b83208162408be083505e8801ac129a04070f26401ae00d6067100148395200d70b710650825e41902038106d0812041a921e0902c0806043ee204330d40872e4005e013100358778406de033a82cfc24840726059f0136831b4371a1f1d03bf810fc16e20c810240815fc029204330481415fe11c2052c82cfc7c040d020f5102cf87e3436ea0b7503de83e340c7a099d0f1e838f4087e01b90470824b40e1e064105e8820d40afe0589022f81b5406ce03810503804b4080e0fcc81b3c39a403020d810d4080d9c16e20c810238874c41ad20873001481ddc3c4a07d1015c872c40f61087380f8821cc1ce207d082cfc3d440b3e1d150364810fc105708e1032083d440cca058904154167e3e020967025e8067c11c204bf02cf40e4e1ea2064d0d2683cf4389a0966813dc27041a820f5103e086f041a62033d04ce8067406da1d6d013d874520b3f033d0415822f212cf07ff0e7a833d401ba00cd0f9886ef411ea043f04708259a0fff0bc103ff80b741a320519046e8072403ca001502cf87d6407260119032081624129d039384788240c1e92039283ffc27041a8207ff014c802543fca0fe5032c87e640dea02c90211813641e92091302cc810d410e20dc506708265c11c2046304d181acc070206af0edc4244e122600e1049b809dc10dd042380a483d2407e20903041a8108c108507ff85e08208c12b209f502e483964087e08e10de883d2407e20903041a81ffc1085082384e08350410460cad03e086f041a62005900ce86b2406da1d6d027d83664086a061300a483d2410e20dc506708238408c6099f028b81acc070206af01dc4184e11b208f104818184c1e02038106c08000c138d04fb813d8236407e2090305e88298c0471027b87a4827b4106a0ce10470803840102027b04408110406c20ff10760831043802063105b0813ec01c603e68411c208c355a053d0764810fc11c2062f05964208e10460149020d82f0413820bc9050c803a4043208e103054106e11c2043e8411c2f043a8206d7062c8116410b209c907ac810fc10460f9904788240c1e920dc5020d81ee21047045f060880fc41d82090307488735410460bd10023827da0daf06d705e48283c1be106d7836b805dc0032096b07f88115c0c82045f0ef8816240d8207590379804e202ef017702c941c3e0e1e045e836bc10fc0032017781f88240c17a20a63041c4182e0032064107a48182c1fe21df10438834e410320177048e83fa40fd206d7025d802d41ec20c410e0081d441fc209c303a0405de106a0839032086da40b1201768305c190413da08350305820640b1200e102998027c0422)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e30fde4198e0cc61fbc8471c238c3d42068104b182c0416520793043e40e4e39720d11051487a120f270b6900c34258e041607d680f5c7ef41ea201eb04298258c3b02003f0f50873f40f2603e10580836a43f821be1070080e4c11a60165000041e4e1c020793021b80004356200d281c9c7ef40726026103c980f8416020b4103808320407020d4902c08260a07270e0107a880004086e03e10580836a43f821be10469873f212c71fbd070086c0416820da90380832043f820381024087d94134a1d6906b480d9437c204450d328798403021ea104fe811bc0fae096504b180e4c000204370d58811ea0727039307004258e1c021f8900b2800040f121ab10334801241d0a0963023dc0f8408f509638f80824041a820b7d06be80df412c603b1044d819f401221b8900e980b0c1c8206ff04404226e0c821fbd0490869a403fa1cb1017e82bf4368202c284b1c248417c209630d34807f43dfa0efd07b24258e12c6092084c1c16c413050963825081bf409ca096303bc4034e3e021d810e2a8034a086f1f010700810dc36020b4106d481c0419021fc101c081204141207210e22826940412034107e0869940b02090100008226c08df0f510e7e4033e396200b8844dc7c043562089b0067811ba11371f010340824840fc20b290dbc8302408de05e50f0a80e74094209f1035281de411360fd10d7e8024402220248821bc049419f907938700805943f7a0e0103c986c0416820701064080e043ad20d690f3087a8407271fa101c941e4e3e0206810fde87604120204810768832043f821aa105a081e843dc20b010f5082ca404c209828069c24040cd200d3024040d5e3f7a0357058082d041b520701064087f04070203410df0879843d42097d07a886df416fa037d0e7e875f40fae096503c9819043f7a0e01057e8691405fa0437003e40d5e1ea21cfd0dbe82df406fa097d0ebe80d5c12ca06d281abc190406220793036941f5e1c020b41038081f5c190203810fd080d0406ad017f8340809140ff2017e83c9c1e4c04170b69043e40e4e18d21f4483c9c1e4c18f9001f800f80e4a0f27014903c941c5e17a2071683dfc2cc419f90793827e815be0afa1e7d0321c35f402cf077d007e87df41efa01670d7481f0c3ba2064302b78150a0c870101043e86da401c2064280b3c270402ce07930fc0830440d820f810760870040f0207690440817043702009f012081efc1782020b0ee881ba407bd020b86a08082c0bde06fa83c9c209410fa07930730829e40f4d079383c986da414f20bc106a081e9c048202f9044081ba41d820dc100e8808440416060100be817bc17ca0ced0183825020f270bc1004f823f41ca205c100c481e9c18821c010e4880be43d120201074481ba43842079280b3c270402ce009f0108817041d821c01044081b040aa6008080b3c27041c82088101b083b0438020dc10138830441ec21f8100b38209405f206e90e10829e40f2d03078112826d4060e0525013e833641cf9016785e08059c056e0c8d0253417be1aa20643002bc6da410f905cb8320800be0b12017c8321c7ef413da064305068133401fa06410fde838040efa1b7d05be80df43afa0d7d02be825f402fa007d0f3e87df4146a08e10e3e80c441efa002f0dbc87a04354205a1064083684068203a102e582a0435021ab1000081bc400ad002f80178172e04fa0057873e8338409c2088b043e87a0435421d51064087f0435a207c901908758400ad002f801780e041e020f4503808172c0336087c82e5c7c041d0205cb048081d141dc205ac81e7c380439f21ab101e74190e01fa1f7d07be8190c0efa017d0f3e801f43e02068102f78000c06820d81075083204070206a10d5083c0415420e810f408172c36f2001682f7c1a043f7a0e0102f783bc436f21e810d50875440b420c810fe08368414121e0901a087214198a1db101d087a840ba61cf905674174e1c02012b02e9417be3e0206810fde838040bde027d038181a3c1d021e8102e5815840ed6000101bf87a8407a607a083b5c1a040ed61fbc8095c04ac3f79068f834081a3c3f7907038700873e410fa056100d687a0435421d510381805ae19021fc105048721402d505ef834081c5c065e05ef03ad4190e3f7a1e45046281df436fa0b7d01be875f41afa057d04be805f400fa1e7d07fc86a140c121c7d0321809f41cfa0ce10151875040d020e01044587a0435421d5102d0832043f820da1002086b440f92034101908291407420d0100008382417421c5106ec82ec403a600b7004f86b040f021ec10500875140ead00b78eb081384072600b68321c1c5c065e013701c08172c1e8a074481e9c320407a504cb826587ef20e0707030fde40efe0e2e03bf039380e041e020a8900d483e743de21bad03c281a043f7a0e01032181cac000202610f5081d0c3e0206810fde824840e7e0e008395c1cac10f906438f8087ef412420e01032181c2c1ff21c2900c2810a4032609690690869c4115e023c8319c7c043f7a092103f080fd4080200030154818cc3f820c2900c2815a40b0a0df501ed4064e3f7a064307fc81c2c03261f288385c1c2c0ce60a810d508014c158501938f80824840fc200790534815a40cfa1a7d000887a14374201930540802bc34c906438fde824841c0207e100008190c04c21ea10d42804dc1d021e8103398172c0bf205610534815a43e521e850d3e8115414f90643834087ef41c020001013081bc43d421a810d4287484026e0c810740801040c850ac38340838043562016102f3834020b6705b300988240a0bcf05e70fde4106e1aa21b9081abc0d5c05bd065b83408196c3f79064b83408192c3f790acf8d58871441502027d00f8417be0d0205ef0fde40e4e0c820b450e3e405fe1602017f016f416ce0d020e0107808240c070206f104c0836040b6602de829bc14dc3f7904f7827b87ef2065f0b0100bf81c5a060f0e0102a780c1c065d07bb83eb86c02059702cb00004240e09020f01064080e043a420d8104814153e3e02) (ReplayFast.packedGroup 6 0x7bb809281eea13b709db01a18038418f90727870081c9c099e03b70545413de18fa07f1073e40d0e18fa068906be82df419c2034280afc057c09ee09390329808e202bf015f0fde4203e06fa0d7d05be87ef4101e1af104558000a101f0641018882f443f7a09c103f086df410fa0a1300838203c044e08ff07be801f4070209a907a281c043de21e690df886eb406260c6905a480f543bc20187017e805f4107e0255073e86d0401b61b910d3e80404009e004a80edc287c0cc5004f84e083044194a06c107c083b0418821c0103c083a4405a20c310fa8819d418021b8101078193c10421b61058c82f041a821b4100278076c01661b9105ca82344036a0bf5011d4036e3e020921070082f1402420a29011483444366a09010f688036c0d621ba10430804dc145a0ae103538105c0262036f0d4082ff4059508538fde8133410a503bf8fde80efc35e2000301a083604190203810078833c41e02037d04818040c081e054e8481c1df4120604330543831f212070103063e822ae17a2069f043e418de16d2063682edc1a04090205db04558240a0d67064101fe81aca0a9f1f01049081f8438c203c90464803240a9e0df0816fc7984030202df0d4081a040cce1fbc84cdc021436c2051302bb80b44391a0ec104cd8370410ed03bf808181df436fa1f01049080df4077e1c6101e4823240192040f06f881f840cb603810f7886eb40a9d065b847f81182077f1fbd01df8283407aa0c7d05e88196c1afa0b7d02d98295c086602ed00838776214af071701c083c043de20313052b8776206271f010189828cc151505b3832080c4415c605b305418050e05fa0653043e416ce08660107043e4196e0c820f9506be82df43f7a07bf032d40efe0c82092f0188831f417a203bf0e6a80bb408660f010083816cc07020d7d0fec8196c02861dd904fd839f20cb70ad300be4050e3f7a0a390ef0833f402861cb1032d40efe16fa03bf06be82b4c0fe6017c81dfc7ef41afa07f300be82b8c150602fd0ef080efa1507064104e08350436821b91043e8203c1efa007d06a8804041506064f07d4875641b820109010086e041d820c410e0081e041b620c31055c830040b820f810107825043f0204df031081b6403b20e8c8541c2a0c152d07f383f98146e0a36087c81b7c248435021f450234874840042081d075a814443bfa0c810fe080dbc09421ad101908054a0a370107047f80e041e8a07010f788061a125f064102c4805f418fa0bd10176824bc10f9010381be82a1a0fb71b69047f4194e36d20107032941bde36d206f68543c190413820d410543809fe1ea2027f0505c7ef4106a0a0b04b286da40afa07da8505c21f40c820a0b0506825b40afa0dfd027e803f43efa1fbd008186bc4080208010f3e87c040d020e0102fe800041b02038107808146c08da086d01794146e0c82051b001781df40cd5051b834f80ed40332051b03e14040e0bfa05cb032082d141efa0bc10f8081a040206046d0436801b4135a1f750d6a87eb409d60aa30fde4040e02061e7d03db82df40efa0a770fde823fc020e047f03cd41ede1bc205e105be81df43e020901053b8041a08370409020d4282e0afa0641018882df41415051b81da8146a0f870ce103e183984104a07b7017e87df40c650a0b850586df40c0d0a77813e829da06271e81018982a2a02070b7d0505c6df414150ab7855b87ef214ef0a77073e408fe08220115041080b440c320ec10e48807040522023e8419c7ef43bc209fb017e40bce3f7a1af1000180bcc0541054f8d3e838d21507007d054182e240aee020e8545c1a0415020a8b02a74020e07aa0186852bc295c3f7901878fde86bc4169201868517c1a041c02098100c0828bc010507bb870086c040f760b41038081bc4190203810000801041065080f834087ef40ac2034904078040c03360ef103698093a040705fd0083823fc07020f45038087bc40406016680c3c061c3e0102038f8087ef4007e0349003e8080c073601ff00be8061e36020b0100c381e443da2090103a28399411760d110640823340e0d003f832081624125e017c80b3c7ef43bc202fc8497c17f4003e0381047f4007e141a001f067e423fe1b0208fe8509c279c020e0a130001418de1a2200f10f788320407020341047fc000c11fd049b80be823c418f909e785b48089c11fe09e70083c3c041206038104c083604020e02de847fc260403020d81047f80b7a077f03bf017e4224e0d960e048179c0bcc3541035781ab8224a0fe7035703f94040e3e021fbd0d4283fe40206013701c083c0405421e81065a8126a092f1d4104e083504092e063701be824ba0cc71fbd067e805d438f90393873e817f402fa085384298000a0d4f08b90544802e412d108a38001871f406820d81075083204070206a105a083c04154208a28419c1a040f760833016f41e6e06ae079a8197c20d43f7902278340838040f921ca1064080e043a42098106c08089c05bd0893843e81e6e36d2014303cd8224c065d07f385e88050c07020f01045481c0403520f9d0f7882c04360207f3035387c0412420901073280e4a06af06810320835041de203570d20805043f2a0f950331811bc36fa0b7d01be835f412fa057d0ebe82504042205c107608700405a2020103608059c18fa003f038080e043cc20bd10fde805fc0fae1ea0801fc2c0417a206d280b3c052402ce1fbd04b18214c007e064b0f5081bbc38fa03b1058082d041b520c810fe0871141f8205430db0820840d2a04db0f588033c05f9064b8340809140ff20d850580836a40e021fc101c086f840302064b05f04198e1ea209650e7e805fc0cc50357834080d5c048a0d85058082d040e020c8101c080d040b0201810485815bc17a2017e82b7c3d44101e1f248485c3d441216064b0e7e4242e08de064100bf8259412c6031105e0875043afa090b02468223402b2065902b786f421217090b0db480df400721b7d032182f6206af035700f5811bc04160963873e8238e18fa041507be4082e0416))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4de8505c282c005a1f290de88200e0fb602a387f880a8a144707db00168288c100604bf06264288e10060a2300bd41f6e09fa009e8207c3d441d921f31036487ef4081e0835023081f6c07021ef10dd68153a02f706810700822c40162017a804fc7df43cfa00fd004f426be135e0f7c84edc7df43cfa00fd063e839f4037a09da8151c31f405460a86804fc0cbc13b7064104ed805240622009f05e8824bc153e0a6303e342a7e05da0a9f00be839f41efa025501df8298e03720a6284edc31f403a6009f04ed80a8c077e038b03354276e0c8202a301df8276c141a058905a28172c114601028531c2f4414c60a13043e4027e0c821fbd0e0687e54013e021102e083b04380202d103b4808040d8200fd0fbe879f402860835022f8134c0b560c7c8269c2f4409a607bf02194076e39aa01da83dfc076c3f7a064f03df4134e3f7a0b4901ea8134c39aa0203043e4050e3f7a0965036e820d4077e0143026981c5c11c60a638531821f20e2f0ce1038b831f209a71fbd0ef08134c05f901438fde8735437fa0c7d00a180f540e2f071701c083c043de2069f043e4050e0286064f028d805f201d700eb0fde410ce0286077d0320875f412fa057d0f3e835f406fa03110219831f40546010301df80e2e0d120f7c8219c2f440866038b016f4050e0efa097d00a1879f43afa064102be835f406fa0c7d01888007c054603bf027b8015c0e4e087c80a1c0524028608ff031b805f406ae01b904f3821f211ff06410434875f40afa1b7d0f3e80bf415fa0bd102e5823fc10f9014380ca818dc0285012b8340804ac0bce03cf0680412fe097e04fd018987ef40b960435001f40c4e06261fbd02ed80f540aba05fd05178041c07021ef1034f4176e3f7a05fd00be828bc086a038102ed83d140e021ef10041412fe097e04fd0fde820d411ff1fbd02fe82df41afa037d0083823fc1426038100dc87bc4077e080f004f808440b820ec10e0080b44040206c1034f87784094602fc8189c7ef4381a0d9d02fe8284c037207c680bdc05ec3f7900838fde8020c0d3f069f000180c4a14c70a630fde42a7e153e1fbc83e3c203c077d0a2f8517823fa0c6f1f0104908718407921f310564811840c6e0df0800fc238402070103000f803f40cd7077d00be819ac1e02038103ed821f2003f077d000f81f1c3f7a07bf83df805f20f8f00fd067087ef413b61b7d00be82df406ae009f03e38778406920543017e80fdc00f9001f85068172c19fa00fd000f80e041b02005703dd8258a11c70ce1063e4276e36fa1d4106a08276c11c60c7506e887a641d320339070e803643b320853039d8087c13da014f0760837041822034b0e4881864156e079b0fec41cee0e761fbc8471c0df413820d41063e8238c0f820d3101b6875b4064e0d9903a5822040882036107608310438020dc103188150c02be085384298258a11c708e3067081f1c0a8600a300fb814dc028501f784e08350403ee015b03078125a11c71fbd02668238c0725) (ReplayFast.packedGroup 4 0x6630097808cc14a20537058c8390437220965020487df40996074d012e803aa09971fbd0505879f405fa0cfd0e3e801f405161cb103048000c3d4204cb03f581e820e5f072f039981bdc0566020f00e0830041d821c01033180b44040206c1011b40ace138202b3028581b2c0cc61e5500f38144c047e093a8365c75040c820d41032783ea41b820109010080d541d820c410e00872441d2209f9035e87a2418021c750eaa81b2c0cc61e55008287e4414021fc504aa821441c0a067b07fe815d411ce0b25019141bde0d021fbd06a08380410fa06f701c083c040d0e1aa106408010418e20a090390804ac3c8a0289033b871f40c1200710658801f41812000106808089405620941020d81be20cef1e55033b801f4010a099b0107802fc0ffa057684cdc266c0c9e0dc101aa83b04392209f90eaa8224a0cef06810fde83804350a0ff90680800041c1202b105d08089437620815005f8083c0a160676817bc75040c82019504fd80bdc0c9e1d5907d4837040212020101aa86e041d820c410e00872440f020d450748815141b6209f90fa882424180205c10eaa83e04041e06cb044586d04151e1c7d0dc8825443caa01050fc88280412aa06b301338234211171fbd043e86d0437221b890547801f411160609042d86a8402d61d508419c7ef4106603490ef0801f405fa064f057180bdc040e1d5907d4807fc1b820109010086e0405aa0ec10620870040f02037b06d882424180205c107c08083c0e9e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdfd02fe8103c12fa046f02be80a8c1006027f07f881f6a054701490511c13f40c82058905114103e01fa1b7d03be813f408de1f7d02be875f4081e097d01518027a081f014904be8103c1fe2027f02be86df40efa0dfd07a8817f439fa04fd004f827fc09350a23824d8027a081f040f05114200e1ea206650016824b4100509ff87a8827fc15a60ae30535873f414160149027e80cbc13b60f7d0694811bc1bfa1f7d05058193c13f61cd5007e820cc05ed064f83278083c0a160a0b05e8820cc01fa1e7d017e80a2c0006072f0e6a829fc14be09b70148872440c320a1f00ed8132a0c9f09c1049083804038201d5060083b0418821c010ffa80b44064a1f510f6a808040d82064f02bb8287c1042) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1ffd06fe83d4439fa01d302fe825f406fa057d06be811bc3afa08e10207411be36fa046f063e875f40fb601bd0478805f41cfa0a230387826ba08df1d7d0207c7ff436fa) (ReplayFast.packedGroup 0 0xe9c2df40efa)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x200000000104002000001000002000001020000040090000040020000000000, 0x1000000000000000000000000000000000000000000000000, 0x100000000104000000001000002000001020000040090000040020000000000]
private def outputSlots : List Nat := [953, 4062, 233]

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem checkOutputs :
    List.map (ReplayFast.get4 (ReplayFast.runProg 8 (ReplayFast.evenMask 8)
      (bank4, ReplayFast.get4 bank4 0) pr).1) outputSlots = certifiedSet := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem certifiedValid {p : Path} {w : List Nat}
    (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w)
    (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56))
    (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    ∀ c ∈ certifiedSet, Valid (CertH5.Sinz.extAssign p w) c := by
  intro c hc
  have hg : ReplayFast.Good4 (CertH5.Sinz.extAssign p w) bank4 :=
    ReplayFast.good4_fromStore2 (Replay.init (bankLink m sz extraU0 extraU1))
  have hs := (ReplayFast.runProg_sound (st := (bank4, ReplayFast.get4 bank4 0))
    8 8 hg (hg 0) pr).1
  rw [← checkOutputs] at hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact hs i
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 ||| neg 124)) (b20 : f 20 = true) (b27 : f 27 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 76, 79, 90, 113, 120, 145, 168, 193, 206, 212, 249] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 54 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212 ||| 2 ^ 249).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h54, h76, h79, h90, h113, h120, h145, h168, h193, h206, h212, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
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
theorem Packed33Bank.L0Proof : Packed33Bank.R1.H1 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 ||| neg 124) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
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
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b38 b39 b45 b56 b60 b72 b84 b96 b103 b106 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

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

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R1.H2 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 96) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| pos 103 ||| pos 106 ||| pos 124)) (b20 : f 20 = true) (b27 : f 27 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b103 : f 103 = false) (b106 : f 106 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 76, 79, 90, 113, 120, 145, 168, 206, 212, 248] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| pos 103 ||| pos 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 54 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 206 ||| 2 ^ 212 ||| 2 ^ 248).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h54, h76, h79, h90, h113, h120, h145, h168, h206, h212, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R0.H2 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| pos 103 ||| pos 106 ||| pos 124) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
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
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b38 b39 b45 b56 b60 b72 b84 b103 b106 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof)
