import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(48,true,true),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  (∀ z ∈ ([(0,false,true),(48,true,true),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(0,false,false),(48,true,true),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (0 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (∀ z ∈ ([(60,true,true),(0,false,true),(48,true,true),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(60,true,false),(0,false,true),(48,true,true),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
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
  (∀ z ∈ ([(21,false,true),(60,true,true),(0,false,true),(48,true,true),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(21,false,false),(60,true,true),(0,false,true),(48,true,true),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (21 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R3



namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40133852274697) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))) (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 120295719893927177397289094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 44531361898505))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469))) (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118208171532423) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 119309428007063) (.fork (leaf 101715094446217) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 12550660251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 51129505521691))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 55528088969221) (leaf 88253503491431971867082756))) (.fork (leaf 88255274414894044227608610) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))))) (.fork (.fork (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875298439))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149)))) (.fork (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 103915460059277)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 61026049777679)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 103915996995749))))) (.fork (.fork (.fork (leaf 103915996995733) (.fork (leaf 99517816152213) (leaf 103915996881045))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 100617327796375)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 55531042021381) (.fork (leaf 97926681115943860034904130) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125907840311429))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127008023044231) (.fork (leaf 137221566992417901101244610) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425))) (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128107132035271) (.fork (leaf 128106595147913) (leaf 128107132035269)))))) (.fork (.fork (.fork (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 59929625501773) (leaf 59928551661581))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 114912724033677)))) (.fork (.fork (leaf 130306155323533) (.fork (leaf 130306960629957) (leaf 121509793800333))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))) (.fork (leaf 1712209) (.fork (leaf 62127843418185) (leaf 62127843418129)))) (.fork (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 140244250521373594172883144) (.fork (leaf 140244250453817950360633488) (leaf 102158438020455122562727954))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 46734814781461) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))) (.fork (leaf 119311307415701) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 65427317907527))) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804653068487))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244))) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))) (.fork (leaf 141302345490649) (.fork (leaf 123710025179297) (leaf 141302345490641)))) (.fork (.fork (leaf 141302345474265) (.fork (leaf 123709890961569) (leaf 141302345474257))) (.fork (leaf 141302345441489) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)))))) (.fork (.fork (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574767) (.fork (leaf 110621361574202983892762670) (leaf 140203773452463))) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (leaf 62129856946225) (.fork (leaf 62129722499121) (leaf 111225898279995991999184976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 66528306045013)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 66528440393785) (leaf 66528440295513)))) (.fork (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951))))) (.fork (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951))) (.fork (leaf 4227337) (.fork (leaf 4309257) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227361))) (.fork (leaf 4292897) (.fork (leaf 4243749) (leaf 4210983)))))) (.fork (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4358455))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221))) (.fork (leaf 4407687) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4505997) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489677) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))))) (.fork (.fork (.fork (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4456921)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4456937))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4506093))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1335435)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))))) (.fork (.fork (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))))) (.fork (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))))) (.fork (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x262984008242c2b961fcb0b158506c112614931be4875cc14561e6b0aee872f4709209b49be4c20042e92148b0e8d877242bd214490b94851c438e208150f4087e942e42165304da82a8c29a926c98400871842ac21e809964c29cc2ae617730b39875cc3ee616eb0a0d8746c2ad63f498a49857746e931f3d05518ed26104608c30b294cd2612161d0b0b85859cc3ae61f7305358246c13d61e1b0aee8208c292608c31d24c2a8c2ca52a498a458c9263ae61e6a9124c59cc3ae60a6b048d827ac5c2138498b908a126159a1e349824c79743f7a3a889fc4c20043f4216610f4049e2617d2090d05b0821243b6a3d8985858b62616e6152a9ac4c52b43b6a162b0a95859cc16e60a6b0b0d8da262bba1ea30a494ea2628fa0a329544c2504134216f89144c74e42d7216f89644c5a8c17a534898fb98502a491309430fcc87ee251131e5d0a5c87bf43a713f098e38877225e13090d05b088fc44de21db49584c7fe4180a1d569184c75cc14353d098486893825a130a6b0aee4d4263cba2109059e8276462131e990e9c484263cba1dd505cc87fd4137a14b89d04c5b643a712a0985f98502c2ce61f7305358246c3bd62e109c04c57745013167305354c0261046200994d88286a7fe31f630aee4bfc62d4614929bf8c2fa416c223f11cf88512267e316550aee48fc617d20b610486824c26be30bf70a718243a73e33af10e854a7c6155a17610449828e438960b730b0d49bc612563af18eb987fca55e334f10e0d4cbc6121a1ed69178c59cc28353cf18a0d859cc119534f184b9826aa49e30afd0fa24e3c639b63d310bcd82fb47ee309c70b2e4bdc63b36163b0f1449dc63b361fda9db8c7a4c1536159b0b4d8766c158e08671ee88a74272e31e5d057e873f43d6521718e50872c27ce31e930e1d824ec2d36085b0afd82b1c38ce1c950b2e8297417da20309c38c73a47fa21c9505f687fec2cba085b0ae349ec62b6a3bb184f58aec63ae6092a99d8c59cc3ae60a6b04f58d6c62bba14430b114e6c614721cd894d8c75cc13d531b19210878a2436316510a2f4fac63d26163b05fd87b1c10ce29d10f148297439d2171d0e4a870cc29a538b18b28822fa51632631055887d6c39b6169b0bcd870ec138e25d09598c766c17f61c949198c210c17a53d318f4987d6c39b6169b0bcd870ec2f4e09c70f148534c2e3a0a5c9318c52845d213a318e9587dcc149532318ecd8536a446309650a694f0c63cba1d950bca8517c2fda165d114885fd2406316b30a694ff463d26171d0e748534c392a17a719e8c5a6c2bf523d18ecd87b1a7ba30a5d05f68d7462e3a14d292e8c78a429d20a5c94e8c7b1c10ce21d19700859727da31e5d0be38569c167a1c93057e85a4a65a31e5d0f498560c2f061f2f0537827bc2db2169904528719428f21ef9043d85a6c2cf52b518b86824fa66a315850bbd823ec2d361d9b05dd871ec15720bb898a8c79743a321ee7049b82e3c2e9e09f70a828704473821d390ecd826ea68a308010ba487a043b921d2104f4824c27f2315a50a62851126f2315e30e4987974134e1da70b4d85e6c15361dc70add82cf459421dd9045c8fa4615c22e9185f0825026d231c550e7a49a46100217490e8882c442c61229191f08721a79231e6b0eb98746a69231e930e1d85cec2f4e2a109848c5e9c4123169b05634fc46158e33210b4d87b843fc235e09588c734c29a5331185398d44462c13d118f85891846a2316730b4187a0c7c8129118f2e826f42f7a16929f08c7e943af12e1190508e7826c2315dd0f1a8bc842cd52a118f148534c44231f091e08c559415d12c1184008d0042e9124118eb9855ca702308010a308a88260230a430b114804639723f809ff0c51e45fc3099b0a3d4df86100208810fcb8e78257c31cb90bbc4cf8614b21c3891f0c266c2d8d3de184cd87dea5bc3169b1af0c2a6c128125e18f0e82da273c33ee10f418eb84514216529f70c508c144616831370c76cc2ca53ae18f418b68255c31e23042b873dc139e159f05ff8938648c2316115b082fcc281616730fb9829ac12361deb1dd04ad8610021749113087a043ea2146104988c6843bd21dc898b0c29cc2ae617730b39875cc3ee616eb0e8d855ac774122618ba4825847d4231a10ee4491863e16148b0545859cc3ae61f730b75879ac2e363ba190508594c3b6628a105118b6863e8615dc9ad0c206438321e289cd0cb2842d2529a19c5085d22634309e90468824c27d431de90b48854c26d430bdb0fed85a6c3b3617a70f638f2865c020a5c9650c79743e061d03059e4e28638a61dc89450c76cc108616229050c56cc11860a229790c25cc385537218ea482d2429122b218a788250266431e5d056387b1c2d361d9b054d8771c3fb609bb059e82d243a062021045c4988612c209550eda4a88612c21e809910c59cc2b5522218400850d43d9a0a210ada490862d361c3a9c10c7a042ad61f730bb9480863cba0bd90f7e82504178214b89de0c510c11e92bc18581822e26783169b0ecd82a6c3fb609410a448752273830867170088b0263831fdb04dd89b0416920bc10e9c49b062b361fdb04a0822243a9122c18a6d858ec3d8e34c18558872c471830a5d0b2e853a43b521e289fa0c22942d3227810ecd858ec2f761c7b05fd8219c15722e0105dc8725438a231418532878a24283169b054d4f9062dd614229720c2ef43a7136418acd87f6c3a920b4904448890611e209409e20c5aec2b76169b0bcd870ec10761e290b84875227f031ff90abc4be063f4a3781846187de24f031e5d0acd826ec3af608fb0be3874e429721efd059e856f42b0a1685047885c146d0315d904a049a063cba15990ecc82cf43b8e17c70fe385a6c3b36085b0fad858ec3f361cb11780c78a42da209409380c7a4c2c760b3b05fd8219c5c021c950f32825943c5214d30e2885dc43fda17a89700c90043d2536018f98853e417713a018acd875ec11f609410b82823c415093401940087a0248031fb30a398534a500315730eb98522c3b91) (ReplayFast.packedGroup 6 0x1f7305358246c3bd637e0935acb2d42ce62ab58fe58506c456b14d50ec68524a596b08010ba4829cc3e161e8104c78b4d429261d8d0a6a820ac12e617f318d0854c416521dc8969ac5d2438360a1b04b9875cc10561ff30a6a8c6847e113635840085d245e121db50588878ac1256152b04b9875cc16e609f30ff982c2c2a6214490594823042f213bd58f518524c55e20b8c91eaca7443b36159b04a08514415621f5b0e6d85a6c2f3617a704e3887424dab1d9b0fc34eb56290a1744956ac566c128132d58ff88f35245ab1ce304494f35610121ce2966ac200429c60acd042487e2411ca0ac11cd88fe025eab08010e1a85c842bba084919aac29ac46ab167304854f5563c16150b0f158706c109209b5044982b343a113e558a90875e25cab15f30aa5829ac2bba3ae10bbc875e42eb214d0962ac577475c208fd0ebc4e1563f4a08c3041185bac2bd6167305b987c2c2f9632a9040a4ce562c96094b0b3982dcc2dd60b1b1da44e6563da6149318cac72e4283616730b254ba563c521c9519e8870ea752b1673154ac592c397132958eba82fd2452b1f0b0545859cc3ee616eb0a0d85c6c10461493046187b4c2ca537158ecd8566a4e2b0b290a244ec565c021c94958ac593c64293315847287ba46552088b04b9877cc3a9614d11fc04c45613e61e8b0ec882aa25c2b17490bd282d943b921f2905e94c856100217490fff8e81449ca0b110b888279c3d2e1f971f8c87d0c2c322be50a828fb9257cb08930a4987df43ac60b790aa58752c2ce609731f828546c76513ee5850d875cc13d608230fc1859443bce0ab1045285a647fc208da9272c20042e9231a50e308f6945df22fa5136487ac413621cc90a9b896a43e86178904728b994283616730af98592c2a9623189732c224c29261f7d0eb18b1942ce615f30aa58fe9258cb3f0505698594c2a3609730ef98752c7f4b14d10fbc4be9614e615730b39875cc28363f050e8d8bca27b4b09230a7b8524c4d92141b14d2c59cc14e531a591928ea945df209230a7b8c29429253aa5840085d2411ba24a50f58854dc694b25a90fc449296764a157d04498c29628361e1b0b3987dcc3e16170b19924ec96595229a91992ccaa410912325840085d2413622cc5177c8f91412ba30250b398242c3f96162b0a0d8224c2926157d0bbe8b2a4136a32a90a2485b043b1a14d49812c29cc3e16091b0a4d8caa4730a29a90a248bca42e921c1b050d8586c12e61d7305b9820ac1796152b15d4877242cd21e69040a8574c458b16530eb185cca598b080104918757411ba14930a0d8706c2c361e1b0b39825cc16e61f73053987c2c2856082b0a9585c2c6552144915d48fea453413e458ba48bbe412ba3b051f82859cc14e61f0b19548e614104629a90f75827ac2bd6144904b9875cc16e6082b04958286c2f962ba90a49877243da625858b3482052730b08010ba4875f42afa08930e0d8586c3c36097305b987dcc1056152b0b85826d4289216c115d48c2163d021df10ee44fc162dd6141b041189c162afa08929d82ce4141046157d0ba18224c2ca6141b1282c59cc123539058b75827ac2ce61d73048d8286c2ca61d6304494e8162e9216830f418260c2b2e0b770aae85cbc104616eb0f75827ac2ce609730eb9829cc3e16154b04158742c125626c919548212428922ba90ee4859a47df30a690bbc4bbe67e3209e70a9b8de647f7214930a0d8286c2c361e1b0b39875cc16e61f73053987c2c285614eb05e5827ac2a56170b13648caa41092144914bc889e429852979840085d24104608bd04da85c843c6a3a798f4085fc428e21dc8913cc20042e920b33040a85ca43b921df10f4085b044cb13fb9840082a8c3e7a1cbd055e8aae44d922f39105c87a042e4209b50b15824ac2a5616730eb982dcc123609eb0b0d8e2e255730a730ab9859cc3ae616eb0a0d8746c71730823145cc224c3c661652905cc200418022438979ccf8e42ce61f0b048d8caa42ca608490e8585c2c3ae61f7304f58786c10461e3304494f8e6121616eb0a0d82124104608931954878cc15162c398b2987dcc2e3524399c6c8876477b216730b1585bac283609b51cac8208a77b317490f85850ac65521dc90b3485fc4102a0bcb0eb9824ac775121d98af4851c42892090b0e85859cc3ae6091b05e5827ac2ca6081505998208a71b317490b728ad642e5208a90a2487b042a1609730a794ad6640b20823132c859cc2c56141b04da8e56611260acd0f19878d42ca61c2b04b98546a4cb317490f85850ac29d61dc90a6185fc43c661e350449826d45b12161a902cc7bac12e62f998b6587c926f3308010ba48577414d61e6b0ab5859cc3ae61f7304858572c3f96162b05f58506c291617730a498caa44d9208490a248aea43b9216690ef8820543d021ed3104cc29c413453f199d34896a465923518938cc595439321ebc958cc7e9411863918918cc534457c13d199bc085d8c39b13519858b8efa24a331ea30eb84e4662ef2154b0ea5859cc12e616eb0a0d859ac10462a198a498c8663e7a15dc910cc7cf4154630190b294d0662ca21f5b05584e06614a21e28940cc720c297130198fd28230c104617790b75859cc2a953be98fdb8afa610021749195489b24109214491ab4859cc28560a6b048d8577449d21c1b050d8586c12e61d7305b98226c1796152b1834493a6100208930a4987cf4397a0aa30b298230c16c6082304f5875cc125609b50b90878d26ad3174905658572c283626290a4987d242f4a08150f6987c9274d31f0b0a4582a2c2ce61d730fb985bac28361e6b0b8d8fd2260d339290ee48fea62fe21df10f4085b0477531e3504da4aea6100214710e3887a0429aa172104da496a656521f4314d4c242c3a16170b0b39875cc3ee6091b04f58786c7e5132a98ba4857a43dd21dc89654c7c2c151616730fb985bac2836171b1f94c208c5e5308930a498758c76530ad30b294aca6121638090b858cd243ee61f3d0f0d8524a725317490b9487ca4102a1fa50b2982a8c4661)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6b0ee48eb842f4a3ef891f1c524c28361c1b050d859cc12e61d730f858226c17962e15040a4db8e10020b010b8089d8c2d061e830fc98208c2dd609eb0b39875cc3fd61d0b050d8212465aa089293b1c20042bba25a90535859ac1092167304b982c8410121ff104908506c3a96081b17c088b524cc714930a0d8706c2ce60973048d8226c17a616529231c593c534538638ac28a18e2ef61f7b0b4d8266c387617a70efd8d68476292ba385198534a67471749048d85c6c2ce61f730ae582a2c724529a3840085d244e461481058885c442b2e08c90aee896a456320a6b0f35851242ce61d730e058506c3a3614930b2985a8c3ae127238e2f8ec8e10021e8105398cb242ce616830f4185bac104539238ee485e94102931238ee982e343ae13e23848582fac28921c7104d14e88e100233110f404c88e12ba155d0eae82d742eba173d1f468aca4659208490a248fe0c698608010ba48540410121ff11c4185ca4558614930a0d8706c1436167304b9875cc1236089b05e58e4a255870aa30f9e8bdf470aa3bfd04494d30e100217490f4088f7459fa1d11058885c443e2208c904188ac6472861ea3110c875c4123616730e054e50e3ffe14930a0d8706c1436167304b9875cc14d6091b0505822ac295609eb1cf08594c1086150d0b7a85db43ae13f83840085d243ffe1cbd103a8524c28361c1b050d859cc12e61d73048d8282c11361ff305e5852ac725238830f408744416220a311241854342caa1d709241c55543ae138838400854043be22d5c9041c766c2c7635a09781c266c28b53703854d8566c2d361d9b05638219c79413d0392828594a5a0717491efe8d3f415460abd15948bce45efa14490449851c45aba17a5053482fc42fe23bfd04618208c2dd609eb0b39875cc3f16154b0a25828e47a313bfd8b298738c2a360973040d4f7f63e7a08430a498706c14361e1b04b9875cc3ee616cb05e585c2c289214710f9288bf6102a17a516ae4b3f65c7a3f7c9a7ec20042926237d0f0d82b043ee627ec9fbec95f43dad2f7d8a0d8286c2ce61d73048d827ac6e91237d8a4987af4383609730eb5495f6100217490fff82fa4497a1c2505128227c29920b930a0f820542b961dcb05e5859cc12e61d73053982cac1156086b0e858286c3d0215750a248524c14e2087104608728c3e7a0aaf0a8f85bb42f5a16f50ee28287c114a16990e6a827b42b0a174d0a7d8216c108d24bd840085d24565232c90424851243d0208c10a388b57414d20a3105f987fcc281616730eb987dcc12360a1b0ef58dd2429252e3d840085d243a220b110b888572416ce0be9051882fcc3fe616730eb98246c143622190a494bf763ee61dea9beecd2243bd527dd8fff826fa77bb1fff048b87c343d2d23dd8ba487ffc296a3e5d15868db742b920b670f4b8745c56a23e6c9b6ecd9744aba235d040087a0414e61e730b39825cc3816162b0a0d870ac136a08930a49878d43d4614e30eb8857a47aa9235d8a388787c5abb17491d34877224abb17490b648e9a465922b2915f44f9762c1a14431a8e4d97610021749190e87a0468ba16c90f748aca42891345d8ba48fa742836161b0f0d859cc16e61f730af987e2c2a96142b0a9585c2c3b6a14490fc4824342dca15e9100e8589477b13e9d8a4982a8c3e7a0abd1a8e824342c1a2b1d04858742c2ce61d73048d827ac104608c30b2985d24144a16250a648afb2563b14490fc4823942dca15e91c8e4d4763b6a3bb10b114e4762e923e1d0b128e9a457d13e1d9d0e859cc77b2085315f64e87611e61ef31e764c87614e61e730b39825cc1216162b0a0d870ac565a1f88900ec786c7eda1f73047289fb62e1614489df6c25cc11552bed8400829cc2be61f8b0aa5850ac3fd61e811fb68224c29260abd16768d3b43f12150b04b9853cc13e63ced85c887b0259db14d10abc4d3b62f0a1ce30e6c82b3414723a3104da4fdb62c361e1b05b987dcc3896152b0b85826d43f1214d10f1a8fe0459aa14090e6c8526453e13e6d840085d243ffe32c91d348aca457d21511058885c442dce0817054b87a5c3b2e085705008540411922b190b0c88cb428921f890b728c2b4443216530a498210c28361c1b0b0d859cc12e60b730a15826ac10d6089b0a9582f4c136a0aed0f1a85334109930ad848d8546c2ce609730b158506c38562b2d84da8a1241125232d84388a4b42ce6352d8e058506c4a3214929496c552c2856091b110c8594c29261cd304218706c1436161b04b9875cc16e60a0b0bc5875ac11360bcb04f58712c2a561ebd0411826d411321e350fa6875c4131a1de717a6823942dca3f8105e982db4393209050b288229438b217e70f628cd442cc614a70e538266c3b361e470b368a7425e9b08490a6689c6477aa1c390ee9859e410293d4d84618eb846a9b3c910b29495362a960a6b1d7085de2629b1fff155a859cc2c16154b0ad5851ac14d615dd1d708af9416f217790e0d823f43efa0b590fd28239412e6084904158742429aa158d0a8e85b327b1b16730b754b63628361e1b0b3987dcc3e16170b1c464863612e6082a9f46c20042e921c810f58826c413920b770a7b8d292791b16730f858caa2691b2ca914d48e236655214489446c506c143616730eb987c2c604a09eb1cc28208a561b080105f48243416c236350b4a881d45fea09e70a4785cbc115e1fcf0a9b8de645f4a3aa51c0687a045eaa09210ada89bc447e1380d840085b04398214491cf8854c25feb08010ba4887d469ea0b110b88857242b2e1f97134889ed43fe61f4311848af9243eb0801060087d4447e237f10bf987fcc12e61d7304158286c456934f59b3a8224c2926152318ba8512412161d0b0b39875cc14d6091b04f58288c2c4620a10f418eb8415a6098f0b294c5d6100217490f5885b044d693675840085d2414361e1b0eb987dcc3fe6170b0a988212428921cc104d889ad240eb1cbd045e8bed6292637b590048588a4f6b08010ba482204162217110ae48565c4d222b1905f98502c2ce6) (ReplayFast.packedGroup 6 0xac71f6885a6c174636fb8bd38534a4df709f70bb882d2471f63de10bed4f3ee415617a8967dc276c39f616890aa24e3ee3cba1d190f8c82a1241f715b313704fdee2ce6149a97bdc22e42d3616ba93bdc77c43d013b7b8e388512256f71db51ec48512246f7080905388b0425af716d90b7c4d5ee176616c50a828b2ec28e616150a8a87ecc5c0228630bd387e9c38ce169b04cd8216c3eb60adb04838229c15f616a7049d872c4156232bb0e28878a413a217690e1787fe479361f9f154d856b42f5a0a750bf18598c15e21f450f1c8561255770ac30f7c4caee3ffa1e03053a87e7a59773b3b0e1787fe455b61ffd0f0187e7c14ea1707042d876ec58353b3b8e3285b64527614a50e4a82fec3b3609bb0b4c874e25277223b0e4a857ec2ff6169b0bcd870ec39b62a3b8f14827443961223b9fed8274439621f5b0a6d85a6c3b36167b04dd88a227fb71ec30f148d76c3876209b0b4d856b447b716bb0a138b76e390608b89aedc78a438760a3b0b4d8266c2d7615db057d874e42d121f050aa24ab6e385e3c9b0fcf8aa6c2f5a15ad1bad8916c38760a3b0b4d8266c3eb62f9a9badc2f2414ca08a50f498725450c61dfb0bfd87fec1336179b042d85b6c3a8e1cdb0ae382bc439620ab10a74871742ca216990e0e87f4c2b09245b8f14852946f36169b0fad8fe6e38a20ab097cdc2d6c7535379b8f498756c3e8e17a7174d872542cca14d30ff68ea6c39b6179b04e38866e113a1c5c9f4dc29442fe92e9b8bfd85e6c39b63a9b8fe8872c2553739c10e3a88a6e3b361d069e4dc2ab4613615610e3089b2451372fa51d914c26e60161c2e904dc7a4c3876093b0b4d8216c2bf60ac70e338725414ba1ca51a8dc747429a5251b8f4985a4c15261fd30a598534a7c371e930e5882ba439b6171d0bcd8534c2ff61ca50e4a4b06e2d3214b89a0dc75cc48370a1b04494e06e1692281b93b88e70260371ebf100dcafac11dd3feb842d87f1a5fd70a9b0e1d89fae12821f910f144afae2b8a17bf16f548fae1536169b0bbd4b7ae123e21ea9af5c7a6c3ef609410ae082704150921eb92558222461d61dbf05d7854142bb20ab110d58536c2da21d9b1fd587f6c2ee21e489875c76fc72d60895170085e9c2d361f5b05ed872c43c9216a10b6885aa47f560bae9cb5c2ebc2a0a15d910d585b447f5616a90ed4856a43c920bdb0fed85a6c3b361f4705fd87b1c392a1c5d0b32822727f571e5d0f14870ec1476169b04cd82f6c2d760afb0f24874e411721485134082bf42e8921ab8f2e872c43eb614db0b4d8766c14b60a0704dd82e84117216fd0b9a492ae7e560bae9c55c72542cca14d29855c7a8c2bb920ab8ff68534a7e57150517158766c29b6163b05fd8219c39621dbf17008f8ac3c5e09d10e32878a4425714a50e4a4f8ae38f23f409715c79743d86159b0fed826ec11f60a2704a08566411e214b91444874e43c921c830f22856f4130937cb8f49879b412da0b5f0577821bc10ba15c511e88d9024b971d9b0a6d82ac253971c6d043685f7a43971e0d0f6b4fb2e2e921de904f4877224d970ad30b518588c2fbe090d04eb4f32e143e1ddf0b6b8243456c138cb9865876fc429530cb8f49879b43ada169704bb82d7c2a1e0b3f0577825fc10de0bf50f6282eb438220a870ecd8d902429717170bdf8fe2a5c9717c518a84d92e17b6169b0e7d4e92e3cba1d19049b87a3c3a9e174f04fb85414382217c505d68f1043a713f8b852f821dc2d7e160f049f82eb42a0a1c110f4988f546416258b85f68534a731736a10ea44a62e10023e550bbc4862e2d061e8304114ba2e3d46084c9b45c52641471268b944482cf275171fff04498506c2ce61cab0ad5851ac151a151d0ee64a22e100208490a248cb5474152f0b8f0d87dcc2e15270b8ef6878a2761717c7059e4ac2e4f6216229985c242c2891230b8a5c8a2245a170883059e4d42e2a1a1d730a554e42e3ec608930b668c88428353e0b8bcd8271a5c1717ed1c784d82e2bb21d990e9c4e82e41321e809505c26d42a19320b8bd38219c2d361d9b0fad8566c1562280b8a2882502601727b305f4823943dd23073058b88fca77e7165d18488534a67e70b03059e48fce65521f0b04458522c39160a8b0b39825cc3ae60b730fb985bac28361df30ea5879ac1296171b04498524c51e6155d1ba44a3ce100223730b4182b4c2ca61d630461857742e02231899b9c2c743c51237384118717c75c12d738f49829942cca1e290a69824ec10b61c669f39c5a6c2f4d2e738e7d82bec2df6169b04cd8766c2ef61fa714e8856145c021ded048a8fac260e70801048c8546415ce0b01198a49ece10022db30f0082c042eba1cdd12314b6ce75a6333312598b34c3d0609830aae87d7410463c930b75827ac2ce61d730e8582124289214711ff1492ce10021749058885c442b2e0a010a808c88c48c61f4318048af92666708010ba487ffc2d0625a91669851243a220b110b8887a5c1402150105648c88c48c61f4315f28506c1436161b0b39875cc16e6154b048d895343fe609eb0a9582de43f4a0a310511823f42ca60b6705068710c2c3215050e8b8fb942c22091718a6826d275a70801048085c0416ba14dd14d14b34e100225a904248512442a6147119118f24c3e862fa50f4082c84124225531ca98506c29260ad31f114954e7e0a39538b398552c552a0b7890a9ca14c54a6265314098aa524ca7399519ca872e254a724530ae9872e42c961673056587c9248a733a31d4a8ee4a50a72f1316c98ce8c772616731ff18210c59253b938ae58506c102a14930fd28eca25b2708010ae98b24c2ce60beb0a0d8524c3e7a09a31ea6829c479262fa515f288a4e12421e809e49cdb8c76452c938ba487c2c12363fe30ee48594c12ba0a69158c4bc4e10021749110988a543b921df1053482fc42fe230191b09859cc14e63fe30f40825742d822d029b09c506c7e0a08930a4987b4c77f9221399d18e1542ca623e305518ff8c502716730ae58fc1445f93fe38ba487c2c2a96))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdb0453875ec551e368e9cd7c2764167929af9f578c6be5e5e2caf14974fabe3d261edf0a698a18c2f4e08670b4d8766c6a5e1eae9657c7a4c180a14370a6987a6410ce1d9b13c082d5a5e5f1e9304e782a3c29a628630bd38219c2d361d9b1a97c2f6c114e1d7b15474a4be10022fcf04918548c3f2e14f7041b858fc2efe1d1304868506c2c36167305b9829cc2a561e811c088ff3e286a15b497e7c7a4c709e14d3143185e9c3f4e08670b4d8266c3b360bdb045382bec2d4e1d7b154782c146e9e2ccf10c5875fc3dde09eb11848e23a599f0b37058b856bc16ae090d0bd787ebc395e308f1c474dd3e3cba170905a28551417fa17e291a7c506c1436161b0b39875cc16e60a7305358246c13d6152b1c088b49a4c9f0a730f8587fcc2a56224f8f408e0447d9615b50e90824c2709f1e5d0f4987c8c294608570e7b82ffc3efe1e3f0f3f850dc121a308f1c47877bc2e120b450e7d85a6c17b61e490478879ba6d1f1e030ad749a3e28362249050d4aa3e11e21e490b8485c1474022f570f424923e11e20bce9c47c731429c608929847c506c2c36167305b9829cc14d6152b1c088e61a661f1e930bdf8903c6c1e14d30bd385a6c3eb60bdb0e5882ac42ed227d69b07c79743d2615830bc18883a641f099b046d4883e646e0851046d8bf8410f1240f8edf879743d2614d3143185e9c10ce169b0ecd87d6c15b60bdb04538566c396216d10bb48792413e20a5f04a0874643e32083d0b3185a1275ef1cb10fad85a6c1536173b04a082c2415d124f78eba8203271ef09631f684a3de15ae172d0aeb483de295a26869fbbcfac43b361fdb0ea4823a43ed23377852e872547aef15c7042d87fea6aef28890a5c8dedc2f7129778bfd85e6c39b521778fb4872527cef1e930bdd871ec17f61ec7043382ae42f721c950e748559438ba14330a694a1de2bea0820983bc538c2b9920778f2e825d46d6e37b784de82cf24f6f1fff0f5a858ac125616730eb98582c2b56146b04f5882842a3a1ecd0b668538c121136b78f2e871d42dfa0974955bc5d243e162757046887722596f17df0e9687f7a496f28b717004e2de5f4a32c8945bc5e9c38ce169b042d82f6c2a76093b0f148794416e217a904ce82d225a6f0a9b0acd85a6c3b360bdb0563858ec169226e70b2e4d8de177217a90b4c87bc2546f087d0ea14c8de10a20ab0911bc2d244ee229d0961bc71b416921d49052e85f043d12082d0e3a4ff5e13820bc105dc4df5e121a3d8693ebc27043c913bd7854d8566c2d361d9b0fad858ec15621c510f144e75e1312300a94ebc7a4c2b3637030ecd874742c76086714e8882ac3c5132d78eb08298451362cd784008758453cd24d784498506c2ce60b4b04658fd5e3a0a084497abc21642cc537578f01893824eaf164b0aa58804256af08c30b928594a46af17490e1282ecc102935578a048538c10922f0b04494c55e3ee61e1a90abc200410c21e610f404d95e17b61fdb0a1d85a6c3b36085b0ee385e9c3d8e0ba717d34e15e10021749053987c2c7f2f36870f404be5e120e1d07058385a6c3b36179b0ee385e9c3d8e1da717d34965e121a179e9ccbc20042e923ea1059487a043fe21d889b4bc746c41f526978a278520c452d2a97842d87f1c594122978f2e874641632144f0f9c851b4512f16bb04dd856ec2d361d9b0bcd85e9c3d8e29d10ed38eb9a462f097d0a6c4f45e17e6080b0b3982dcc123617cb107d82052422f14c304218208a5c2f08011ff3854c43d221e81190bc29cc2ae617730b39875cc3ee616eb0e8d855ac41f635b09ff3c2fcc450e16730a218b42277cf1e5d0fcd8ab9c10b617030a8187f1c167925e78b5482ac273cf08d50b7a4a79e14c21e8098f3c29cc2ce60af29f73c548c164608449b73c58243b9126e784d4878a275cf251b052e4ab9e1536159b1b8185a6c3b3609a704338946c53a128e78482828143aad20e7840087fc417e21e811608829cc2bd2206699b3c29cc2ae616730eb98242c291633249cb3c2d2c11961d050fc24859e3ab21e809f33c20042cd6096b0ab5825cc16e61f730a6587d2c2ee61e810e8287fc43f09286785358929c40cf16730e388cc2a5f4f1e5d0a368597414ba251b19d3c540c2e060b3c9ed3cda9c38712da7840085d24180214c1056c828c411fa1f7d0ab4877326d4f08010b2c8cf842bba368b0f4048a9e121a0bde9e53c2124289217f111bd4929e2e920a6b0f35859cc3ae6090b0a458c89a6e4f1f731393c55ac2bb93b278b4187a0c384533278f2a876d2464f0a710f2a8adea5a4f3e87107d876d42b6a1623045e8861a424f1c950afd85fec2d36179b17f58736c156132278ee48caa42fe208489613c5814145d3427840087ffc3d221cc104608809e3dda144c9fe3c20043b6a15b51cc387954286a382099e3c20042e920be91da3859cc17e61c0b0485858ac2dd623f10a98876d42b6a1d210e6087a0458221773053487dcc171208490ab5875c43bca39870b2a8288c3afa36109da3c5d2414e61f0b05358246c3b9220fb1e2387fcc281622870eb987dcc5c8f092b0ef58991e3b6a15b505118c91e117a1d7d0aee4f11e1002174911f8854c42ea20a690f408730411821db51ec482e224f0f1e550f404ee1e7a2233110a118df7456c13d878a73870dc6b0f24e112c3cdc1c7d0d39878eda856d42caa2187841a857727d0f16030601857726d0f17510ee449a1e28ee1f1704978938413ad228785f98502c2ce61f73048d877ac7bf528878eba85032610f1e5d0e8c82c643a712f079282858aa6e0f0a6b0f35855ac2ce61d730fb982fcc2916177315b04941e29a639078ff68a81a520f148d0ecd87a1a420f24110e8d4f81e2ce60bf30a984d81e7b1a1f0a9303c5ea43f222ffa9503c227428b932078f4982a6c2b36169b0ecd8299c10ce2ba29403c5e64128130078ef6872747ff7168d0e164bfee3d8617a904a88523277f70941042c8561267f71df1042448fee4396093e9efdc83ec2c452dfb8ecd8219a6bf71e9314e8859743b36) (ReplayFast.packedGroup 6 0x84b32b05d586138a1dc50e575958629b2162104245e5863b8a0b36acb0c77143bcd69619048870ea92c3426104005c5862926089327308594cfcc31e330eb18c86410454e61856982a8cb5020822b330c7714175d4661848e85ccaf4c31ead0ad685f7ad4c31e930bd38259cbb81526194eb82c746e0542618a3882aa43a821448b630c736cc0414c618a4582a2c3ae61f730f3585c6cb0c33a490aee5a1863fda0a32a430c5d8c112570618b758506c292608930e51878cc14661f8304115de86392a75210afd885047d217ba18f4982fec10ce4ba1af6087252e7431d7b0b7d82c143a8943a18a698559439295da198d8857eadb431f0b0545859cc3ee616eb0a0d85c6c51720a22b4d0c574c3da62fb4b8d0c27ac144551a18a9982ccc11262009051157a867ce21e290f328e1c466ed56a18e1d858ec3c76169b0ecd85e6c2d76087b0be387eec85430ab936505f2862a96091b36205b286e0421e5ca650c286c292574a18e5882ac43da2280aa250c246cf1433d8d051156286177a68a1857e82cf291431e5d0f49822942d3275210f328259438ca1e290e1d858ec1276169b0ecd8216c2d76177b0ebd85f1c38ce28890b828534c167a1c630b425d4863cba1c951431857ec17f6169b0ecd855ec3b8e09bb0e9c8a224297216d9059e85c14ec4315bd0b42558863cba1c3b051d858ec2d36099b0ecd85aec3cf60afb0ebd85f1c3a720b0504cc85ae43a8a0b3d04fe87be2f0431e5d04dd85f1c461548219685852e2e04316991abb5408613da1c5cb010c72c4646e7fc18f6882502bf831e6504e88725452ee1cb0abe0c7c2c151616730fb98506c2e361493044985a8cdb8163c1840a8224c2a661464aee0c7acc29a56dc185b18594a9b8374410452957063b362700b2e0c7a4c17b61fdb0b4d8766c2e7617a705fd82ba4392a171d2f60c5a9429a56ec1845285a642f7176c18b758506c2c460ad30a495eb063fc21ee104a05ab062dd61622a560c219ce58320ab14e854b063d320940b160c2a6c2b36169b0ecd857ec53a274c185d487252a98316230a498224c3c663b28ac60c74ec2f5168c18f4982ea43d4a50c19a8d85172c1831e9305d68a75c12820b7105a4888dc17b636a10ff685a6c3a3a36fab5a0c536c2c762a3ab9a0c566c3fb60941047887922fa831c950e528534ada8371412aa05350613420aa10efc5550629267701050d8588cb2831d730ae982f2c102971418ba485d9412d214933b808706c1436162304b9875cc388609f30ff985e443c616a418e5882ac43da209d113f55890639620ab105508270412816c418b299310611863e10ba20c22942d322780b220c5944156144418e6d8f82c2cb95841840a8ad5c3af1484185d6871b410da0b9d3700501063a920b49058488902df031e930fb4855943a920bdb0fed85a6c3b3617a70f639ce0629a615ed0a2e58e0614a6159705bb8862c38fe09eb2240875cc12c21e553cc0c24ac3b69598184268744c2caa3ff0b8c0c2d8c2e8632190e895060613d677010eb982d8c48354e81937792c042ca616a314508744cb503157d0aee5aa06112614930f19855f44d961f3d37805f2061002141b050d8586c2ce61d7305b98993a890308010b75827ac3bd616730eb987dcc14e61f0b04958502c449d6f018b298f2442bb977018b75827ac2ce61d73048d8286c5fe21652a580c246c3a3616730eb9858ac2ae62ceeae80c5bac13d616730eb9829cc12562ceea280c29cc2ee616730fb9858ac2dd6156b0f5a8588c117a15dcaf00c7b6411716e0184d9851cc2c2a15150b8a822543f660a9d19878d3bc57fe0bdf040087a4c65e23bff054a85a543d2a1595055b87e3c29be1edf0b808257c29a61e030fd38219c4f6e099b0ecd8f7bc285d3bff8f01887fa57ff1e9306028ac24286e1cd70aab87f5c29a61fa719f78219a43ff1ed70b27820043d262abf05008580412c2227f147f8573c13be17ff1c3f8534a51ff3e7f0bd387e9c2d36099b0b5d87cec46fe0acf0e6f8e1fa46ff241f138f87314610e29bf1c3f82d4416de170905744f9fe3d2614d3054182dfc5fbe271f0e628c77a44ff1e2305ff87dfc4e3e1cc519af4e1fe3f4e086704cd8766c3e76159b04a082c2415d20b510ae882efc537e16830f418294c770e172e94dfc907c4e3e15e50e62824c46d3e1ff315d88ff1a557f1ed7048682c5c10021e930fdb8acfc3c4609230a918573c13be17ff0e898534c427e141a959fc20043d26323f054182b3c39be0bff10c58534c2dd6213f8433859cc3b360a730acd87a04547f142104a04c8fe483e271f0af28731466be23df15ef8bf7c4fbe1d8f1bab8723a5fbf0a9f1bab87cba4fbf1e93152f8534a57bf17ef1bab870ba47bf1e9318ef8534c2f4e169b0b5d8c21c59bd31df8f2e87a4c3d861d830bc182f74287a09ef0b6c87be474be167a966fc79743d261ec30a6985e9c54be169b0fee828f416de16bb0a1385b645bb5335f8f2e87a4c3d861f230a5185f74387a1def157085c24295e0b450b6c873ec74bf169b11ed4a97e100217a70fd38219c28ce169b04cd8766c2f36087b0f9d8566c3f7609410a1082c243d020ae9053982d442ba21673055c82fcc2dd61e310b1182a443f0608789b4fc7a4c3cfe1e5f053f8253c2a3e17af1343853bc29a617090fd38219c13361d9b0f9d8e7bc5c55271f8f498a7bc3cfe1e5f053f8253c2a3e14d311a787e9c10ce388f04498266c3b3614ef0ab187cec15f6159b0b8487d14128216a105744907e3d261f7f05bf8557c163e1d4f0a698dd5c3f4e08670a978cfbe13361d9b1ef7c7cec2b36094112f7c2c2473df15d105744a7be611e08930a4987d8c3d4615dd1377c29ac2ad616730fb9858ac2ee62cef9c088ff1a69df1e5d0f49826043b020b810aa08c1bc15061d830bc18765c2eee1ccf054f8537c2ffe0b7f053f828fc3fae1e03048683014611e388f1bab827bc3e5e17090537823c43c920bdb0b4d859ec2db21ef89837c7a4c535e1e030f1f8534c50c617a7043385a6c3b36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f13fc49d0243c521c3b051d858ec2d36099b0ecd82f6c2d76168705638231c2b361d493b4482594610e09410a4482274d6116849848d8746c2ce61d730b75879ac6b617f898f2e9aa243c521c3b051d858ec1276169b04cd8766c10b60bdb0afd85a1c158e0b5b0f3d8566c38ce1d490e4a9da2493120b190b8c87e043ba216f8a4c4c79743d261ec304a0935043b0616a50a6982accd61176898e4782ecc4d8209410be785224be116a89b7848723c176643710ecd87a1c3d8e60890ea482f6c2d36157b0e7d82a9c160a50890b8e82c746e9e7f08a844c7b0cd61160898b8487c24fe1317cf2f84df8242a5d6f09b98490dc43b361e870f63876fc3d864b093584da02428b94b098b8e9ee82e6131e5d058c85c64176671090ea49782417b61fdb04f685a6c3b36167b0f6385be429d2145cb884c5c243e121e8f0ea79f826469e388eaf04c7b0c3a9229070fed5d82616920bdb0bed87f6c2d36099b0ecd870ec130e17a70bc382fec3d0e1ec70f1491024e8131ce937c0879943e5d44098f6187254e012680984f68523290131cc504495c0263d26145d0b8e82c743d1a154d0419876fc29a577f18f2e87a4c3d860bc90ef687dc416920bdb0bed87f6c1076169b04cd8766c2f360a9b0ead859ec130e17a70e9d8501c2f0e14a70f4387b1c2b7616270b2e973c4a9e2093d0ec185e0c17ba143d0f978720cc5e24af18afc87be42d421dd0b178c50545ff65e0104a0573c63cba1e930b918228c2a9954f18f61923c43d1a68c10bd485544291948f18f2e85534129a147d27b885ea43b821ef505ea53dc63d2608330a528798acee315dd0ba18288af6e309590aee56dc63ffa14b9045c87a64a6e309a104a058dc6fa623eb0a1b8c566c3fb61d4905a482c2456417571bfd88594aaae32ca10a5c595c6138209f104f687542b2e3087b0a3d85a6c13361c3b0bed877ec3c5221770ea45b9c62d521da905a48597447a21fdaa338c7a4c3ca61fed10cd5a9c6c4821d48a538c5da43c5172718b549ab42a4e31cb105588c8dc38a22f00ae38c7a4cec6222313e585d1c63d261f5b0e6d85a6c2f361c3b0bd385fec87421e28a838c5a6c3eb66240a038c962c38b97fb18e218588abf63381b0ea487aa4c48257b18f498736c7a62179b0e198fdc2d7630a9b0e1d8bc02e7631e5d0fad8536c2d361d9b054d8771c137608b90a5c826643d320b3d05ec82502d363159b04dd822e429721ed92960506c6155a172d048757ac62a7e0a0f0ed7873c410da381ab358c22943b5d46b18fb199d82f563160d049f56ac6dfa20a22b558c248c2a461f1305d98ded2c5630bb33b808588af9635fc10e4a8849c2ff61ed10bcd96b42c9630ac710a0950c2f16308c724589a2c613361e9aa458c7d1c118e169b04cd87d6c14766a40af98c79743d8616150fd98b8043f4e763104cd82c642e32163d0f3d85c9c5575633184b18724a866308b5053a5f4c63b3609bb18435b4c63d2609650459852cc3df20a5d1048859eab2631e930e3287b8c974171318e0785eb43c1d6131b71887f7a82630a03040185772bc6348e10e1b5b8c6f4c217ad0fdf5d8c62f4e08670e3385a6c3b36085b0fad8566c12766a40a918c5aec610d62318f2e87654172a1f9f0f2f85eb45535743184cd8599aa8630ac704e385a6c2f361c3b0e6d9a90290631cd504f682fd2a0630ac70b2e580c63d4a6860a018c536cd6820a5105585bf4697a21653048d8746c2ce61d730a0d879acb5020892a5e8c5d0c3c6615dd2c688224a87a3154b048d8594c11861fa50bbc5d74613320b3caae8c73642ec61732a2e8c5d24283616730af98592c2a960a6b048d8526c2bba16530fd28758c2e661cb912a68a62c2ad214d0ad68c736c39616ad184d491104156172d1850d875cc17160bcb24685f346297208b90ae08da0299a31e5d0f6182cf439061dc70b4d8509ab1a322f105355a346175a201aa468c5d243ffe0a250a6485b242fd22356afa8c5d243ffe151d0e34875a410296751b5a8824228ea316a304265ed463cba0b191d255ad462e92086912c25cd46100217490fff870942dca0b650b2985c943da61dd30ae99a68449ae5891058b855d43b926391312882124aca20c012dc887344af224190ab28c20042e9215910f40879c4114215690ee682a34f0a16251840085d243cd260510ac887a0414121df10546879c4f0a31f8d3828826d42c1a14d4b828c7ffc73ce150cb028c20043ffe0c012dc8851242a12390b2bc8c7234289a1d550f2a85432b72308010fff823042d8216f5150558e46100217490fff9ba4418020b410ea087d0439a216f50a2685434391a156120c8879a42d9a1508a0c8c7ffc16d215cd0f0e5ba4610021e810510820042e921fff0a80870842aea1dc90ac882da43c3a15cd0e46992443ce2158d136485bd42a1964918bc4851342d6a14e0ac48c20042e921fff0f0682434b62215010600877242f2238570faa828c47f120a210f3898782b62308010ba49d044a2225d110f408744416220a30ae88c20042e920a010ee4829a43cd20a310e60823045b1a144d260885422a22308010ba49e84414020b410b3087d043b92144d0a84879a498217a11840085d243ffe1e810faa82384159215890a8e87424289a4c118e4685b32e82308010ba49ff843a220b11050082b2414621f551d458238462461788bff0c20042e921dc90f4096784109263e10e4682a343b9a15690518873041182144cb1f0c20043ffe15cd0f0e82da4286245e10fc685b04171945e18baa825c43d8159e1840087ffc16821c310fa09878616d2144d0f0e872342b996ee18b858a6a43ee6157d0f0d8224a8dc315750ac882bd2b5c31fff0bba87bb295c3090b0e8585c2c2ce61d730fb9829ac13d61e1b3f308224aa9c374a1046d8e3c4133617ed05289630291c308010ba487ac413621788a070c741428897f61848585c2c2ce61f7333b08786c90c1676185358246cb0c17b618bb193182b6c325e10ee45ad8610021f7d0bc28577414d6166b0b39825cc1216) (ReplayFast.packedGroup 6 0x1cb905bc851943e9246e0a7fcc2054cff21575057a59fe62e9215290ac85efe6720a5ab0adfcd0de48ef2099328d0977e4c7f315dd37e89e28414d55df98400881d4b1f21f3d0a498506c38360a1b0b0d859cc12e61d7305b9829cc2c161f8b0a15872ac2b5616cb05e5827ac2a5626c9166b87234144620a10f5a874cc3c661e210f1a85364139a64f9126b99d42c9f324d7227cc5d24cef20908ac7cc20042c4616eb04f5859cc3ae6142b04958286c3d6a08930f1082d8c3c6967798fa487c928ef316533b60859cc14d667610aee8524c401228a0a1bcc246c3a3616730eb985bac28361e6b150c8588a8af31e930af2877942eca1ce50b6287314158a47b90aab8795c286e1fd705ab85d5c10da1cf11b2082d243b360bdb0bed858ec16760bfb0f4387b1c10ce169b04cd8261c280e17870a5397ee429a616650e4a852947d621e290b8e94222bf7315ed0e52888dc392a0a652a78878a28f7308012a9c8588c2dd61eeb04f5859cc12e61d730af98582c3e16098b0fc58592c2a96142b0595872ac2b56146b053587a2c1156086b0eb585fac12560a1b0e469126418021d410fa082d042e821eb50e5c9ece42bba1cd90f5e82a8cf942161333b0929a410da7f390aba878d439ea09cd15a8857c4c17322c113b887522fe7317490fff91ce43b920aa90e76855d439e947398b0e878d2f67317490fff82574106a177d162a854243a261cd104d185b4c13260aa92db0554e610021f832d1c87d04117a44990b15878ac1256167304b9875cc14d6091b0415827ac2bba14d505118710cd0d15a39adec8510c38864039241c8288c2dd61eeb04f5859cc12e61d73048d85fac1436165304d18758c3a2548398ebe85d0c3d6a2f070b29500e6d09215dd0b29829ac2ce616eb05f58506c14467bd984d193962b7b365d92acc5af669bb215dd0b35879ac12e61d73040d8746c39c67c58a6ecc210c3e7a3bfd0e895976610022b513b2c8257410861f3d38ac912643d6a0c0135ac8594c2a360b1b04b982dcc3be6084b0ea5873ac12961cd90a61872e438f21579167682d443f521cb10fad8236c29b61cdb0b4d8266c3b36179b0e1d82eec28f609bb04e3878a4610e1ded0e288597410da170f055c82a9410f16b598f198230c3a661d1325348506c10da16731160850ac395615ab0ecd878d4391a1fdb04e6857c43a9171598b15854ac2ce60b73048d8586c2ca64e598f198744aecb35c590f5a858ac2a56167305b9829ac1236161b0aee855f42e867c599d948744ab8b308010f10875f42bba0a6b0b35879ac2ce609730eb985dac3be6084b0ea5873ac3c961cd926cc872e42af22ced05a887ea439621f5b0e6d85a6c2f361c3b04e3878a43bda165d36ccc21b42c1d4d998a618264c1485559984008288c2dd61eeb04f5859cc12e61d730a15829ac123617eb04958286c89321eb5060092a642bba177d2d4cc744c15a609a2a54cc257410861f3d0f1a8594c16c61d12ae4cc72fc149e08bf0b17876bcd4d21f6ea24cc20042e921fff0e6282b14bad21673053987c2c13160b2b0e55856ac28d60a6b05b587fac12361e810e46850843c420a210e10858843d6a0855300c8288c3dd609eb04b9875cc1416082b04358226c14361571360c8257438aa08bd0e5e8744cd4321653330cc73b41266311505b487722d43317490fff8264c17a61ce30576888843e92151cb60cc5d243ffe15dd0a6a853f42c261d630fb18594c38860bd30a7696d82c0330b432ff489d5c94d15fe98ba4821b4b9d21e7d04ae87d0c2afa17430b29855d483221dc926f482b4c38861d130a6a8863438354de98b1187bac12e6082b04558535429da0af505488cb442f7e7ee90e7882ebafdd30b49041d85e6c2b7630872b74c797416920bdb0bed85a6c13360a9b0ee38516c12820b3d0fcc82082b9d31fff0aee87154117a1cbd0b1187bac13d609730eb9821ac11360a1b0e89878cc2ca61ce305e98888416da0aed050e824a428ba0ac70f6385a6c3b361c3b04dd878a4610e4370aeb4c200415e61fcb0b7582fac28361f610b118288c3c421eb5045e85354388609a30e89878cc2afa68490b295d9a610623d0933e482ecce75216c525345a9a638ca7fa8a534c57dc111e170f04fb9df2438ca7fa90efb5b1a63b6a32470ada5d1a610021db537d4873047c0e0a6aac34c5774d0d317430b29521a63b6a15b50a6a875f470121fcabfd4c22942d327520b7d4c20043b6a15b51310873042bba15310ebe8502c5fba0a22b9d4d40a412c26da90b3987c2c7d9665a8b6d4c58ac2dd676c1131096ac2cb530a6b3b54876d41256152b0eb982dcc13d6161b05118224c29261e330abe99d82ed530801103a873042bba15310ff98502c3ae61f730495877ac2b6a1d7d0511572a61002174905f482d84a85244810b118288c865276290b39829cc3d960a6b048d8ed1c3d021f493994822f45eaa15dd0ada85d0c125616530a3296502e65308011784824844f114329ac94876d42b6a08bd0ebe8bd54c4522e170b3987f2c29a959298b15824ac2a5616730eb982dcc14e63b470ff982c2c732e1530bb14c5d243de60bf30485858ac2a6214490eda82ca43eea1790b114c200414e60a6b0f40857743fe208bd13c4550a6701a1db50b15824ac2ce61d731da387fcc7d415029be409120429261623051182b4c3e7a6fd0bbe4c5b14398a0bf6b3e4c79743d26086d3bf8993243a7a1f230a51852bc17667ac90f1490dc43cca1d9b0f639872414ba145d04f6978242e121f092a64877bac39308e9058e875243efe0bdb11a785a6c711e1cfb05a2877baf5931c3b0b1d85a6c3b360bdb0acd87524169214f11360825043bde14892a64df8243efd64c9bf24923242d9e6370ac64c7514da6217e2a464d032486e21d9b0edf8fac281931e930f148b4dc38760a3b0b1d824ec2d36099b0ecd8216c17b60ac70f3d8719c3a920b490b2e8297429e215ed04a09da2413420aa138a48534c12ca0ab326a05c5263cba1e930ec185e0c13f17e498f619d82439e2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb73048d820ac135609eb0a958288c2e861d7d0b2987ad4388609d3056987e3429a956b5a86a8264cc7f146b58f499ef543c4a09250a9287494102e0b8f040f85a7c3d3e0b9f0e4a82ecc2bf61dfb05fd85a6c13361d9b0e7d8771c28f609bb2a9a9bcd412ba7e34b79ad4354132663f9319a940942c4656d51c08827acee0a1d730f5193282c66b1f8320a28510c2c3e087932ea8594411ad55358f2e85b14398a6fd50ffb855bc2d5e0b3d17158776411121544bf1ac79743cfa0b3d37ea8be94f7f209933b60859cc3e1658350fc18710c15a6161f0a498586c10f20b730b28854ac11ae3ecb1c089d1a4a05158358b1198ac413d61d73050d8224c2efa2b0b1c089dc12dfab16c50e6287fdc2ade16af1b058b8aaf7ab0b17052f90352d7ab08010539879cc2ae617732280859cc12e61d730fb98788428365ed4b2eace04428c209610f39855cc2ee645013e40825cc3ae61f732f6ac70ac3a36156b254c85772adab22870b118d4742dd616730f85829acfeaa15dd0b2a9671285ab1f8329b294394131a7564a66ac29cc2ae64bc50b39875cc2afa17430a0d8746cf8b170d58e218594aa1ab437923bc583563a361652a06ac56fceea97f5584008fb2c89021cc10a985dd56100255c505d9916943f0668e5212a8246c3a3616730eb9858ac3d56176b0b7582fac283615730555879ac14467a550aee90de4117a1f3d0e6287ad43a261e213812878cc3d024dd905a096604157d7a5584ae875f42afa1d1305698268ca78a0a42a12adec5412ba55953e4a820049b2a1d7d05be855f42e86165305698744c2836161b0b3982dcc14e60b4b0465854ac70221d050f5a8555c286e1fd705ab8755c3e827fa90f408269438ca0a210b2285d5a9b2b4bc51c0887b5aab2b083104009f2548bca08e30e629efe4ed822fa504499dc14132616730b0d9dc04169608cb05b98288c3a0a152b0ebe82df4388a1eb5051087d043d017c958fa18288c2dd61eeb04f5859cc12e61d730b258552c3ed617eb050d872e4ee2a0ad304d18290cf94208fd29e25dc563a2614930fbe85d943af17b15840091454910a0a230b75827ac2ce61d730a15829ac143615dd045e87ad43c424a98a28ac20042e921fff055f960542caa08430a2187cf42ca671590f1982ccc11861eb50e898788428361c1b050d859cc12e61d730539826ac10d60bcb0f4082d04289a1eed0e94872a4cbca0814ac0ac20042bba0a6b0b35879ac2ad6167304b9875cc3ee6162b0f558562c3a961dab0e758522c3c96177313648e04483ca1cb50f1087a04168251e537e88f534cbcb1cc522f2c793c3b7e17bf0f1782ebcd4d208eea8f2c2b4c13a6144ca0f2c20043d6a08550fa0851543d0214210e10828842c427ce50b29878cc3a661dcd0f6b8ad44f7497ce584c99db04397217650abc8530aa9cb15570a1b87f5c16ae48a10eab5a396828a53653ab282afaa1cb776524428288c2b6a1eeb04f585df4890977658ebe855f42e8615b50b29854ac15a60b730b0d8744aa6cb091b0e8d859cc3ae6162b0b75879ac4c8d7565b0b2856d42c56152b2442859cc16e60a6b0b0d9f4942bb96165840095994386a1d7d244292f144f0e1db4ab32c20042bba0a6b0b35879ac2ad6167304b9875cc3ee60bf30b1585bac2836158b0a4585dcc3b6a3fc705118215428aa1e550f40850842e421d213ad28ad44af4a6fd10b629ee92af4b09933b6087314d7b17ba58ba49bf442ca615e50bb2873142c661d3305b48772412527b511c655d696d50215e5049887b5a8b4b50250b1185bac3dd609eb0b39825cc3ae61f0b04c582cac3956146b053582dac1236149b0455826ac10d61d6b044d824ac143664a50eda9d294b38a5dc519f85d2967d966fa9224059296df8a26c92b928783c14fe1e7f04a78275cee0a1cc50a7785ebcde4b74410452957047e8157258400938943d6a1e550b2a87a042bba1c21051085884ea4a7d258ba1855f42ca616a30e895d4962e921fff0a7e8758c3ec616533158878742d4615e50bb28739417a60b690476877229c4b08010ba487ffc396a1e210f4087504168217412412857743afa08350bbe855d4151a08930e7a85e348ea217650f768594c3e924660a412c7a8c3d797025846682a32a04b0a730ab9859cc3ae616eb23e25bf16702209610ab9912043ae647c59b4b8588af78b17490a5482ca428994bc58539906142ae553c58e21851543d6a483924425771610022b0b1a8e870d44f0d55c584c69d9a4de0a69452ce2c20042e921fff05d98588c5616351d0b7587bac13d6167304b9875cc14e615f30b0587c2c1316164b0aa5872ac2b56146b053587fac14161e8b043585fac1136092b050d87234a68a15dd0e5e8715412aa20750e8987a042bca17650e7285b14398a17210e90850d42ae26a19330c8738aa68b08010e1a85df43d0208930e6085b042bca17650e7285b14398a1cb93d9c5a5163f064e8505d990514ec8a1ed6a0a2c210c117a1f3d0eda9c56491097645840085d242bba0a6b0b35879ac2ce609730eb985a2c2c5616eb05f58506c2b16148b0e8d876d42b6a0a23042a9861413260ad30e218274c2ba676c10e89921a42bca17650b6287314398216c105549af643b921ccd056687ea456a20b6905a8872c43eb608db0b4d8266c38761c870f14877b438a21c0d0e5f822fcbd616185bdec8594a830b16730eb985bac3a365f04a742c2574f90a15c30ba1855f43afa15b50b15854ac2ce60b73048d8586cf8b17c85a442856d42efa0bb3051187bac13d6448584b9875cc2fd60a1b2d4c522162c56092b0b39875cc123609eb2f82c83ec14456f05a2bc9dc129e0b1d410f405dc1610020bb32dfc825745f4a7bf904c99a684ed8216730b258552c3d960b2b2702875f42afa08930e0d8286c2c3609730eb982dcc105609eb0a958588c3d6a1c430fa0853529c0b0801051187bac13d615eb04b9875cc16e609f30415822ac12560a1b0be58224c2926177d0fbe8238c15a616d30f5a87d0429aa1e810e1093fe42e92) (ReplayFast.packedGroup 6 0xbdb0bed85a6c13360a9b0abd873ec130e14470ee385e9c3ef60b450fa282cf429a60b050f99858b4125a168d0ed08298c39e23bfab8ced90344d81519da9b8822e2c33b1c1335269f2743ec627dd0fd98b80438da0bad0fd38219c39de099b0ecd82bec2d4e159b0ebd9e872f93b1e930fff85774ad6a0a6b0b35857942ce6097305f985bac10361623051187e0c3c6616530e718734c38861f4d248e85cfc28de16ef3a2085a643b36163b045d871ec10ce14790a6982a442ca215510f9982f5c3c521e310b8482d4415d1491d8fd98b80438da1fa704338266c3b360afb0b538566c3af67a1d230edd104395d7a1db10e96876160a73a11ba785764496e0940b10edf07411122e2abe0ec7d142bb27340b60ec79743d261fff0e9e85c8c29460b53042b877fcd81a6a4d0ef7937b438da0bad043682e743c7e1f7f22d282d8c3f0668e50b29879bc70221c430a1b872fc2ca254ed05588c83c3ef54dedacf687d8c3efe1c890ea48d92c168959ed8aee829ac2ce61e6f0b758d9042c460a230ecd87e0c3c66163b0e3d8594c38861cbf0b4c953b428f2177b0fbd855442d36099b0f1482a6c2fb64040ba76c5efc89d954ed8b4c822942d0944ed8fff9a9b4fada7f6d0b738233c38da0a6d206a8513afedb1fff04df87a4c38da0bad053696c34d49a176f0fef82d8c2ca615af0e69822949f9a7440beb6c7ffc152e174f047f871b4175a086d041f825fc10fe0b630fb18594c2bba086f053589bbc2ce61dd70b758588c38860b3f3a20859442e1a25cab536c7a4c3ffe446d0f36825b42e9e08ff0a2e87b1c3b366a4d05778d90410dd446dafd6941b4d49a1e8eb436c534c2f4e169b2918541b62d1e30871e20852944df55fad8f2e87ffc3826622d0f4b9b034d49a16ef2d568752417b61fdb041d85a6c3b36179b054d870ec39f61dc70bd382fec2b7646ad38d6879f4a51949ad8b619a982e35b1e5d0fff9ccb43c52146f053282d143e8a1c950f8287764904146ad8fff952b4287d5aad8fff85c243912157f0fb1851bc6c821d9b0b1d82fec10ce732d0f14552b610021d4905ed85f6c3fb6169b04cd8766c15361c3b0abd873ec3b8e17a70a2d82fecd45a1e29399693434f25a1e8105b88a8fae65b1e930fff8577414d616730a3785bac294a0a230e4a878cc2cca6bf4bc96c20043cba1fff0f3e855f42efa4d0d059e922143d6a660d0f408215417ae142117f58250417320820b516c2994168a1c95045282c12c45b4a4d0aee829ac2cd6167304b985bac103616230511878cc8f9a6a4d33e687a4cb61a16530e69856bc114a364127e6c766c17f608671c5559f368d6a176ea3e6c7a4c899a1d4905ed85f6c3fb6169b04cd8766c3876157b0e7d87d1c2f4e09670fbd82fec3d8e6a4d0e7187d34b99a16530e698534c9d9a17053d26872ba9d9b46cd0b32878a42e3a67f4a366c7a4c179242cd0a6985994168a1c950a5282c12859b1e930f298e41ab99b1e930b298734c388614d33f4691d32899b654d35268594c39a61c4329a69dd343876163b0b4d8766c2d7617c720a65dd368e9a170904449e0328e9b1caf0fb785dc43a1a08a51fbb878a2a69b159b0ecd858ecf89a1caf0fb785dc43a1a3b710f145953616920bdb041d85a6c2f360a9b0ee3856ecd49a414d8f2e97234167a28890581822e43bb209a11403872baf49b08a50b4c82a12d49b1cc521ba529363cfa08e331265493617320940b126d6c34a899424dbbc689b02f89b1e930b1d82fec10ce718d0a69551363cba1f630eb18594c39a6788d3b4698134cd1a1d48b026d4e348f1a1cef044485c249f1b09413bc6c2f0416e22f713c1051e36881a14890b1d825043b36738d85e09e082a71b1e93054d8566c2d361d9b0afd82b1c2c7608670a699c63439de1d1d0f8489b9c28b9718d8b84859943c521ea90e4a5fa362cca0b450e4a822141609768d8f2e82d24cd1b0bdb041d85a6c2f360a9b0ee3856eca51b5c8d059e58a36158a7374a146c74742a6a092cae46c220c297208b905cc87664128215d90e575e2363d26176f0fef872243a920bdb0b4d873ec140e14470bd38534c3a3a1665049687d143b421f34ad86c52d48d696b0d8ecd8566cc481730d9650822e2a61b1e9305fd87b1c10ce1c951018851729a1b08010abe85df4910a1eb50fa0856d2b21b1f5b39d885a6c3b8e2ca0a886c2d24c21b440d0ea45043629860a22bf06c78a43d120b710aed9a2c41281560d9c089d1a2cc1b1fff0f4b850fc702215b4b506c5aa43e614a0d8f2e82f6c2876169b042d8771c174e6a74b606c5dcc978a1f730abe89c9ac81b1709307a51036291270f4bc06d83d41281580d8f4992bd43a1a7df504a082c2429121e2904d487aa428ba1c952bfac5acc113967f58f4982d0c3c661eb335facac442ca54bf58a1d927d410b6150305d382a4afbeb1e9305a48752429e20b710f1487da411d21c950a2e9a7d638661c1ca4fac797417b6143b0b4d8216c3b8e0ba7059e85c0c152576f5848d8746c2ce61d730b75879acb5020a22a57acd95cece972f58f868e702a5eb0b0d322058bd62b4e46750a8182a4ab9eb17a704338719c2d361d9b042d82f6c2b36093b05a487524e1eb09410f84983d616e21e28a07ac269c3b4e0ba70b4d85e6c10b60a9b0ee3856ec287609412ab882f041691737590ab870e2a6eb1c3b19b98d24286eb08e32b5a5f5d629e209d50f4c82d2410422f030bed595d61536159b0b4d8766c17b6163b38bac2d243a921f710f84878a2fceb1e910a7a579d63ec60b63286a539d629120940bb3ac2d2453a209a91f58519d63cba17c70ad39a9d6167a0a930ade8724aa4eb169b0ee3589d613da1cd50b2e82b1c2d8e169b04cd87c1c390e3294a23ac735429e21c750ad08250290eb16450bb287112a0eb1447303ac5a6c17b540758f2e955c459421c7d0b4953ed616c20be905c455ed610c61c931bc88769c3e061d990bcd94ed2e76b14c50fc254ed62b7614b8b1dac8f4428b943b58a0d8706c1436161b0b39825cc3ae6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d6b0b1c79743bba546335518568c3fda6663209e8724accc755a31488828cc640e0a670b338799c2d36099b0ecd870ec154e17db2dee9368c169154638f498794cd27a1cb30a598725417f61ffb0ecd8216c3fb615c705a4826a428b94fa384dd85f1cdb4557a38afd82fec2d361d9b0ee39768ad7470a9b0fcd85a6c10b616bb21d1c7f1c9e457da38be9851e2bb4709bb36d1c569c9e454da38ea491034282555a384d382e9c2d36085b054d82a9c287609410ea48522411121412bf51c79743d2614d3355185e9c10ce1ddd0b4d8766c114e38f6b551c7a4c29a617a70fd38219c2d36099b0ecd82f6c2d4e159b1360919d43a924e750a095628e169268a385ed820ec2876169b0bcd8216c3b8e15bb05d393c8e3cba2ca1203a82a4c11720bfd059e56c8e3ffe500305a482f6c2fb61fdb041d85a6c13361d9b0bcd82a6c17761f470ee385e9c3a76147b04938599c17f61ec70add87254134a482304f287314f44616ef2c11851baf44763bd050687314f84642230af79608c2cdd42238b279b08af847096f2c1182abad84754230eb79608c3d5d54238fdb82ebcd04667cd2c11c719485416823ba819b2829047164f0fff95f0c137d60238f2e87a4c3d86087905dc850cc546d77c38e7c82ae2af8763bd05069830c3ff20c0539419ba0c83060b7524619570c2f5275c334e1871443ead75c38e2882d9aab871e930ff68534c12ca0ab92dc15a70e2f52145d298682a44143a1cd323618524c39460a330f2e856e43c86268aa361c7ffc28361c1b050d859cc12e61d730595822ac10d609eb2c6187f0cdfa215750e7a82bd42aaa16ecac61c510c17864682a461c50bc29ae27010f575830e38be7d4304918714c3f2e14f70ac99aac429261f830e0d825cc2d966d830bd487144106e1f252a415f50e3c3e6d42aea1c991c2c456d438adf87a4cac861fed0a69858cc12ca1cb3286a825743f6e443d29de96c34112676c1050d859cc3ae66982ab21c7a4c2f52145d298682a442d661cd329de8257440ea50d53830859cc28560b2b2bc1824fc3a1a09f504a882274146609410fa68728c284214930b0d82dcc3c6a0bdf0a9587ad2af0708010ba48510c95064382adc1c79743d861fed0ed49b60c546e0bb8a1c1c588c39ea3bed0f755b60e3d261fed0ed48534c10f20965055c5e60e70226c68acc1c7434127d6983a601829ac123609eb1bf08279a83071e93045795a0c106d6e838f4985cbc2fae568384b28714479f5468385358246c293622c50aee52a0e3e221574b941df20c2f521c510aa885b5af9071e930ff685fb429a609650b175520e28360a1b0b39875cc3e160bcb1f6582052e1071fff0ffc83014165e6a4105eb57c0e3ffe67030b9f878347f360bd6b381c5544103a17a8bd81c766c96055b03a35a82f7ad6070c050f6b52c0e29b61c7b05fd87cc417721cf90e4a5740e1446743d1e8185baaea071e9305a482f6c2fb61fdb0b4d8266c3b360a9b052d82eec3e8e17a70e9d82fec3d8e0ab90e4a8259439f208f90a6987fb4859a17a90f28825042a6a148905d05700ebea21dccb601dde3413e14c03a77e82f7c3a1a093f39fe82a94c0061d9b0fed82d24a007177105d75800e3d260bfb04338534c2c66530d0e4a877b42cca0abf047787314a77a1c4331585cff63cba1cd30f5287fb4a77a1cc5047782ebc2ee2364105a48766c17b6083b059d85a6c2f3617a9054d8771c2b767cd1377ec220c67e54efdaebe878a43876163b049d85a6c3b36085b05ed857ec38ce0b4905ef87434127e78fd0e6994ef4398a08ef1b2082ebaf1fb1e930a69858cceefa1c95215e8506c143616730eb98246c13d67570bbbec25945ae61e2f047792024398a0a1b2b5a875cc3e8671a0b1bec7314cf9a36410ad7575f63f520bdf0f86874343dae093f33de85054af7a767d0ecd8566c3db61fdb21b8941f41692404104c0827c2ecfb17490f498219c3ace5fbd0a6982db4393a16330f5982d0c144616eb0f75859cc12e61f0b05958246c11561dc90aba8594c13221c43057a541f62b361fdb04a09ce3416915fbd8f4987b1c10ce35d10a2e55ef6394a0baeb3dedecf439a653bd0e62823bc9e7a0a65159854ef6f7f256b4b1dec7a4c17b61fdb1b5085a6c3b3616b30bd39cb02cb7b1ec30ead859ec3df60b270ee887594158609f8b0dedaaf43b36530d04d4877b4169217db0a1d8266c10b614a705d398cc2d57b1fdb0e538569c169277dd0e4950af6901274bd1b2087214f042176eba5ed92f4849a15aeb25ed2024395d44bda05e8766c3fb61d490fb4823a4392a3d770a2e502f617f61ec70e4a873a428b94f3d8acd87f6c3a9240410b84872baf67b3fd1229e8766c3fb643710ea487da4392a1dfb0ffd8266c10b61d470ae38707428b9453d8f4982fec10ce43a0b49ed19d4941a1d9b05a4826a4a619413d84d38569c174e169b0ecd8216c15361c3b0fa387b1c28760b490ea4826a4a47b440d1503588f61446488525e291204d87b38111993530f613421e88ba1ec288c2e663f7b0b75510f62ac617c53b7a876fcafb9483d8ea482f6c2d361c3b04c38511c3c52168d058e858b2efbb1f7104b155f76e9da16150a8a9b07497b95bdd85a49c6743a914bdd8f4987ffcd81a78dd04b6855b4152e174f047f9f5b4d49a0aef28ee87d8c12fe1c890ea4941d42c5951dd8aee95ad414d615e50b398df2c10de0bf30b758d9042c460a230ecd87e0c3c661c7b0b298710c167e16990b868743428f21dd7041f82a4470221530bc6ec79743ffe775d058c87c64119e2e010fd39a93413361e8f057d87512eebb619d20ae871cc3f662e010bd387e9c10ce1c670b4d8266c3b36085b05ed82bec2d4e159b0ebd824ec16921d4922069c572d2bb40410bb8878a2e2bb6a4d230e8d904b439415d8fff9a9342dde585d0aee829ac2ce6146f0b758d9042c460a230ecd87e0c3c6617bb0e3d8594c3886173f0b4c851e42f721551055c8f1047411585d8f2e87a4c3ffe1e7d0fb18758c2afe16530e448734c3a92) (ReplayFast.packedGroup 6 0x72cb849893c143c6162cb8f2e826f410fa14b8ae65cff3c3d016ccb85a485f6c3fb6099b0ecd874ec3d8e68c10bd45a32e154a70caa465c2c34156170cba4499c24cf296774b13ee5fd2e9e961fdf0a5687efa9e97172d165b5dd2ece964d4b0b5f59d2e3ee21ded05a482f6c3fb6169b0ecd87d1c3d8e42cd29865f52e3cea1c750ede87f529a971d2d055f5d52e3afe1d2d0e3f5952e28ee1d2d053b5e52e3e9a4a9334b99382c29121c892fc59c12c392a27dd0f499112c16e20b490bed87f6c13361d9b0e9d87b1c98965c4b0ff68534c39665b8aae25c5174285a5b8aa625c7a4c95165e0b0e598534a88971e932ca991ecc29a61fed2b395c12e17f649530ecd82dc43fb60b48afc5c5a1c3d0e169b0ecd82a6c38761fdb220682d22b71760c13ac587a4c29a647b30ff682dc4169217db04cd874ecfbe5758b8f498794c12ca595305b882d2417b61fdb041d85a6c3b36179b0a5d8261c288e530d0add8c01c126a0bb5041c822e2b51716531ea69128295171e9339858794c12ca595305b882d2417b617db0fed85a6c13361d9b0ead82eec28f609270a6d82ae4de16530d0ed485fb4c0456f0b8fff87bfc2bfe1e970abb87d3c113e175f0a1f98dcc165d730b8f4987ffc29a647b305b882d242fb61fdb041d8266c3b36179b0e9d85e1c2cce1e870add9782c287e6d730a56851fabc1763bd0ff68981a9c171d4905ed85f6c3fb6083b0b4d8266c3b36179b054d8296c3ab61f0704c38511c154e1d3b0a038721c2f0e14a70b3382fec3d0e1ec70add82c1c392a09a513ee98ef4141a5df325f987a4c3ca616b32986858b43bda168ca5f9c7a4c29a647b30ff682dc4fbe71e510bd4577ce3cba1e930f618558c396614d30e6987fb428ba0a1d05e687f34cde60b710bd4825443f221dc10a46859d4eea668a0b379c250482e61e5d29b99d54ccaa66d5327b985aa4ef661e5d0f6187774609279530ff18523438ca5f730ffc9740c11862b510fa18594c38be164f342457dce125e14ad051753dce3cba17a939b9877743fc61c6504a282e843a6217d0b9b9ddecc3cb953738fb8923c2c6e71ff91e8482f5c3f225e12b6b9c79743d2614d323d9850742f526a330ae089a2ad2e717a72e7a85a6c2912617385ed8752282e71fed2c39959cc3a9217db3a18919caace714890a1695f8a8ce71e5d05ed85f6c107663bd0b4d8266c2f361d0d054d8501c160e09410a9a9dd4c167a1fd5057e859d2b0e71e5d0fb882d242fb6083b04cd85e6c2f0e16670add9a8ccef670b3d057e82ff4117147b38f499174c3a920bdb0bed87f6c1076169b04cd8766c2f360a9b052d8756c3df61f070a2387d1c2f4e1d3b0e4385e1c2cce14db0f43856ec160e09410a698734cf5661c5f05df912caf5671fff0b4187a0c3dfe63bd389982834296a15350fe195a4c13d6098d0eb987eac2d5944b38b27879743ffe4333044f87fb4c77a71330506852d42a6a77530f8687434ad260b3d0fab8287c131a1e7d060285ab42f5633b10fd550cce3cba1fff21199c4cc287e14ad0a3f87dc4283a6a33059e82cd43e3a092cb899c79743d861fed31de9c8cc2f521f712b4982cd43d420b3d0f988c124f2a6148cb519cc12428c6174cb919c7b0c2aa21c510a46508ce3ffe14b50a9a95a4c125a098d0fb8850742d5a17a90bd587eac2ce61d73048d827ac2ca65dd30fff87194cfa60b2f0ffc94f4acfa71e5d37389dd4c3e1a0b3d0be887f64174153d38fff82cbc41420a0d2f815774e9ba61d64b6e9c7b5416794dd38f2e87c74eea648d3059e5174e3cba1e930fff85224391209412e7a82a6c3d36159b32ba8534c2d36099b0ecd82f6c2d760807048382b1c14ce09fb05a4875942ee209a92869851fc295a143f246982cf4110614b9043e871f4146548d384ec8af02e1a70935059e5434e28ba29d104169f54c3a1a5b52b7a9c248c2a460b12bba9c7974609216750ade826f4c0615b53b9a98c12496a708830b3a5cd4e3cba0b3d0fea82c0c2ce97d538ad7852b42f5d6d538b3f852b42c7d75538a8f852b4283d65538e1f852b438fd79538b218a21ab2a71e930e599454a92a715fb19e082feaa2a71e9323c98752417b61fdb0b4d8766c153609870a238536c17f61e870f6382504392a09650b59858b4125a168d0f50854d4c8a61ded0a2e5914e3ffe1ec30f7f857fc3d2e15770fa78227c2ebe0b2f0a1f87fe47a120bd70f98872c414a2088ca3c9c7ffc29120941054d995d42d36759305ed82b1c105a0b4904d485174137d75938f4995a4c2d360bdb0afd87524392a14890b59825043d360b9b32ba8266c2f361c470ec38ffeaad270a9b04c38511c1282168d0a44878b295271dc70be387f1c2d361d9b042d82f6c2c761f9b28865d24e3ee6144313935924e128240f535d15e24e3b4a1444ac49c222cd12709730ef95224eb646709393ee9f04c13020b7105a482f6c2fb61fdb0a1d85a6c13361d9b042d8756c3e8e1dc70bd3874ec2cce14db05fd87a1c3d8e0ba70e4a98ef49c261e930f299518c15c60965298692fd43b5217ed37099784e3fa21f30b709c7b0c29194e138f2e87a4c29a61fed0bd48bfac94265213059e5284e2b46291105195484e859a09e325fa8bfeaf8271e9330b19e04c3ca654630571986f42ee258a2bc09ded8cd5c61e9337f189b0439121d9b0a6387b1c10ce2506b7f1d478c8bc61fed3df155f8e1282145d23f1c824415357be3bef1852247e221d033bb1851742f361cc7044e5f78e12825de3854d87e6c2d36085b0b5d8269c874545e38f499fa8c29a61f710bd3981d4169151e38f4985dc416920bdb0bed85a6c1336157b0bd387dec2e0a14d305d187a12d5c71e930ea482f6c3fb6143b0b4d8766c10b60a9b04c38511c3e8e17a70f6382e9c128214d30ff685174113a09e337b18724c3b46168cb7b1c278c166a1e2cbbb1c2e6c2b76094105ec822e2f6c71e5d059e9aa8c3b8e0bc70be387f1c3fda169b04cd8766c10b60bdb05638231c2c761f9b05a4948f43a914963856e870fcc702))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f2ab103c7bbc711e1d7ebe03d7ef4394a44bcb603c301456c2410cba03c20043f6e45fb0f6e82774124615230e918714c3f2e163f0b3f9b54c3a26141b0e0d8586c2ce6097305b9829cc1356152b2afd820dcb77614bf0a2a821343d6a1db50f1082d043d0155fb86029b0f4f90145fba15d8593cd8f61ff904028301417ca1f6505729f1ec3c3e0bdf207d9a5cca9ca5bbb3f5d85a6c3eb60bdb0b5d821ec2a8e0ac705a487524f6b61f090a44878a42c761d9b0acd8250411e209c105e082f3c2d4a36010e9c503eefe964f7b2bbd96eec3dad4f7b8b979228438dd577ba3bd82afacef70b631aa651dee175e7d7b25bd9228413cd4b7baebd87ea43c52163b0ecd9d102faf748a10a97575ee2e9257c10ee4995ec711e45e4b2bdc200428361c1b0b0d859cc12e60b730f4585bcc2a563fc7233d87d8416821d41055487db4127d467b840082884286a16210f5a8e59c28aa5c98b13dc28842c420a44be3dc50bc91421eaeb63dc20043c3e43bb3fa596c0c2d2a1e95046f85e7c2cbe095f0f5a906042c56152b0b11859cc16e6091b0b0d8524c11260ad336e056eee2e1a3eb1305c8e06c71e26b0cb1ddc710ca77943bbbf5d85a6c17b60b490ea487c2429121e290b1d8766c2b360941047887abcb6060bdf20ddc52b4157d7ebb8e1d85cecca761e28a75dc7c2429121e290e1d858ec2d361d9b05ed8566c16920941047882aba857709e50e628593c3c3e0801319d85a543d2a1595046f85c042f3e165f0f57875bc295a36411e2087ad43b3648850b1d822ec16861e29329d87ea414ca095f23ed89edc285d633bbd1d8766c2c7608bb0f14994ecfe967bd505ef594ee3cba1f09058e87524907a0bdb0b4d8281c130e1447055385a34145a1dfd331d87a843e69663b857488844b1557a3b8acd87f6c16921d49361d9fd2c29121c8904a0823c4395d6c3bbdea98df298771f0d397a8e06cc1721d9b0acd87f6cc4825fb10fad8fddc6361603b853b9952cbcea0892afedc2efc87b56fdb8f2e826ec2f8e782124699d7428fb716d90e9c8c7043b36097b05fd87be42d721c94a1edd236c7d621d9b0acd87b6c3bb61fdb0e038781c3a0e0b490ea49476ccdb571db8e9690602a3b714f121b8825043c5215a10e1d871d42d36164d281859b6ec5b66cdb04a0827c416121e291f3887214f04162dbb66d87974128215a13ea55b36e130217c11b5b871d4116a1f090e4491034d2c22c36a46dc28343a1a1f0d30b582d243a926b5b0f84852243c52163b0ecd8566c9f197b5b8f4987074a1816b5bb64d9de6cecb65971372d922843d26785b0fb482c24f67a44bd0e4a850cc2bf61dfb0b4d8266c1536095b0b6d82504cae20bc10a3c5b96e2e121c65174a5d96e282a08a52a2d9e16c11d20b092fcd85a6c15361c3b04a082f04f0421d9b05fd82d1c3d8e7df4aa2dc5c242db256210f145e16e3c521c3b051d85a6c13360adb0aed827c413021e88afcdc551c158e40aaa7cdc710c17a5779b8a789e66c1612749b04a08593415361e9b0fcd85a6c1336085b0b5d8241c2c0e1fc70f2e9234c167a08b525a95e66e3c521c3b051d858ec1276169b04cd8766c10b616bb0afd82b1c2bb61e7b04638566c4d821c6704a0930f41542429b11448725285371e9304b2945ace7016c9bafb585054c935749b847498ed486e1649b845285a948fd614f1268d9026c3c5243710ecd97ef281371e5d0e1d858ec3c76169b0ecd85e6c120e0b8704538566c2b0e17c704a087a342b4255cb0b3a879342b7a1e62a68dc7a4c393a164d310d878a438760a3b0b1d824ec2d36099b0ecd8216c120e17270b538559c2b3626c10e338250429a615a137f5859d43d66397104095886e3cba1709058490dc412821d9b054d87a6c3e4e1d673dd085a6c133609070b539bfac3d6608130efe8e5c42ce96feb8f2e87b0c2d8639710afe859d28fd71e5d0f619bbacf25615470ea382d1c2e8e169b04cd8766c2f361c3b05dd8281c2a0e1edb0aad829ec3a4e1e29055c827c4cae20b0905e085f04b1d56eeb8f2e87b0ca1d608e9058497ef428ba1d9b056385b1c2b361e070e8385a6c1336094105dd851ec124e09c105e085f04157258eb8fdc8750c3bba09bd2515543ae3c521c3b0b4d82b6cd8055f6bacb894dac392a15fb05fd85a6c3b360a9b0e1d878a41612738d04a054dae3ed21e290e1d828ec3c76169b04cd85e6c3cb60ac70f138231c3f760ab928b595b2c28b9516babfa87a4ac2d70bdb0bed87f6c1076169b04cd8766c2f360a9b0ead870ec2e760bbb0abd873ec140e09870a238771c164e0aa70bd38259c12b616db0a3d87dec2f0e1d4704138249c294e0bfb0f63856ec160e1e292bd58593cd15557ab8f2e87a4c3e120b1d0a2e9f2acbe5615ed37c08534ca6ea6eab12f78250429e209d534d582cf43f3271ab0ade852e2d3573971049a859d2e3571e5d059e95ba43f321db90441859f2dd571e5d055c82f441302428d0a9a875443bc60a2d059e871342cea0bbd04de87ee2f9571e930b46920f4f2561c1d0516872543ca609352c55c29943fc568ab8f469dcacfe5570ab8f3292c24392a40abbc9585172fe571c5f279557caef67a15ed225e53cae2b7e632abb95c7a4c56121e652584897bcf7421c950a2e8794cda56792ab195da72c164a14150f0f9d4aada5709410a789d8aaea570bb32c959e4ac2d4a5fbcbc95da7d43d25592b8f499bf2c805614d32fde858cc2e3a0b6d3915897bc1282762b84ea87534f45608a50f315e8ae3cba1ddd0ade928ae116a1674b915c24fc3cba482b0e218588c2dd61eeb0b39825cc11360bd30e5199d843a9a1e7d36e9520ae2ca6684904ae96a2c3c5d402b8f49820cc3866154cb7e5c73c429e20b0504a082c243d8616a53dd099704bf7a171d0ae887a842d42164d0b3a8551472e2081324d65572e3cba09d50fda87b54b3977763059e5a72e3d267b3d0e4a912f414ca1e650fe985c14157246cb0f4282ebaad9760231feb875428d9760232a76995c2b5970bc9049482eccd195) (ReplayFast.packedGroup 6 0x1d9b045d825ec10ce4356b9abc5314175e5257047750d5ecaae1c433bf3878bc9056331138d390a5acaaf1623281285bac791a4296b4abc5e843b6a14550e2a85b14c77659c4bf2bc7eb459424666b72bc58ac125648850b39875cc14d6091b04f59a95e2c4614430e21961a2a4af4c570eda85e842ac21c611d119179298af1455052a82afc3f5a08633fcb8fa4415361f9b0b4d8216c134e1fc71cd05fe5ecf2e16bf3bcb8c5848bc97797840089b24b99567978af195ed28f2f1ff905f282794c92e4b978fdb9665ca72f162b0495854ac2ce61d7305b99365e14d6091b04f58586c11265a97344b5665e852e0a730ab985dcc2ce61d730fb987cac2dd6141b0e8d855ac112672970e2a85774b52f157d0eb19c3543f8572978eda87ad42efa7fe6a14bc20044d921db50ada8715414aa2f550f405925e3c5e160f0e089625e9b820baeb44bdef1c2bb94897ad6595a1ae12f75172c869d05c13a21e650f9891c5c3b3609bb0be39005c842d4717845d825ec17f608673bf38725415361f9b04dc85a6c10b616bb0fe3955c2ea2f590d3a0b878a4154a1c510f9887b44842e1d9b059d85eec38f60bfb0a938219cdd4e4b030e4a82a6cbbc61e993be19570c2d361fad053682b6c6c6d42178acd826ec2f8e09410f4c955c2e82f1e5d0e1d858ec2d361d9b0b5d85f1c59425571045c82664735d4017965097802ffcf26c90e5a85dcce9261cf4bbf3deb9c12ca1c950552878a413a24b09057487cc4ce4e1eb9154450f9efbea0940bef3d7ef43c515de78b28852c413a21d750f1482a942fda17a90b2e820342fea0943052685f52c3cf1e5d0f49820343fea0bed2963876f429a60b3d04b28e5c2f5cf1e930a699ee842d4a1e653753878a2c5cf48410f1450b9eb21a6440be73d6b2cae0d5ce78f2e9f71c11060a7d04ba5539e3b363eb105e49e19cd54d58e78e219989c2ca548e785f987fcc281622870b39875cc3ee60a6b172353d9eb6ce48850511856d413d6177d1a0d56d9eeeca1d7d158552d9e2d8a7d670aee855f42e866e66beb3c25743e7a14c30f1982c4aeacf45670a735559eec4e0b48b2b3c2094f68d4567ad6597f6af2cf1d9b0acd9d99ad2cf08673b188766c2fc216e1156a5059e10a20940bf33c5974bccf52c7052e5b99e2ca60ad305895d99e39c21de104a05999ed54e1e28a333c2a4cf8ce1692ad33c7dc4f98d6a678f2e87a4c2dc609e339c35899e2b367ac127d15f19e3cba1e930bd18768c167a0ae30a695919e10125986a233d49847d21786797cb9851c3b360bfb0a6387b1c53a20a5d05d487474bc0d6fa78552872529f4f70d50e115de9e39ae1f0d0fcf59e9ee74e1c950f4987a9417523bf2a5d3cc2442cb973a78f49857ec3ff6169b042d85e9c2b8e14d30ff685972ab4f0bc104a05969ee30e08b8a2d3c23bc38ca1e2eacd3c2f946552360705115c69e17ca32a90a459b49c3ae61e6b1f435ba9e38a24b030f9887a64ff8166a784dd9b89a8d4f1ed904ec9061ab54f25970a6b5aa9e95821e92a553dc9c4703572a78ffc83014391e30870aab82a9438a27b0304dd5d29e3d8609bb05138b76a894f163b04bd878a43cca09d10afc5c29e288608990f5e5829e13361f7b2a765fc9ed2e62e00af93c7974137617c73ae8874e2ae4f1ff10a6c59c9eb21a08510f985ec9eff8e1e653dd05ac9e3af608fb0b8285a12a64f1c393db8820043872368b2a235b49e3e1652270b398510cd58165278e1d858ec2d361d9b3f135a49ed2ba0b48a493c20042e921c0905349cb2a824f1d0534135f89e2d7609a73713c5f1c9e454e278e9694ef2ec4f43710fb8878a2cc4f140b1ff387dcc2e861deb05115289e2c0a15050eab5489e3e16148b0b39875cc2dd61e6b33b85309e100215310f188708415a1442798a087252f04f0be90ec45609ea4c20940b413c2e94288948278ecd8566cf58150278e3285512c04f1fdb0e839531aff8f1e930b1d87b1c10ce1e29105585172cf8f144535b09ced2f78f08930a4987cf4cec21e330fe154f1e15aa0974b1e3c25342f9a1548bee3c79742b3609bb0e8385f1c167a36b70581879d43a6a17fd04a087f043e7151c78e1b97b1c9d8e7ec78ef29e51abd8f0b890af287e229d8f090b0e8582c2c2ce61d7305b9829ac13d6152b2ea15cb1e2d8a4cc6a963da91c3d2562c78a8296b2cb7757cc78f1482c2412816cc78e9a82502998f207520a28d472a98f714705a4875243ee251daac63c7a4c2c761ec704338a74414ba15ed0ef69c91abe8f71473da35bd1e3ffe15cd0f66824cc2a3967478fb1820d42b997b479b2b8be5cc28e0b490ea48766c2c761ec714e882974135208e90f145d51e126a1535059e85754128179478ff2883ec123623552f185c51e13c2081104a05851e2f8e15a73fc35f91e3d261dc70be385a6c3b360ac70b1d8219c53a20a5d3523c5fb417da72479ae8878a2a48f1fff20c087a8cb70e237d0b118286c2aaa350aaa23c79643d01644785298565c16ee218b1b038caa2908f16e10bf082502a08f3b7b1e535811e3b921c7116c65fe1e3cba7b87317a85a4c3cea09750efe851f416797b8799d387972b70f08930a4987d8c61557387859e8568c29a563878ba48507c2b6e09170ee45b61e79e24874a6c3d961c3c1e08ad0fdf5961e3a5a1cad04875e61e29c61712acc3c29c43d01698785f48fe24109171878f2e877642bb24187a92682cf2fd0f1e5d0acc87664b3954e878fb985dcc7f115687afed95c1c141a3eb10ecd8566c3fb60b490ea49921c282a1f692443878a4121a1e0d1f388777ac90f58870e4a8fddcbb415887afd88cbc417bd48878a0a87da43c521c3b1f3885a6c3eb66241056b858342dad570785d99b81ce80d47078f2e8778c3d6615fd049652c1e2e5a16beb983c58fc2e5a177eb183c70fc2e5a1d7ebe83c20042d2a1e9505f78237c2f3e1eb52442858ac1256152b0b39875cc16e6091b04f58586ca9815e07a8b587252dc0f0baf0e7882d2417b61fdb0b4d8766c38761e293e03827b4114a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdb0acd824ec128256ef05ce82d243a92695d05509a83413e156ef8558872c42da20aa10f1485aa43c914aefa35a9f39c3ff209e505d694e5c157e08010a2a87ad43c42526f0ba0959bcaede08350aee829ac3cd616730eb98506c2e56388f0aba94adc4035576f8a97937043f5d476f8f2e87464163217190ba785b3c3b9e083d0b1e9d29c3b36163b04bd8219c5c0246b50ffc9ca9c391e1e290f32827442df1516f8e39829b4c4ce57a332939778c8f1e53f6bb37d99bc2c1d566f8a219c9baccdf26c934eb82794b8dd5a6fa35387972d4df0afd0ea2529be288663bab937c7a8c46f9526f840087d8463ce1e80be37c7b6412815c6f93648558414e61573271b859cc3ae61c550f7987cac2e5615753efb541be3d8662cb0ea1501be3d8616f90afc8276415854faf8f4c82144177157afa78785fe43ff20be50bf287d9413ca508f3017858542e2a1fb30e39851cc123e1e933f8790abc2cae1fd70a1b8775c2ece1cd70aab8795c29a653970bd38219c38ce1db50b4d8766c10b6145505ed8566c127609d73d6098abe10da5566a157c7a4c915e0bb10bd8870a411ee16f7051b8534c382217a7303a87922915f40af29cb876d428aa0abea057c7afc2c1e086d0e0892cbc112214910bcb8715c3e622e013597cf9cc3eb54b2f8f2e87a4c2f7e6e2f0f1e824f42b061d830bc182f74287a1f2f18ef9e63c3b0a1d9b0acd8776c3fb643713a53875246e424c3cb717c79745c0217a704338719c2d361d9b042d87d6c17b616bb05c38229c12760b49184387dc4ec4e1cf10f14876543f2a1fdd0e17827443cc61cb10ece87932c05f5fcf0be29fc3c2c1d5fcfa9679373cfe1e47cebbe7c26ec144e1c83059c51f3e2c1e086d048f87b5c38221ebf043b85c5c3b7e0a5f0bdf9b73e3c9e7ce6a6e7dfc3c959e72cf0400871dc10fe08970f3f8253c3cbe1d1f053f8275ca72e1c110eda856d4f9ce1c55052a82eb49c6e1e810a1a87efa959f1e0f3967d4e5ce7ed52cfb667829b43f5a0abf2aa78583ad99f087723c785c5c2f7e4d4f052f98d3c3aae1fd7046b8555cf3ee4fa32bd19778cca4e15750ecd82cac2e560b470f63859cc3ae6162b0ab990a5cf36e1e56b1a7c76fcda9e0b8f2bd193e3ada9f1e4f3c9b5353e14be1e4f30a75553e28aa1db50b15854ac2ce60b73053987c2c16165e8eb0a7d293c3aae1fd7046b9e7dc2aea0b2b0b95859cc3ae6162b0ab990a5c8c1d4a4f8f2e87a4c7d220a9b0acd87e6c2d361d9b042d857ec134e08670fe393e3cc09e15830ec185e0ca09f798f0f975813e59424c8f054985a4ccf1e1e2ea7c7c7a4c3c4a09250e4a59e3ed4ce6e8ea3c7c7a4c3cda096d0b4b85d3c16be1cff0b7f8775c28ba0ac70f6385a6c3b360a9b1f4893e8a8b1f7fc10f985e63e38f644a705528714410f1718f8ecd871eaa31f1d4905a49f7d4b4cd7e8f8b6c9409abd1f688f04245ba3e2c760bfb05a38531c3d8e528f254796a3e3c521e65258452a3e17920aa52f0354a3e3d267b270a2e8794c12ca6fa70e0e5323e2b362dfb28db5523e1002174904048e9e2f11f1e870a469631ad11f08010ba497c3c2891508f850c858643cae7f0fa9cb957dabe1f1c7111938c2129e1f080134eb9343c41f6091b0e8d859cc3ae6162b0f35876d42b6a1c55052a85774386a1e80a687c2004dcae1db50ada8515438aa0a550f40870d42bba68490535859cc2dd60beb0a0d8588c14461c4330c25983e2b363e90a307dffdc3cad7a0f840083014d3ae381126079b95c9d6e1db50ada82954d81f1d210f405303e3fca20fb048d85c6c2ce61f7305f9858ac151615310ada826443d223450bffbd899c3b36163b05fd82d1c3d8e08673cdb9778ca36e17a104eb9cfde28aa1db4a9fbc766c168e1ec73cdb5f7de2e9214431de08da4429521590aafbc76d4852e1c55271b5e7de2e921fff30bb8795cf1ee1db50ada90a5c38aa0a730f39855cc2ee633670b39825cc3ae61f730b75871ac39361d1b0ab585774106a1d7d0bbe87f0c388616530b99879a4123978f7840085d242c561e2b0a95859cc12e60b73053987c2c1156086b058582124289208712abb87a043fe21df10bab8772438ca1c7105ab8275c10c6169904528e18aaaef08010fff82954464e08c10a38873d429ea1c430b76585de10021e5d04c4829b4c4ce1d9b0b1d82fec168e1ec704339e6dc15361f9b28db85a6c10b609d70b5d8269c3f8e14551650876d4152616930b15878ac2ac659310e519a99c2ce609730bab8575c14e608cb0535822ac3ad66db70f4098edc2bba1e7d059e87e8c16ad63b784008510c6d2214c10f5e5b6de3c120a450a2c87d64167270a70aee5e6def58273d72d6587524fbea7cc6a8dbc2a6c3f36169b042d8269c3f8e7e56a75bdcadc7d961f0b0a45859cc3ae6162b0b75879acba8572b7a473824c2a56f08310b8682eccb7ae2b510fdb821dcd06e6661379b82794d3ae7f372b6b853144d9208ef05d79315c3b697f37bdea85b14efad6f37840085d24a66e5937349b8510c38aa0a730eda859cc3a8257d6a99bdd4dca46e79370ffc8f444662232a9214b5d4de2c1e1c11336b87fe4f26f70970f17564de9c6e6937a89b87044a46e160ea89bd03543ff20be50f1790a5cb12e160ea71bc29cc2ae617730b39875cc3ee616eb0a0d8746c2ad66fd6a91bc20042e9217a134ab876d417ca1cc1214b829cc2ce61ef3048589c542b2168378b15824ac2a566e570b39875cc16e609e526cb5bf5e2bba5a9704495df5e3822160eabebc7bcc3e5615910a54823d2b7af2b5129eb821dcbdad73d785369a28aa7af08c50fdb9375c17ca17c525cb8583a9baf6e5734eb85f142c1e655713649cb1cc77569d7a8128710c2ae6321725e2875cc2e8660d4af6bd1e5cdcae54d70fdb95b5e2c1e66d78e089035414da5ad7b1339949caf4668a32ef196b2c3a921d9b0f1482d1c3d8e0b0921f35535e3f6e6957206a9cd5cb21a77570fd6876b4157e16bf0a2a8ff1c3d6a26c9041a8c85aeeaf65272bd193e8cbbc6) (ReplayFast.packedGroup 6 0x171529ff6c606292a0b1529ff87e73c3038181058a9adfc6b418181d38087973fd030a190be287523bd030b3f0e5f822fc2c5e16050be29e2fcbbbdb68185c785d3c2d9e1dcf0527827dc391e5aff0be285814fa619a818f2e87a4d5e021e250492874943d3e0b9f0b0f87fdc105e17c50b029677c3b361c7b04bdb02043a920b496c4082a6c3f36169b042d85aec120e1fc7246982cf4110653c6ec40f82042e3ef0810e8f853c4d5fe4474f840dc76c14460b4326a0a8203c10314895040cff5c1281c08185ed820ec2d36179b054d8771c160e613ed780fdc042dfeb5010a877dc063cbadb010b878223c141ea701ad7f9a3fc3b360b0304418ec2bb60317bf5a8066c062fda165cf580c5d243b924c270b489ef14117a1f54e980c297411d22d36f180c7c2c1116148b0b39825cc3ae6176b0b758506c39d61e6b0511bc4042c45b5018edfbe404167e162f0be2858150a0378bf22b37e4063d2617c539bf879b412da1d2f042e85814a7fdf101beb38290c2bba0ad30abe82c4b42031d9b2d7f7040638f2d601054182e5c3eee0acf0b4f8737c29fe0bff0f9fad8063a1a56feeb00d75fca6fe3ecb760085e84b30617170f2e87a4df8028a010a9e8754dc8018a018f2ea08043b2a0b95040f82d7c15be4f7f0a2f608063b7ee400fe00c590411ee17b70e86b9003d803174904988c6843ea21dc92bdf8fa8482623a22f200c5e849ffe0a4105d885ec4285216f7051b825242f8a1e0505ed85f6c1076169b04cd85e6c17761dc70a3d856ec1572511f0b9b53ffe2f7e1e9331ff879b412da174f0a87821742f8a1e0529ffde77c3d8d63ffaaff82e3c149e09f72d7f85f143c0a7d30aaffddbfc141e161f0be29e2fc3c0a59df38ffc766c17f614c70f638fac4fdbe0a5d0e8e92a3aedff091f2b7fd54fcb5fe1d9b0e839b1fab5ff08672dbf5abfe3cba0907058385c1c2d36179b042d82a6c3b8e083b0edd825043a9209a1377e822e2b1ff3feb0fcd5a3fe8e7e553f170085e9c10ce169b0ecd8241c2f8e5e3ea7bfc71d4120e1d070b4d8766c2f4e5b7f97009e0fad6ff1c3b385f858eae6ff553f333f54dfe17e62a0921bfc59cc14d64130aebfc522c94fe3d10a6bfc7a4c171e174f0ee79a1b28aff1e930f36825b42e9e1cff0b7f82cfc28ba1d0d056387b1c2d361d9b054d8771cd4fd667fbc5f9e0fcfc8e1d9b353fc741cc27d4a7f9924904c2e4ff16710554549fe10021e8118f382382f8ff09f9050a82fe2d8ff17c7309f531fe2cf61e7b0b4d8266c158e0a3b0fd39f99ad0ff62672bd19949ce7ae5de30ecd8752416920b470a6387b1cb01957bf840085d243cd6156b0eb987dcc291617730ee48fa843d0143bf8fff986fc3c32158f0fa78733c139e1c4f0f7b8780c109e1d0d0e36878442f8a52beb0dfd8afc82627ebf8fff87e3c3fde175f0a6f87b7c10be080f0f0185f142f3e1d0d0f0894afef17e473eb15fc7ffc826274bf0baf572fe2b3609473d60859b2e97f080f0f019c77ac97f1e05059c512fe2e2a78bf844a8b8042f4e0867385fc5a6c3b36090724ef502fe3a0e6146bf9fc27b439aa165d04ba88a6c3d8d573f8e8e82c74cccd473f8e869f91cf07e553f0ecd8741cbc7d533f84f692e9cfcad433f84f6873543c995d3f8f49821cc2f6614d2ba9fd477caa7f159b1b818766c2c76086729638a742927f1cd5103b989d2a27f0bc53493584fe3cba51df377e978fe3cba09750f3a82b542daa663fb66382cf28c7f09750f3a87b54e1a56a3f8f859b6842ce676c0a91fc2b4414f209790f3c96102b87f16c505568d8d2987f71470e868566c3b36783ea21fc58ecfbcd783f8b1d87b1c10ce5e6714e85c0fe87be179f31ef9899ce7ae57a332938766c3a920b490a6d82d1c3d8e7df5324982c2415426a0d0f1458f7e3c065ddea1efc7c34954e4c3aaeefd159cf9cd6ddf8b628780cfa0d75df8f4987b1c10ce7380a2efce704f3bf1d9b2cefc741c93bd69dfa0c08588a93bf5ce73c105c77e38da179ea8efc578428220940a0efc2a943c517edfb5538fac2bdbf0a191df397d1a9dbf0ac70f6385a6c3b361c3b3d6fc7f6cc55d5adf840085d24126215310f48826447f2d42df8f8687b5af9bf1fff04c782fbceabe089eba6fc717c2c9e7d5eb26fc29a415a144df8e1d858ec1276169b0ecd8216c134e17c70e339f95afebf17490e0d8b63412e6172917cc55d7e3cba16991444852e43a720b3d0b6c856f4d64d535f8f2e9887cbb3e0940beafdd57c4fb95d5f94d285baadabf0bdb049d98abaeabf14390f0f9597acabf162b0495854ac2ce61d7305b9829ac13d6161b0aee89c1414455e5f8a618508adcbf2dfb17005397e3b1615cb24685597e3f6e7a5eb32fc301416c251c6bd2fde83caf5e17a1048f878143dae1619043b82ecc98be17c53b375317e813e17bf3dcf8224429221f310a6d8766c3fb6666f0e73821b416921cf105f357e7ecf3e0b3d04ec827e4af3f1cfd045c59e7e133262cb0fdc5ee7e3d7e7d9eadcfc5a6c3b36179b054d87f6c39b66a7105a45f67ecb3e766eaecfc7b643da25f27045c873f43bf1659f84c4821b43b7e419eaccfc7fe4d7de1f2f0a789e63c4ee20b48a0cfc7974e13e1c730a398b8048ede6e2f0bd387e9c10ce1c670e3c85a6c13361d9b042d82f6c3976093b05a4875243ee276270f14821043fba0a3d0b84820e4e94d709f852f9b73c3c9e516ea04fdd9bc13120a5f348f5bc7e3f662e010bd387e9c10ce1c670b4d8266c3b36085b0fad82f6c388e16a73a53824ec3a9216d90f8487f8c3c521c2d0e2887a741561691f8e099a0dc2e2e611ea88fc2294d941611fa3b787afcf83e1e7f053f9f7bc95de15150a398b8042f4e169b0b5d821ec3c4e506f310fc7a6410a21478be0fc20043cba1e930f61851543d6a1e212937855042f7e7def0ac18760c2f060bdd0a1e9afbc8d6a1515053785a642f72147b04cd87aec384e2818b5f7c7fe43e5e798f0ecd8566cf8de74a6bef7d2bbc5c0217a704338719c2d361d9b042d87d6c15b6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16730fb987ab43c360a770a498224c16c646b0cdf0ff5843ff20be545b0a2b84292608930e51a5b85fdc23e91054d8566c1736553f0b4d8766c2f361f5b0a9d8201c290e0b870563858ec110e1d8740f0827b56ec21ead05b187d8c3d1a67610b398242c2c5608490a2482b3410e209b5042a82d3303c35de704977fb863cba1d190b8c87c642d1e1dc52a76822942ca208fb38c782ee32dc31e5d0b0a854542e2a2e0114318219c3b36159b1f4887c64a9da168ec570c506c3c362d8d0b3987dcc10e20a730f8585c2c1092548f5270858542a2a171517008a18c10ce1d9b0acd8fa4471f6168ed270e0384129e17af04978fa443b8a1699045282a6c2b3677a10b4d8766c3cca153b0b1d8219ce5061e28c070c79756ec23e910f8c85a3c3a9e1dc53d2687ab5420208fadbb0c2a6c2b36553f0b4d8766c3d5a1f5b0a9d8201c290e0ac70b1d8221cbbce152ec5b0c79743d261d3d0b918528c3cde3e910ee288faca9d9fd618bdfa75843c9e3e90ceb0d54fddac3cd617d30ae5839ac3141b0f0d8b6342ce61f73053987c2c2e1632a904249523d72c30abf0f5685afb32c3153f05db8293c397e1d170ed78fa443b8a0a9b0acd85a6c3b3615fb04338b804b18e1ead0e9fac985f4c28e618a0d8786c5b1a16730fb9829cc3e16170b2a478cc93f4c31493044982d8c3ec64c611bcc8caa47f721c7916696c9863ff20be50b1799ac46aae1c950e3287dbbf8c30b750b0682c5ceabd9c618a9682ab48362170f04478543c13ee4466ea30c5844383d94618b088513bc8c3f0610f2e69186176e160d0adb611862e921cb9052190f44f942298b04ae88c642ad255d0f830c2c645c95b061c0c0bf88447f59061df1090f7bc0c3ab810a0d8586dbb82167305b9829cc2a561fb713ee8ad44b3060bdf2afd87b5baf4308010ba4a94842f42af2156d0826c43b621d0132a5980ec14ee141b0b0d9c76cbcea167305b98288c285615ab05358246c2a5615cd1693875f42c69ada1f950baa8557026a3f0a0d8286c2c361e1b6ee0859cc3ae60b730fb9829ac13d6152b0b858288c2c466c696b50b3a8414221db70a8b87e7c289e1ddf0e0f820fc147e1e3f2a9f9d99b9d4316110fef8703d6d4332a9282375a87414216570a1b8735c2aae08d70eeb87f5c15ae753f0b6b7aa86fe961d2d32c3828442badf2a1c9509fd2c3c226586c950c5d255702cb81351f8506c38360a1b0b0d89a3dbb823ecb0b39825cc3ae60b730539857cc105609ab043587fcc179609eb0a95824c42a6216232afdbac043e9209691c2b820542ba63426d050c725c2ece1d2d14f79a8fc2a2e9d817790c784439cdaf218b7485864292a0a1926c3aae04d47e141b050d8586c3c3616730eb982dcc3ee60a6b04f5854ac2e160a230b11978c4d8d28fc17290af4842ecef3810e736f48720421d9b0acdbd48439ae155728ef82b5bea43f3810a07827dca3be1c0ef290e14842ceda5218b8b821dd724185218b2ba7604146db921e71089a3db702ab813fa5874b4cb0e1d4f0aaf82dfc12fe1f7f0b8f8286502431e055ee07f8862a0abdc0df10c5c545c02381b0ea4941c42f4dce21852f8793de4421f150fdb824159442fa210e96858142a5dfa21d5c09a8fdbb8228e71f65a6e053501ca21bfa5828159181f221ebe085ba42c321495058a828649b0eab81351f8506c1436161b0f0d859cc3ae60b730fb9829cc14d609eb0a9585c2c144616232f18a3f0520421d9b7810aff056582d4c174607c0863efe14374ec08223b20431e930b1d87b1c6b421e6d04b687e737f83efc179c0abf042badefc18b879677b5f839d810feb9677b1f83171f046ba76043fedd7c1848f85efd5e82f3c10f3b8775c12fe1d2d34ef8a7bcd47e4a6f041fa76055e01f3c1e860bfb055382c3c105dbb7704c075c3c1eae0872b4cb0ebdc18be2a1403bb83141b050d859cc3ae60a6b048d827acd4ae0a22eae0eae04d47e0a1b0eb9827ac2c464a6f0b6b874fd3b02de8105076a706fe96ab81050d875cc13d61623253785b5c176e1d3f11a78777bfd830b752d7f954fdc6021d9b0feda0604fe96ab810a0d8286c2c3616730eb982dcc14e60a6b04f5854ac1446162305a1b23043f6e92c15960c7f7cf30615d6c960f5305d182f2410b0a854542e2a14730fd98b8043f4e1c6704cd8216c3cf6093b5260753073b020ad713648e61b49830b490ea496f749a827e0d04a085504635de8c18e078a7bc3cadc8c18517854dc3aae29ef0a97743062eee1fd705bf874b4d3be6a3f14f7a7604147e170f2537b6c035e838f410edfaed031e831e930f36825b43a5e085d05638271c2d36179b054d9b183768339c10ecd8566c3a0e89413fa5aae0428360a1b0b0d859cc3ae60b730539829ac13d6152b0b11a35045c02f5412537a95031a8376310f177d5063c5eb541c7c0950c4e9429b012bd8695063bbe0bb70b17874fc730e763113648b804141e17c53e7362507fc8291411700b8904127d91418bd39a59c2d36162f0fad94bd3fc839e4117009a59c3c5d9e41eb208588c28861c4329de872b5f4826586eb20c27ace3b61d73050db6e04121efa41aeef82f15d48271db0fd77a9062c4614430e219389c2d7df2418be29777b64831e5d04ba9d51c3ce9e24185baa0904296ed780c120f1105b88214256bc0771079882ac416080a6a03588308d76bc073107af0215050f4987894124a1ff70be28acc493bdc441a2bfae104123e553edc20f5e04284adf810e8f872b5b7026a3f13478caa4105e613f4dc0858143b8e08d70b4d87d6ce941df8184f685974158e169b0ee3924fb1f0374a12a709c9c471e1d7818f02876fd7301e78199888a8247a22bb80c3c0c294428a22f00ddc0cfe25d801db818e56aae0337031cad79c0aae062926cb818b5187a8ca779f3818a0d8286d4b0216730eb9829c438e20a730ff98e15c7f120930cec0d79d41126141b0f0da96042ce61f73053985c2ca91e6986d2c0c506c5b1a85818b39829cc7f11b9818f49b86043cda096d58c0915fc10ba) (ReplayFast.packedGroup 6 0x91b04d582f2c2bba1f6366388264c39a616a32e3882c94bea21dcd0af89ad443c921dc90438823b42899cc7184008594cdfa2d1b150d8751c665aeeeb118caa7ac348e308010b9ea96c43d461655166b8524d5f62141b0e0d859cc12e615f30fc58592c2a96091b0a4d85e2c3ed6b5b1042188df5df6317410e4c6bec63cba1ea30b2a8583c3c5e8d410a49900c42f8a1c1b0ecd825cc2b3609bb0be3875ace9420b3d0fad8236de36209d90b4d8266c113208b90e1d87c1c12ce1c872412875d43f06165130f3636c6f562f5b1baaf824fb6b6316530fd28230d08c20822d2d8c29cc2ee616730fb985bac2836156b04498524c9cc21f3d155c7c6c62f8a2888d8d8e90c4141dd1b185d2853f42c4208d8d0d8c7a4cdfa216532341828742c664070cf58ce23c4035eeb1c1588506c1436268f0b39875cc3f16164b0aa5829ac1236149b05e5827ac2bba3ae10411a2ac42b4a201ac558c5d245caa254d0ebc8a62c28d20b596e1882053056308930a4985a8c603608e30bb19bc03596317f7272f821b4175a167305d98547c163e0a6b396896e1b096309890f0fa62c37163095d103a8d6233163164f0adfa3cc351630bb332238862c2dd61eeb04f5859cc12e61d73053987fac2fd61d0b050d89b241126288b0a4973cc6babe1422c798c2c5c177ee330db98c20042e920bb337a98f69428361e1b16c6859cc3ee60a730f8585c2c655208492a4785dfc3d5ab7910b3f78cc63826ee3105ef70cc639621f5b0e6d85a6c2f361c3b0b9d87d1c2f4e17fb04e3871754a621e2928b5884ab4a631ce904748f86b0a631e93054d870ec2e7617a735d8825043c5214d305448f0436263164704a385a6c3b3614db6098c72c41562fe318a2882944d761de318b858c55cb70dee31f918871842ac21fb70e2f820043d020a730ab985dcc2ce61d730fb98506c3a36156b107d8e2dc5f4ac1d10a497c8c704621fb70e2f82ecd68a20bb376b0708c638f2300ac118c2dd5fda1fc318f0d8da2378631f3d0411770c62e921dc30ae9872e42ef216532620855a42e661f7d0e6c790c7f8c2093ed218c5834eabdc4318b6c871943a89f8318fe29cc33706315590e1c760c6112a2e013597852c350631da10f3a720c6601614aec418c5f543f7a080cd818f80c49061d03185288f0c32063300b0517780c6390ea03191f08597380630a7116c6aa745f3a1bfd184f685eb439aa094d136a8a7439fa31e930b08a2f44806214d30ecd82fb42b3674a10fad8236c2d36099b0f838721c2ca21543127b62f4612ca1e5d0b08900c43b36159b0be382504e9421ed10f6c87d6c11b6169b04cd859ec28f61df90e619bf6c2ca20b3d0f0a8250c13321478fce8c524c3d4616a30aee9bf446919a9d18535879ac2ce61d7304858522c711991d18e83b7e03c3a31c8f05d98c02b83a33fb90aee60746127efed18b069d37b7da3553f1f48a7b462cba23d505638271c2d36179b0e1d8736d2da31cb1055885b447031c6d18fe290b9b0da3b451055f7eb4610ce1d9b330776b463cba1e930b918528c295e40317968c79bc3b361dc5047d953b3c5a317a75168c5a6c6831c2d18fa48809b05a30a730ab9859cc3ae6090b0a45ada8359a308010ba48208cc88e16eb04f5859cc3ae60a730f858742c2892b7910424763463d261c134e30a9244131ad7510f36875b4169e174f0eaf853fc15fe3e917e3082a6c167e169b04038521c2ca2080d0bfa8250c2fa9d7518f2e87a4d06a2093d05418560c3b0617830ecb85ddc399e14df0bff85c3c7d22fc610b62ad1442b361ff90ecd9413b06a3c4910e2f8593c1002e9510fcb853dcdea61f0f0a0d8786c5b1a16730fb9829c438e20a730f8585c2c5342c0510f407a5462c1ebc5150a887a0c2b2e0b770f9f85834b34e554ed0a8c7a4df8c20bb70527872fc3a2eb4511f4887fe41536159b05cd858bc2d361d9b0bcd876bccd62087b0bbd857ec2c76086705bd877142d322e010e4a8799438ca09650f1485c1429a61c513ed185a1378a30b754a288fa442b361d9b0433a2d845c02f390da28c2005f0a21748ca28c79743a3217190b73858dd2f21f851c0288524c28361e1b16c6859cc3ee60a710e38829cc3e16170b0f408772580a332a919fd60146100217490b5187a8cdfa2379917d28d234595224a55bc8c29c5af231c71184265e462ca2168f7f7087714114a1ca305dc8524c38f62d8d0ecd821c411f638faf9c8c7a4c1536159b2a9f85a6c3b3608070a438591c158e0a670b1d8221c10ce166d4e4882db42fda0bed0f148534c3f5216330adfa9a4417ca0ae57f488524c4cc6141b0f0d85f0c2ce61f73058b829cc3e16170b2f1897a3bfd2317490b5187a8c2ca6091b0b8d859cc3ee6090b1f1182a2cbc620b170ee469a4745221493044985a8c3d46165337e882c5c3f6e091b1bcc859cc2efa348d0b15876341369a2918ba48506c2ce60b170fdb87c2cc08d9c918f4987174163a1d1d0eba878a429a63e9b0f528c1242fa9a491c248b12462d8a160ec248e9c443dba09dd0f1187e5c29ee15cf057f85ffc2cfe6f530f878fa4428361e1b16c68566c2ce61f730ecd829cc3e16170b04338caa410922e012a479631c3d5a177ed388c20042e921e930b27bb8442d2a1e9504ca8705c156e1f8f0eaf8537c3dbe090105ae8597c101e09b51f48858ac3c56152b054d8566c2ce6097305b985a6c3b361f0b0505822ac2fd60b0b0b0d82b1c2c76086719548512429262e010eb88268c12520b290f948734c15a61e290a6985bd42e3a5021042f7b8462c1e1e5d0f49b2845a022093d05418560c17060a7f1f48bf184153608bf0b4d827b4290e38b10406728463d261e6d04b682a5c3cee174f0a7f820a410fe086f1f48bf1843b8a0a9b0f4d85a6c13360ac70aed82bec10ba1c5d0f568585412fe16894730b60437023548f0424760461126388f7d308558c15de1ff90fa285b643a5dd0118adfbf18532c28011058ba6f83002308010ba487ac4136216370e7b851dcbd8e3e91048585c2caa7e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb35668764a6b18e1d9b0acd9809b52531f0d0a82858448bbdf1298a5a82efd9451d1298b8696bfb2253170d2a9fad503425308010a0d859cc3f1608cb0b37877142d3208a563148b804ef421c650af78fb9c288aa6298590853638c5317a7043385a6c3b3616bb0acd85f1c7d22575ee514c56fdc4518a298bb287314158a1d7914c587363c453cfc913ee688a6dfa22ca8e114d3d9cadaa41452b5a6f0a757027704ee14c79743d861c950afd82fec2ff6169b0ecd85e6c15361cfb0ee38289c4f022e2b3f4387664e30e088912788720b90531d9b4414c566de05309bb0be3bff23a053179b0a33640a628321fe90f14680a63da20af9188482503ff9308b92d37852e3bf93159b1deb8766c17926b40e7e4c5865cf920a0d0b8682c5deb6197c9a83794d7bcf93c7c9721869f2638ca2d7ae3e4c2dd5f99208c5043b8247d3b919bc98f2e82a6c3d361f9b0b4d8266c10b616bb0bbd82bec3f8eddc9059e87764d4de08b8eee4e9c243cb99dc98edf85efd7d9208950e3987ecc28e60a5f0f49ac72429a608670ecd8566dd39208910a48b60c3d393f1c90e088fa45139316c504fb7c7271e12ff08d8e4c5a5c2e9e16c50e628543c382237cb05d68c06b7d931ebf624882625159214410e208224429221c910a828704429621f5b046d8536c2d36099b0ecd82f9c3b8e147b04dd9447b15931c130e628297c38221e4f316387044d1a1c2c9d0808d90305930aa110b87f326162e1717043bb1323399317c50e088792359931e5d726482cf413b216f93e3f87054af3de4c984a1826643f71c4c9fc4485fe43ff217e5052f87975fe921d19058c8763c171e174f041e858f4391e80c90bd0bac230193ee0920187fd263cba1e930f5fa4d242b061d8305c185e0c11a60bdd0f978e2c4f31e1d9b0acd8701c7d220ab1046d8266c28f61c870fdc820343fea1e9904f685f5326931e934624b8525ea921e250e928fa442ca20a9b0b4d821ec177216990b577d5267d221c1105f082a6c2b36169b0ecd87d6c2a7608070a4382b1c2c7608870433a45245c025de70fe7b40232293159f6804785278292dad17724705263d261e250492874942aa6b38904177b9276262e2d174048b8058da21e5d0f49859441562dc090fad8236c29b6169b04cd8766c3876173b05dd87c1c3b8e145b0b6d874ec28f61c8704dd875d5f512d18905f685fb413da52c7055cb5e23189317a10e0985efc3cba1e937144a6e24105e16515898b8b45d012dc09055887d6c11b614db0b4d8266c3b361c3b05dd87c1c3b8e1d3b0a3d8721c13760ab90ebabea2417da17ed04f694b1daf1314d30f1485595b7124faf0f4c892243c2a268aedc4daec58d119b898f49a76243c4a09250e928554d67131651055887d6c11b6169b04cd82a6c2cf60b270a3db12233b1364b158989d8c480621d9b0acd8716c3db609bb0be39d2856a821f5b046d85a6c13361c3b0b9d87c1c3a76147b0e43875d5a3131e930b28bea2417da17ed04f694b1c29a61e2904b28274415d2c6891a8487a643c2a0a490ee2851e42de22876e344e14c475ee166cfd44c7a4c2fea1c5d04068550c29a6171d0f1482a942f5217c10526a4bc3c51316150a8a87ecc2ca20ab10f4987d6c11b6169b04cd82a6c2cf60b270bd3851ec5c021d250417b122680de4faf3fe07e2263d7e1e1f4684826cc2e2a08950e3987ecc28e6d7090bd08247d1e128089052fbfc2301131dbf45847fc262f4e1c67190585a6c10b61f5b049da5b431e1316cf26bf7dc262eee1cf7170075c263f6ee708cb84c7dc42f51e709848fa1c234e131d993b10852e30e130a5f4d8485b3dd6124d7ecd84eac25d6131c1168046ac263b7e93094584c5efc5c01f3098ea496f75a61309a1041c64c262f4e1c673b188c82d1a82169b042d8e75c3eb60bdb049d95bbc2c1d8d09f60485e85f812e9090a5b82e3c103e150505d9a55c44d921ff70be2b0023d2139109056f8577da06238f10a82886c4156191098edf87975cc121d19058c8773c107a163d2d7fbb8263b3609bb051387b0c2a0a30870b9c87f143905e6098bdf954fcb5fe7e470ecd826ec2a0a9ed15aa0b70242fda14511c7882504396216a17c1882ecc562af7f10b077f0270962df70de04c2a941771dc0985588b82d3da1ec098e0982ecdc012091f6a048297d4811d409c25885c3c2a0addf0d204c793c2a0ad00974048597413da1fb758047a026158e09c70b4d85e6c39b6c130d804e1b442c1dd00985f082b85b1a1e00984c48247dbfe1c009a7c7857ec17f65b9f0bfd77fc63b7e150561f88297da7e21c117bf8c79743d8622c10ecd8566c3fb609bb0513a4fc42fba1c3d0e4185f15fd0208b90a5c82d24134255a6e9f8c773dc8c193f1cf6885f142fda5bbae1f8f77c4162e81d0fef8c5b9d04620a4eeef8c793c2f7e160f052f820043cba0a6d043682eb4157e1c110be2a55c42d7e1fb7058ba7ac42836161b0b3982dcc14d6152b43788550428a21e810558850d43eb608db0a6d826d42d36099b0ecd859543e0e1dc70e43826ec2bba1d750f3e88424167986f1c978ab3c4293a0bed322087d6ce8e2169b0a0a870ecd7623af70f1464bc614a20ab10fad8236c2d36099b0f838501c390e1d7544786b3c719e2a2d135d8633c63962c3310fad8236c29b6169b04cd8766c15361c3b0b6d87f6c12821e2904f882c243c9188f18f2e85fb414a288311f4d643c62836161b0b3982dcc14d61c4b5c1885773bee317a1058b8704d59620bb35bb8876fd7ae1b771840085d243d6209b10ed887324386e086d05d6851dc14eecd710a0d8706c2ce609730ad5851ac14d609ab33a39bd1c2bba1cb517456f5c63c9e17bf052f8247c10eed570e6b8c524c11265b870b5199debaae31ebf72b8655c74b62fe70f2b8c54151b620b7536cc82afc2c1e0bad0b5f95f04e3b6a4716a38878bd1a8264b120188766c3fb6de71166bbf9c62ee62fa51b93779c62e929eb10be28506c38360a1b2d86859cc12e61d73055a85ad43f1615ab0a35829ac16d6) (ReplayFast.packedGroup 6 0x1e1b0449a8464292593598fdbb0d64177ed558e1acc5a0c3d0617d705878508c17d216eb0b39829cc2d8aba58faacc83ec4a0a8068eaacf1245fcb19559853985dcc2ce61f730b1585bac2ad65d42ecacc513c3a1a0a4ef4acda75d82b2167305f985bacb5be162305459b49c38862c38e0acc7c2c12369068ff2cc7b5c2c1e0be97d2c874343c3e80690b39829cc3e160a6b048dae96441f62e114a3482f7bf4b31e1f6e2c6e96613d61deb0eb987dcc3a16140b7e2c629662b960bcb0be5859cc3ae60b7305398742c1016fc598424ae1642891dc59c034859cc14e61f0b048d883ed20d2093eda2cc507cf9be0a1eca2cc5d24144a2356d22cd477cdfb5c4598b4d82e1b08b38ba90f0faa16370b308010a98824c411822292d42cc7edd60b1c85984869997b10b316c54cb485e2360b3ca9904f2857943bca16c50f2b87c3c161e140f76cc9df25e7321c0f0486ac6c46fae4c7f0afb871942c0a16d9206a85e84e56e0b510efc82d0c1446488525e2958348901f3998f02ace67c732d3998ecd8566d7131e39985fd87b1c53a20a5d7eccc7a4cfdbe3eb10b599d303db33c0990e0782435636237d73f23931fcb5fe15f70ecd8569d9e32533f1650858142f421e0f0b4982a4ce56e623d05a882d0c3bee1e5d0fd182cf417fa0ae30efc8d7ec282a17ed2f506ba6610021749048693adc7a1248e727638cf1c2a621f491f5082ca49f6a09210f4082b44d1261e72e54cc2efd413216830f418737c2fae0b0f060282fa53132dc997a4c870fbb933090d0a11827ac89021d731c069e603e933d899729482ecd846258c70b978766c2c0a8d295c4cd477cb3bdd899d5d4a6c63313317a11fc482d8414e61c3f0b39a06042dd61f3f0f068508b4133eb190b077026677ce51df678c7fc6639826c0edf8cc783494de6a3f1143abc667d965adee78ceaea58e321d9b205f93e8c381e16051e84857db8e335aff53348283cf41e1c0f4d8cc781540d1eb19f08c85e85e6320c057cd47cc6639ae0bb36e8c85fe4561271ff04dd85f1c16ae08a52baf774672ae226c9056ba06042dae85190ecd8741c2f8ee9193ee3af4a42baa0974c28cd631d4cd209d705d9b77055701e9198acd826ec3a0e17c72e73825057a52a8310f9c78466d606c118d08cc238cfec1c1198400b99a5d3d20c010aa0adfa439ae0bb36118a55c5806299690eab8275cb18e1d9b0acd85bec1282ec19195487c2c29160a8b0b39875cc3ee616eb05f58506c3cd6171b0a498224c9cc216530f19af0c41345ec198a248212416ae14710af8a40643e16148b0545859cc3ae61f730b7582fac28361e6b0b8d8524c11264e610b29882643c66bc30c80cc5d24a91e1dc90aeb87ea417e217570e3285f643e8a0be325138826ccf4e1e28dbf4c2fa58fd1d7e98ba4877242d220ad1051871fa61002174905d9b08c532d2144904248230428e2c5e90b3987c2c14d61dc90534828c42fe61ff304058502c12e61d7305b987dcc2d960a1b0be5877ac2926089335a8939843e49c5e98ba482fcc14620a6905689624c3b91e9e98400a47a439ae0be97f7482ecd8462fae8c8f4f93a417d2fee905d9b1ba50dd1fee98400829ac3cd6156b54e8859cc3ae61f7305f98242c291617730424a6ba43d01c6e98e3c89ecb0dd308017d74e55c43d029969657466ba62e921df155348772395d314490424877c43fe291697e74859cc17e61c0b5534875c3f9d317490f8587b2c3b921729553487fcc10161d7305b98286c2f9663c0f274c20041766c2314ab88755c3d0214214cb4bfda465521f0b0a4582a2c2ce61d730fb985bac28361e6b0b8d9c583fed31449042482d5c10e215f10404877c43fe215d70bab9498438ca09410ba49289c2b3216d97eb4829ac3cd616730eb98506c29161493044987724394615630e3887d145ce609d6feb4c797522d209d72c638766c137616fb0be382ce43e8abd29057e8558c15ae4cd10449a08c42e7a288d0aee665a61216170b3770859cc3ee61e1b0a4992b84cec19169c0b485c2cddc21f737e18605a62e9214490424871c43be21dc90f85859cc2836352d0449857742afa2ca8f334f19a43dada669ad7f88feb8cd30be96934619a610021749059087a04298264df05186a9a6100217490594851c445260a30e934c781414befc691e84aaea540d20bdefe34eaea540d222a74034859cc14e61f0b048d883ed20d2a4694a34d72a49d8e5e8ed234c79742b5e1ddf3f2396bfc59421d9b0ad382a4c2d261fa3059e82ff42d3298a8c834d6b7cb1ce2286d034d477ca9ce59dec034c20042e920bf30485854c412621449042482ca41182092105348b0432f53090b0e85859cc3ae61f0b0ff996b7b77531e5d0eca82e5438ea1f9ed5d4c7e6c552e2ae6c5d4c79743a320b190b8c87c642c6e1d8f05678573c3b021f810b1e8555c13ee0c0505f4a27250352b9a97cd4a16a44d2e16051e848723b0b53160570e87e6a6176689a8dcd4c2ecde35289a958d4b87453952168ec4d4e55c47f11f1a9e0d485a3b63533087134b826ec296aa1017ef8706a6294a6370c0d4c5e850952e8a970e882ecc2c0a168f4e5485054394a14a51f588766c137616fb052387a9c167217b565548753c6aae58c90f4772aa63d26209b0f1482c7414ba0ac70b4d859ec2f4e16f90a6985da4da62092cce54f52a42ef628630b4d8799438ca096532de752a62d0a38fb0e51821c54b021492c254c513c1222fdf150808596b31532897059c7a2a629062897325f722a61062f1290f27ac2a63cba9f290eca82e55415377a70fcf854142c222a9adf94c2844120a2a9acf94eb4a43a2a0bdf0f8685845ee531e5d397a8766c2b3609bb0e8385f1d7a52fb2984ba879d556521fc1053e998fb5653d3290b9c876841281f3299c478538cdb0dd3298f2eaf4a412ea1e750b9c857542ffa0b3cde94dbbf43cb9dd298af68d46b3a53a9290a0f7b4a752521c3ed694ea4a417bdcd2984f6afb431a53159b0ecd9fb7c7d6209653160794a62d061e830529871fc161e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fdd0fcfa8f6428be14750a07824e42d8a0be94cb485124135e08715fe88598c2b09ce05ccfca87e56c09f6058b54929c36c0b96051f4887b5b2c0b78bf0f6bbc4a417bdc605d4028248c2a4614530e29853dc2b9e09df0eae823742b2617930e898506c143616730eb9829cc3e1614eb0ff9827ade80a08377894aa4a42c7df40586028fb2cd80e95d90b1f85e847f121f0f7c02ef4a5700b0b497fe4822e44042f308d402c7edd3ff1c8058b6282fa4b87ee3f9515c881d4144616230b399957c14d66c68dffcc7a64133259cacffcff7e42d061e83052982b3c39be1fc30b75827ac2ce61d73053987c2c1436c3f90418830147d96ac390e1fb8fe4161e714734b996f74c40de3f98b628fe2574b1c3f98bebbc4a5da51fdf9f4fc87fe4180a99f962fca37e594521ed6c6fcc28bc289e0ad71f489d8c4a6be170d2837717e6296ad9f90aaba5184610dd9f9a8efb33e333f3f1f90f2e7a7e63cbaf8f9727cb87e5e3f31d9505ca8735de252a0a8f0fcffbe543f315577894a51849afdfef9cb7c85e84a3bed6f96514a08c5edf27ac10f2b7dbe62d8ab4514bec75be67d220ad6cb7cf6be41312513f05abbc4a55cf21f0d483076be715f21e5778948703c3e1a78bec57cc5b152ae29969351f8caa539f214b513649cb1cbd1e59c5216a95ad339f3acf905ef7b3e639fa0ac2d67cd0b7cf17dccf9bc5fa33e63e1a78215e94822e4b4de1d56f27cc763c2fde1f577894a74a3f1f3b0f90ec785fbd11f217f705f485b158db188f9bd60944fc155db0f9eabca21e5a6f20a5f77bcbd6e570f2df79513c827dbbef351df3d608703bdef3098905f485b15846295714cb4a1b6500d269875d2cb3d64289216737e748288c2c460a6b0a758246cd6a24b6734d09fd7ba6f30a5f7ebc8c21d06f214b55f3c60de7eb72ae78febcc262417d24d7f7abcaba642d8a90312baf856bbeaf314b55c3c9e2fbaaf317a15b3c8297d82f23f890539879cc2ae6177325e28cc44a04a167304b9875cc3ee6141b0e758746c2ad64b66e0bcfd9e55cf230875f3cfb9e4141e1d0d309f7b9e7beb2bdc0d73cc513d9cf31c0f289f856bbecf39db91c086d9e6f41e69d71fc4935fc14be160f05a487524d2ba15af3c10af4a41782519ce53cf22a53db2098905dfa6f6414be1e4f4e3c689e6289ec1010f08ada03f8f3145f0f08b71e63a1a4f7ece3ce46e42b7e6b0345dc87eddcf7284795c3c82b5c2f8a1d0d0f08beee308f3141f0f08a6ee370f388796fac761e610020a730af987c2d90f3d7e90f40621e6d3aebfb90ff2883ec1236171b0b3987dcc17e60a8b2d6f6fee7d2b23ecb0f8582a2cda4e16730fb985bac2e367570ebdcc5f143c22dbb8f3dcc5e842f8adf5905babeee63c0adbb8dddcc5884a4fddbb9ad6b9225b3773141f0be287814d0fe4896c5dcc7b5c1002adb90a30825843f6e1e810ab9875cc3a361e1f107da76e6df8a4cd535ea6b6e63f6e1e1f74dcbd6e72ab248e7275bb62e47d96a5b9d15cabce50b73167304959221414d6091b795c7a6e63fca20fb048d8746c2ce61d730ab9a8ae32373a7d9719c85e852e72eeb90f0882b5d0462b8b90b6b7bae7057215e50ef2bf2e58d72f7393d60ba564aa7e1e110eef71ae72ab2a2b90b39829ac1236f7392473abce412564885795cc75cc13d616233bb2905142bb9a2b985f9858ad5e7182b9d65cbf2e6f5821e112a9f856dceabe0bb6d65cfdce4176617c5479cabf64f582159b29308766cb18e1e116bd085f7b7173553f3d60762e610021f0b04458522c1516167304b9875cc3ee6162b0b75870ac3cd6171b0ada8b49c14461d7d0e90878d35e731db578ec856d31e73aba93d607dce6f5821e112a9fad1632e7316830f418294c16ee17d7561c8508c387e16eb0ef5930fc2ce61f730f9f829cc3e16140b578c78ce62f8afc39409c822dc393e1f57469c82dd568b265670f029159b1a730a1f2d7f8766c3fb61d0705a487525d272893905d9b44e4283e656741207a4e613da762734b08597312731cc504b78d904155dd1398a8f82abc53de1771275d82c7b0273d639671c97d1ddc72ffd90eef7b8e616ea1e052d6b738e63c0a4896c71cc56bc2edec2c90eef758e6296aac39641c87edde0724897651cbf184398a16d70babb0b2416adca399e849e83d24721d9b2d7fa00e324731fdb05a4875242c0a248f3b447f0e615362d371b8185a6c11d26172d61cc5a0c3d060b770beb8508c2dd609eb0ef5912042ce61d730fb9825843e16092b0a059fd543b69c8398fdba7f65e07390397e30bff642dad9039bd0789385ffb25ad7401cc58142c5dffd9ad7f8766c2b4eedd8cfecd225d9fb2afd985d99cea39fb34a27134782ecd7852ab814becd6714a6cac228d3ecc5fe4561217c571cca34a43b368bd8cdecc28354cd21d9b0acdacf6317b37ac127d19225b67b31ed70486a0f6327b308650b0e82da347b31f9f0f08aeea307b317c5052f8793d5bb1ddd98aa8a37633bb3177118a07b7663c0a66a6d6eced764e28e0bdec6ecc5fb4154a17a8daecc2f7dabb3737f11fd6576628361c1b050d859cc12e61d73053987c2c3ed61ff304f596b7c602189d98fb89b32be3b308010a98bfc64126191d98ff98522c11d60aeb04f58ad84b5be0a432f2f67b66ccc2f4d8f76cc77142cddaed98ec78507cc27e0a1efb6ce55c525b1b6d9dd6c822dc3eae17f705f4b1b6728b286d98ae5a160514b1bad9fe6cbab6535b31dc505ab7ab662c1e0be9716ca26a500d216730539a4b679eb27560f16cfd5647f122107107d60b663a1a8180fe6cc20042e921eb104d88295c386e7ec7466cc2fa510b1f4d9c22c82835deb21fb7426c8787c177ea8d8c26cc5a0c3d0617d70587830159e623f88d46cc7b5c180a80d90b077c3662e9208150ed282e943b9216530a7693e6b01b33f8905b09a75dbeb3598305ef67d66c4f60800f7acdac0d26b1af5990a0857eb9eb308010ba4b2d64289208490ff882fc43d0214710ee487c2c2ce6141b04498524c11c67b60e5acc5c2c3ee6) (ReplayFast.packedGroup 6 0x1e3f7132769962e92a0650aba85e943f4a1dc90b2982644388614ed057a789967996df59714296bfc3b361fdb04dd96dc5fd01ec65840085d2438da0a3f0fcf8545c3c7e15af3a20822942d321d9b0bdd871ec15720bb90bdc82a443f061e310e118708411a2523f0ee478196f17eb398d032c20042e9208157bd2823443ea21dc90aba87a0439521f413f3a7de9610021e311fc087a457771e7a584c985a8cf30e1464c3d2d2a4d174a16bb0add85a6c2f360a9b041d98433174b1e5d24699d7442971d3a59010b4c23274b095d0a6178e96caa60bb30f019258b074b1f3505167f6963d7eb5a50e3985814e7ae65272ef182d24d2ba0baedad2c780d850a90450b029225b4b4b0b1762d2c247d0b4b1dbf4352baa15bd4a0825276fb2693534b0a73582272696991e44df3d6f8766c17f60b470433ada946e42892528c7854151d49dea58f0185f159c71eea584f6b73135d4b17c50a829225b1d4b44df4e929eb7b6d4b0bdb0a1d85a6c10b61dc705d39f95b0d4b8f256d52ab0945c01daa58be2a8a95a549eaa5bb33b22943d36159b293087475be49d2a5bd60870453a4a159ad152c27b4f5820a9b0acd85a6c3b360ac70a2e82c743a3a1e930b1d82cec10ce783f0f148534c3ee2fa450f7a9eb041536169b05ed82e1cc78dc8a58f499d99c1536159b293085a6c3b3617310a9d858ec10cefa450a6977c9613361d9b059887cec4422bd24c792fac94299e1ecf0aa782ecc3c06172d41188713d124a08950fd9851cd2249eb25e592b13151a49cb25d992b4c94e60e8d24d992d8c1d1a49d325c192826cc112a1fb30a39af893064b89250e08ab4937a4b163b0f63a19133a4b1d9b0f619e23b5a4bf5255e12874fb1a4b1e0361427d4963c06755f52628a3ddca4bc4451f43829ac3cd6156b0b39875cc3ee60bf30a4585dcd6249892585ba827b59849b1259c08abc63a24bcfc90feb644963d2681255f128563d384981258f4987fbd3849be25cf128247dd5099e258f4985e85644a14250e92852dc2d3e1d9f0b8f8780c2e5afa2567e48235bf44b24e13f0493adc105e156f05a8a9f24f58268b10f3d6c897d84a1e92e912c2a54142e178f040f82d7c15be155f5e12c780c2e5ac284ce12faa15d84b14d35612d209c10cdcc25e9e287ff5a84a1e037ce2750962e2e1dbf052f8780d178ab82522bf820fb704bc3c5048b8707c2f3e15b70b1f870fc283e084f6e6282b5c2f8a43bf0535879ac2ce61d7305f98522c7d96b7c56fac8a745798ac2c4dbe2c5e84f582ec01054d8566c584e0a2f0b4d8766c2a760ac70b1db1914b51e145cc5e2c513db2b21e113f9f74f16162e1ebf0b8b8247deb89c3c58e8685974158e1ec70b4d8766c15361dc70e839c51c927df5c58f2eb8b15958af9c544e287654172afc790fcf7e7163cba1e930b918228c3c7e433f0e86ac913138be1c568e28573d8389d1c5e0e2b6b142c7de1c58f0cb1b14109dc1c58f2ea6b142c6e1d8f0fc787e042c7a144f6cac8735453a21d9b0f03a89e42aae08b55f9471b163a1a4c3f14e88766d23a1dac5a61fa0b63358b17c505ef87435b251cac58f2e87a4c2b060b83051f874356061e2c58edf8593df989c2c5aa9f9eb04446dfcc58e2fb5313798b1d9b749c773162e1ad12942628766d3da21fdb0e8aba4e41691d4c58bdfb9313298bc4590e7d79316960ec284d262c5cb414edc4c58b9682c7b098b170d3b3391f8c2cb9d8c5cf22b551438760a3b0b1d824ec2d36099b0ecd8216c170e0ac7057d8711c2d4e159b0ebd8719c2cba145d050685c343a1a1d1d53a285f1414be3720d3a2deb043cba1e93054a87654172a1f95050b85adc2f1e1cdf056f8277c2bbe0a3d0e6b87e7c129a1e4d0a69830142c921c490e788768c3c5a0b050ff19fa3c57bdd5458f2eaf9142d360a9b0a23bf9143b2a0b950fcaa0515c28a094d0bc387e1c13361d9b0b6382cedcc89e1458e2487dc466e60a2cc0a2c5f14e2e9fe45bd60bc9137c8b153b0563b99133c8b0bdb0bed87f6c2d36099b0ecd870ec3a761ec77322f191466e6145ce322c7dc5bbb18645938585173f48b1e930f29857b4ebbe0b1d0f1487a952e118a458556b28a3e48b17c51b906c91740621786e922c7d6c158e34c0f122c2a6c2b36169b0ecd87d6c2c761cb17b0282ac3d88b0a9b1048b4c03988b16050e97631163886ba84fa22c7ffc287e147f04d6855fbc88b1e5d0f61bb3e3888b887934eb8e043f08b0aad0f2b6e116121aa8450be2ba116155a160ed422c2ab43dae7ab131638583b608b148b1f65a4763208b9a8575429fd2b408b170d2f9870116141a1fb75c3c7fe163826d7850bfc8301485be9784d7c2c5c545c022dfb37ed7de1616ae1dc52a7275e17db0aa784cbc2e1e141312bdc0d3c2e1e1413128120c3c2fce143b36163b0f638219c5c0258c7052e95cfc9b0df3858f2e8566c3a0e17c75e94ac9043cea097526c387b5413aa663ecec2cfe252bb1ed85850687435dd0a1e0505df856fc85be59830fdb8787d10f2da851fc4ae617af72160eecc2d969c2971998584dd85f1cf042bd2932d3626162c760bfb0f638219c392a68c10592878a4102a1fa9058e851942c6675def742c5c54112a2e0104338519d6d0b1d9b0bcd85f1c3cba78215e94affe30d0b09d775428795b750b176d164476a163c3e69d6cd42c5c54fe4dea858b8a8b8042f4e08670e3385a6c3b36085b36af78a162b366e5f7e1c70a1794f209b30b0a854542e2a08951700871cc3f661473143185e9c3f4e08670e3385a6c13361d9b042d82f6c2d76087b04838789c114e1cbb0f3d82bec2b3617c7049db1814141ace05041883014121a1e0d7a82aeea43f6e15bf0f27b1c14398a16c53c5fa38e4381dc70585dfbac143c3e95711fc4b57659cf1eb05d76ca65a52ae2930504c4944fd60c215aec982c7975abb21c0f481882fa59eb20849781485dbc2be216d90fa2962843a71f5058bd0be4143c9e51df05ef794161002c0310f40bfba522d1f9058f2e87654172a1f950bf78737c13be)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x159b0be39477d7a529135f3f2852e3c26b080134c38fe25ca0aa89537186f8d63b366fdaef1acb80410ce1d9b5a4a6b8d7b46a0b170b278200532d2957161429a61c7f12e505532a9e985512a1fdeed1ac2c5d94699a358a049a09bd46b1e9327e6ad253946b164f4a4a628d65c02ea8504338dc54e28d9235ce1ab88d62f8a1dc50efb708d7786a1c6d05d687f7b786b1c0f0ad68243b386b087704008593d850a99694ab8a89554caa1f9f0e07821b4175a29cb0fef9c76caf82cd711f658506c38360a1b0b0d859cc12e61d7305b9873cc2be6160b04c587e2c2c96154b05a58232c28560b2b0e55856ac28d60a6b05b5853ac1236149b0a79827cc14161e8b0bc585b2c105608ab04d5821ac3ad61f6b044d87fcc179614ab0b798712c2a561cb94acaa6d5595aa1e8162ea8264c16c6dd950aee87a8ddaa9c5d58ba48594d53aa1dc90b92823b42d22727ed4eac5d243e92c6d5536a857743ec6f6d504118574c102a09a50ed285dbc2b5e08a5578a8766c17f608671d8a7db5616fa1d7d736a97d45e929e6d5854c9cd434dab095d108b71b562f4a08d112a68aadc12ba1d050e6c8538df529cad5840085d2428420c0147aa8594c2d46a8d50fa485d4414126d410f06af5542c421e217a6a85e947f01f4d5ca6a87d8c422e15dcca6ac5d243b9a1d692fa8a7d6439321dd30ae996245274a0822d46ac5d243b9217250476a311417a608430aee87d543ec60a3505c6a7d5473c2eb00cfaac20043b863a8b0590853f31eab17490b198264c16c6ab5575aa828bd76aa1dc90494b2d5376ab17510504a4f6336ab0a0d70307ad563ea243d0d5aac7824824dcb558bb7871942b5e08a5578aa22543b367ac104a09ee84dc0224b6deaac5d243e9217514a0a7b556100217490fff87a0574aa0b550a6c828bd8caa176f0e32a39543c1aa9550ba082b0585a2d878d4aac7af43b86d1556c3c82195c629d155840085d242f420b410a26856bcb5c274413fd487d2412521d9b0b1d98b9b1cab0a2328d0874cc2c6a0815227c877334cab090d57ec71956174a0a45327c8205374ab3d0910508230c87a21c0f0411850c411a21c3114e5852f4117af394d12ac52d41002c2854ab8871b42b5a140f38988243ce3b657c166b88fb2c28361c1b050d8586c2ce609730eb982dcc2be61f8b0b258552c169608cb0ad5851ac14d6091b0a79827cc13561f6b0ff982f2c38961cb970ca858cc13260b634acab76542bbad39510508230c3f4a43d104118a62c286208d10e18852f4117a1e8179cacb5742ce21ec0e9cac20042beecd9505fb82e943a0a24d753149a09bbb2b095d1d829efe43c1a0a42e6cac7195692a1d9b04338b804f741959584008855cc51a53271ed3828e57e32866948ca8300521e21521460a87a8c2d7a7bc5051864657832a0800f0cac594c39a6fe94e0cac7a045b4ed878ff4af0a5417ee35f10e82877ddf52a09a50ad2857dd0d2a1fb31700a225410ce1d9b522c61a57e52aea94fd4ac5d24102a14450b928db9bd52b09a50ed29fea42f42d878f94ac20043c12f3290a2287c8416ca5c02e14ac7a4d692a1d9b05fd8219c5c0214d30b3287254114a1df6fa4adad443b99b4958acd9477d330994958400b0a1532d2957134c385eb42b5a3f89728287efd512b080963f487a03112b1e93054d8566c2d361d9b0afd8219c5c027d40c04afc4a439adff158b62a55c42d8aef14cf8afc4a414adef159364ad1435e2b5cbf0f2e8566c3fb609bb0b7d85f1c5c56eb156cc2822242bb20afd14448eb543c91eb158f2e8566c137617c71715b6614167a15d9172078c562c3a1732d18af8e65c50a1d9b0fed82aec137617c74414bfa04169208b96cc2b4e936a2b141f5ff287d5b2a2b080105008540411c22690c28ac71e5b22aa9e566f276456398a176f0ad787194114adc28c48ae8454efae09d77c22b4a9413dad8c4d08ad225c2c1dc1158acd8fa44d361fe158f01906ed8509de158f01b0a14155a14ad04eb8783c3822ac14db0ae96942c1dd6158482851e32c2b15b70486a9694295a1476c30adeb042b3652610ecd8219c5c0258c73fa5728563d260bb10bd8876dc169222371cc5b9f2417b614ad0b9685a6c38ee16770bd3b74a3582baea54822b0a13182b08010f4085e442a420a30ca0ac5e441461e4158ee385f1c3f8e169b0ecd8216c3eb6163b0fcd9a903502b080105f49a61cc8ce1448d80ac301417d2fc58c80ae00541692518f43d29ba3b002b0bdb58f2820eb7fcb1619549477f9628123076cff2ffe158509efe58f01a29135fcb0bb30f01a55650462c804dbf2c20042a422316cbf2c5fc416d1e7e5dffc879734fcbbbe520989a75c7f12e958ddf2c29ac3cd6156b0b39875cc3ee60bf30a4585dcd5bc9d3e58a7287b943bca20fb1e8b8746c2e361d730fb9855cc1516ade59fc496b7b9bcbb5e50eefb7d65c0c9b5e5c16c828bcd3621d9b6fac96bfb8bcb1e5d0eca82e5416be0adf0a2fb71e43f3da9e585babb59414be171750f26c7962d36179b0ee3856ed1749a1e58f5f878bdd2ca69b10ecd85d6c2c7608bb04bd82fec168e14c70f638219c3b7ea7654584bd3942f7e1e937032af394f7421c950f2982a943d7216b9221f878a4e1567d750a5c872742d7625ef16f06f396282a09650f329ec9c3c52750343d2945abe9cb17490f4985efc82620a6b0b35879ac2ad6167304b9875cc3ee616eb04258532c3a3617732d6fadd94134a09650f329169c29a61e290e69824a42ca61dc90bb19249d3eb2231705226dd96f742c7650b1982d0c9f4da765a53f8522b8ecb15f90f7c8725495e20b510b5082a942ed214e90f188752428ba0a9105ed9e4acfaea2de0e1b2c2a6c3f36169b042d85aec3f8e8ba4f6b2c7b0c145e0a3f041f87e7c2a2e1e3f44148766c3d0e0867170085235c731b9658e3c8961d52cae965a1bf82fcb52cb41312ebfbb00414d6166b0f35855ac2ce609730eb987dcc2b961f2b0b75877cc3a961e4b0b958746c2ee61cb97632b6995ac020a3f041f87e7c2a2e) (ReplayFast.packedGroup 6 0x867502285a6c13361d9b0b5d821ec3c4e1e7b0acda5f236c9b1e57147b85f158c9a8685244b71936f582159b372fa2453749b152d690687b5b349b160f0b8b821dde499ca4d8be2870459429f24dc18685efc162ec24d0b5b85fbd7319c24ddbc6822dc3b1e0a9f6a26824342c1a1f57050fb3f242a5af98d3aa9751371b1a1f574226b0a154b4a7552c226c54b410da0bad0a8f82c7cba02308f14f78588c711e08c50fc1825bc155ef78d0f02abc543b3617bb0e3db3e343f9e1c6575ba73e3638f20ab937607de36112acf0cdbc6c20042e92b98d0f58876c42c6e17770b00b56351b1a0a5770fab0a1410da0bad0a3b829dd9b1abd8d0e6287cdc166e1e056786b3fd37b1b603b5bb89a77d716243b52b5a73636178a0b36c6c6c20c59f92152d4d4675636121aa461052ba7c542a5afb0d7cc6ff035dd49b98d852fa3c35951a152d0a56a9a341062e5251ac3bfa354b4a20f7053f85f150c2afda4ff46c79743d861d19058c85b3c107a163d05278723c2f8a5aff0b028766cef9da68d8f2e85f15d51a9a8d058c85b3c62a19a8dd2d2bec33d51b09d70aabb1693951bd20d0be2b5235850a086d05d687b5d4caa1cc57a46a4234469ed30d1343853bc2f5e0a056786ad7d3e91b094f59868753ba91b1e5d0f498760c3fae2fdf1ac3a9954140a15e50e62827bc65a21c6505488c77c2f4248e70a9864237850a0bad0aeb8d61d4caa152f0e628581439de1faf5f7ab3c36dcbeaf14c786c24352e1a152d69068cbc32e1b1e4f0edfb0a15361a90455c227ec37bc2abb0d853f852b5a2499b0d8edfb0a15161a1c11147b62c36a4c276670f6b6cc36611ed30dae8089bbcc47a4e8138c08588b061b0a0d058b85efc3b7eae0d0b8a8b804173a1d9d0bd387e9c10ce1c67614285a6c13361d9b042d852b4170e1c470acd824edfc1a1e5d0eca82e543f2a1fdd69128797c129ae145615a7f837bc1a1e4f42d277836fe96094f3d60a6a135c1b1e1f0f27b98331c1b15bb0ecd85e6c2c76083b38ba7983614beca0cd306c24ece2e9c60d8afdb683417f5fa0d856387b1db41b169b0ecd870ec3fb67174e506ffbd42a5ad20d0be2a4833a41b083167e4648363f6e1e055f7a68836398a176f6606856bbf81b2e0148229e59c10cd9c0dae3897f048ce21e28e606c7afde6ea0bb3058ba7fd42dd21619050c82f7c3c06164f680687b7428a614f70eae8564c106e1f0f0b62a0dd3a01be00d567a8203bc01b800d561c82ab4161d800df422bf1842c1e16c57efa67fd7e5ea86f50b27b3fd617be1e0369fa87b74124615230a7b8757411ba15930bc9820ddb7eba2f50e898506c14367c810b39875cc12c2a9a4e9fac717d6bea09890b6282ab5f8c2fdf5f6faa9955fe2a77057b7c7b7d6100217490f58826c590b20a56dafae87d414ae1c3770fabf18538f20bb7043682eb55e2a1d9b0b1d82cec17f608a568faa77643929d1f58452b7764884de1f58a96a585343eb160f5f7a854b5fdebc5a57f0a6fbd681aa9c790bd0821b4175a48e74aaca9bd42bae09d71fe3a16e42c55a6f5c91a857954b7186f5856e85b74387ee3a50f01ab0e42a5a0aad62d282c3be5eb08310adf8593d99ea0bbf5e7a68bd62a5a0aad36a9a96943e1dbcf5fa7aab3d4101e1c1137926b3d6155a6ddee67ac58fc2f3ef4f5ea7a82f7b69eb9775427a753d63c06efe567e4854b56c2ade14c27ac22942d329b750e4a82995feea3e91054d8566c2d361d9b043d858ec2f761e29055c871457811ff758a5c95a842d761ebb0f1485a6c13361c5105dd851ec1572bc08cbbac57ec17f6169b0ecd82a6c3b8e09bb1f48b661336eb1c653bd07add6114a7fa90e4aabd64f581f375da4a8766c2c7617bb0e3d82fec6b42dd74c1badbd4c283629a54ec2775d63d2608a50b4c87255d46a1c65053282ae43c5217b905dc85aa5c4ea17d30ac2af4a4a4ea177accbaec5d4392aea350532878a43fdaf274d8bac7a4c294a1ca50f148d74582eb1f0d5ff285844396216d10558871742f5a15ad3c95bfed5df6a1df50f4d87e6c2d36099b042d85aec120e16070fe3af4a414ea08b90eec822d3e4eb1f0d5ff2871742b5a516af13ac7a4c2d320bb90bdc85aa42fa615850bbd87dec2d36099b054d87aeca3be7cd0ea3af91d519b1947599aa904c3c8eb413119aa85e2388eb1ebf1ad0611d67f12a814fc3ac216c3f8ebd28ec3accaa4115a1f0b0b398506c2926089305b187d8c98c1907584568fe24d30ea9d155348929bff6b14db0b1d872c50f0248caf7dac72c5fc6248cae7dac247def698fb58ffea7f93ef6bd7b50f8aae603af6be7b522bfa0603cf6b08955cc069ed62cf61e7b0b4d8266c1476d244eddac72b482620a6b0ab5859cc3ee6090b0bb98fe2428920a717f7468ed69d0e156ae1dac2ecda56983b5854d981d43a920b49762282255c489adb5842e852543f398db5856385a6c153651deeadac717db36a1e190f1b8563c2f1ef9b5cd5aacad50301d9b5852fb26d3336b16110e6b7a6d63c221c36d4dac78443fedc9b5848fa86d3136b08010456a65a52ae269871fc4aa253436b1e4f6d5a821dd7569feb5840085d25806214496bc8821235d6b1f0b0a45859cc3ae616eb0a0d879ac112614930f5193985445215dcdd5ac2c5de569dab5843ba6ad6ea7e14954810b2ad63b36159b28ef7cad73fcab2b58f8ab8603a56b1cad44d4872b52ae2e504e15ac51cc5c021d9d0bd385a6c17b60b87045382d243c9a1cf10f316d2d77c6a163aea5ac28642c1d94b58a96871b532d295714c5ab84d4111e1ce7445a662d617d23ecb389895f05786988b58a9685eb42b5a1c6d4cb4a55c5fe6a1f67709a828dbfe6b08010ba4bd4d43a220b110b8885b9c102e0a170a7387c5c292e1e0566b8ab8d428360a1b058a8d6842ce61d730e1d858ec2a961ff30b4d8766c146216bb0acd85f1c2f42b4955e94bff242fce08b904f3851642b4a3f80fa9af84d43fee140f04fb87815246a0b15429acd685f26b1c3b0b1d878ed326b169b0ecd85e6c2d76)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15050b08a3ed52a39d51dfc8e879732a3b1e5d0b088e7043b36159b7c8ec26ec3a0e17c77d94664766b421c0f0a07ad874ca4d891d84008502510b20a710f40874142c42f328e08ec76ddbc3a0ad6ff0ec28642c321e56ef0ec541554399e1d8f08828dca3bdae1de55a8219b9c3b1e0d650e638776c3af61d8f02aa8736c3b35a1655a858eb2c3b1e110e877987617e27892d30ec24ecca4e085b0e33974fb743b1fff7f96850fb343b90212c637a876104a5eded50ec704d6439ca1d8596a0b452f528474d90efc7b42f42c3ed0f0f82ecc2c9e0bbf0adfbb07523d9dc1d840085205a159ec1d8a5abd074180a99b579f67d0763cbad01d054a87654172a0a170b5ba6075336aedad0f088503b303b145f0e86b56d5c7321ffd0ecd8741c28e9d01dc9f682c5c100217497bf682a043d6209b1052bba6d5673216c53c13a51d58089f7edebf6b7d656731d7edf9f68783438be88792098829ac3cd6156b0b39875cc3ee60bf30a4585dcd5e31f3eda16face6367db08ad5c088512327db1f0d24238dc55c731c3ed8f2e879043c321d19058c85b9c2c6e1d8f0fc782b3c2b9eff2d05d98513c2c221e110aab827dddb5a0a4f6cacb26d5c7321ffd0ecd826ec1671f1ed8f278593d59da91ed8e2fafbb3c3db0831060282ecd2ddaf6ed5f76ffcb417bddeed8ffea44d33ddbe78129bf975fdd802a3b520987dbb62dbe5aa7567a85e7b2ddb86ed2d538203cc7be179ec376ffcb4387e09170adb858fc283e1c0f73e687ff412064131518a879ac141a1d7351068522c7d9685155cb2828bb39db0a957f9687e7b59db14b57936b95b414be85ad060282ecc3c3e15bf0400a83b429021f973ab3904c43ffa0903053591cfc2ce61d17057982fcc3c1a9514d076c717c177e1439416cb8194141a1fb70f1794dfcbafec1011f65bb005730a976d8ba48200c140641310535859ac3cd6156b0b39825cc3ae61f730ae587cac3e36084b0ea58792c2e561d1b0bb9872e5b4ca17650e72a28a42a26f7a51ea68270c11a20bd30a7687723cadb0bb3058baa5b5b2da85acfcb6eff945611b96ddff2820dbb2db1e5d0eca82e55bb59a96d860282fa582da0a950b5b85fbc39be09df76d6b179382dbaa6d0e2fa7f943ffa473f0adf82efd5cdb41310535879ac2ad616730eb987dcc17e6148b0bb987edddb5a3f890b17b8194141aec00d536c2fbc393e099f4e367c9b638f2b46d0ff382fbc2fde1c9f04cfb71b56a2a0c054e36771b7c35a17f6ce36c5b1417d29fe54a2c904c4501215cada36c20042e92cbad054087ac4136215b10f6485adc16ee14f70e80a46b417661c3752d685b153fcabfe50ffe8200c82620a574414829ac2cd60c0505f48766c2ce609736a3a8572c109614cb04e5872b4115a1e130a6c851dc14ee48750f9b871951309cbad8f2ebd6b4152a1d9505ca8285c39be09df62f282ecd1b5aedad6ed6c735cef4e2a9af6d6c30143c1a0be953f2636b7835a140efad6c56fd235a0bbf058bb16b42c1da5ad8481a7f938b5bf9ad42d6d0b7dc0c9f9ad860282fa5935a0a0d0f06b3ed4127dc9ad8e2fbc6b3135b0b7567da7c6b7c0ca598369f2a9f93235b098970d6d225c3ffaa2ace0d6fdab415ba0acf0e6f82ffc382648977f9687ff5455a1c3efb56ee2b42f7e1e4f052f8704c912e1ffd6d56b2ab4141aa314ed56c20042d02ff2d51568213b955be2ad31ef9fafc2f3e882905baa0ab3c55bacad5156d1cfd105282ad8ecd858ec17f60b470f63b0d952029acad858b850e5fe5a0ad70adb83014176641310f35a14543ae6148b1f656e2b62f7e90ad054a87e3d225243df042f85e7c2c1a703ee856ffcb4122d90ad8f278297c87beff2d26e0856bbfe5b14b551966fcb6ef4e6230ef96d2c0dac2a1d9b0a3d826ec13361d39046d877ec3e620af90e4a69cb65c02fad158a661cb615626b410ad4a7033b65b1615170087ecd112a08671f48b20a3e65b1fe51f658d81c764d932d8a62b5f3553a1a32d8e0982ecc3c06164f0fffa68b43c4609230a918514c38a61f970a2b853dc15ee15cf0ecf8277c15fe17ff0eae823742b2617930affaf8b43e1e0a194096820dde252152d3983ba0b4daa5812d860282435b7e9be2d8b6282ab47b4a6f535b988506c14361e1b6142859cc3ae61f730b0c829cc3fe6170b041b8243560299a2d8fffac0b415060a530acb82e5c16ee1f77056785a7c39be14ff05ff855743eba1d930fc987bfdc85a0b0f0b6282ab56f9aa8b1060285f5bc85b0989050cb20b41062f1290a969954cc60ee82dfe06baa955829c82d8beb83014121a86f4d816e80b43ffe09bf0f5fb9f33405b09890b6282ab56f9a1ed706028243417d20b61058b93b1cbc62afe4dbe6c20c5dfc9d7cd8424829c441cde7cd85efb52d5f799c7cdbbe4b30343bedfbcd848fa69342ff21ff90602a2f342f7eb5ccc5e6c79743d261e3d049e8560c3b0617830bcb823dc17ba143d0b8787f5da24abb0d0e08854b42f8a599edae6c79743d26aacd05ca87e543c2e09b70fee828f4281e80950e178735c2a5a14ad0be287045a44a6f1f0f2fb1835f41afacd6766857b429a609650e4a82294135dcecd8a2e82c750d9a1e290e1d85a6c17b60b490e78826bb0d9b1c5144ec7eb362f4e1c670b4d8216c17b6a60cd566ee935b99abccd7e66a0b35859acfc97e06870455d49c2cd85b3b1d33059b14e763a67f3362a22c74cde66c5b9d8e99dccd85d885ec43f6215810bc0828dc2cae1d374e64b3f25949a17c505ed85f6c3fb6172d0a5685c342d36099b0ecd859dc38ee0a070a2385e9c12ce14070bc38599c17f62e0147a685054f7421d1d2383a0e931e9b1e930e4a8259429a615ed351982f541299c74d8f2ea0d3416321ee7041e858f413ee1557614285f143822172d0a568c21ce94e1d4f47068253b069b1e5d74a68224429221c910e7385d9c2bce17c50e0887cc43eb608db0a6d85a6c13361d9b0b3d8771c28f609bb2fcf7a537850a14ad5b269df5d582a160ed8a6c58542a2a1473170085e9c3f4e) (ReplayFast.packedGroup 6 0xf1ed1700a6a15146a17a70fd38219c38ce754b0b4d8266c3b36085b614282f6c2d761cbb0acd85f1c12761ffd5c0276df63ffef57d0a5b855dc3a1a0bb30f02bb5f4386e0be93cb0af5f586fb35a10b1dada143c75bd7dcff287ff5567aae6cf6bec28642f8af1ed623ebdc23eafb897d13ee6d5f62e2e091f13ee871cc3f8a1e0554be615f612ae14d705b38295c106e17d744be6a5f7543aa61d1ad0625f63d7ec17cf8beef4a5aa3a09750e8aba4642baa7dc6e0bec247c1766987d050682f7db8fa08c5493e85b14398a1e05733e82fddbc6ac7ccf33ec2865643a2e010bd38219c38ce169b0ecd8216c17b6159b049d9c51ca27e5bdd0e57649f638e6c27d050cbd87384fbc87d0fe2bd8743e2a991cee3eeb1f41432b47d0b076b1f728fab47d0b0785f15ec39b47d84c4ae6f53679947d8b8a822545c02c47d8bd38219d326a1466dc3ec262590f9d87d8ffea4b7330fb887d04c482f7d90fbb9bd6d9e621f720fa0b15050ca62f4381d907de3deaa2f43bbe1c0f2a9f96bfc3b3609bb0be39eb043826e7cd0be2a36f54f7a08951700b40a5bdd9a7bd8f02b87b38f7b14390e09a96f5cf9a1c0f0be287ff482620a6b0f35855ac2ce61d730fb982fcc2916177346de878347d965adf0bd0a5db43c0aab3d0517636f615aec11d0e0885415076a281b5f10696f7c46ab8bd79cc616f639ae161950546e6f7917ab2bd5d5ea06f4123ef1bd0f8aa14d3e37bd1bd0f02a16b3a37b51df0acd8766c10ce2e017b0e606f6118a1d15058a8247d9a3a17d75e1e85e84a3be1539054d8566c2d361d9b0afd82b1c10ce42df75ee6eaf63d261e6d04b68775c2c321f0d6d6ebc4f410b9b2bd85f4b72f429fec2bd0f06a7bb3857b0b3f0e86b3ed51b6aa9dcee5ec2ecc123e94bd5a5e87cfc3a1af9b4fa5ec2c553179b4bd8f06ad4f4764d94bdf6d6a7bb4141af8bd058aaa2f3f17b98bd545e6e2f65c02ae1d3c5f662f63e2ad39978ee6a2f76c02093ee45ec514c3b3e0aff0eae8564dddb21e055cb682fa41766f9351ad0aa8756c022e010a5f8219c28ce1e0d0b62a0dd43b36179b0ffe8566c2f8e51df73f29e083b67b16c54d9ec297dd67b0bbf459e6acf7543a6e5f441462cf6123e843d449e85a0c3d0614ff0b9785815887a17d7060282fa41766f93d416c87cfc3c1a1c235a9ec5bac3bd616730fb9829cc3e16140b56f27e4f6162a35a10b1d8766dd27b159b0be3af4a5e051893d8f5fb44f3e27b0ac7589ed49d57a51d13dc61e82ecd8c7a0b150f8a8d6843876163b0b4d8766c2d76159b0be3ad8f519f259dedb1ed677d7a521d0d4414bb6b42c5dc63df91ea0b653fca1ffd76d6a4b742c5e1f6f0b02827158b59f23da513af0f57fcaaa1d0eab8b8053fca08670ffeb20a3787b09c505d9a7f959a3a1ffd496e85d5b187b17f90602a50f59a3a1ed6ca1ec2c546b42b4b57cb6710f62c32cd1cc21ec5e842c22983cdc1eea74438e224a6cc1ee20f4112a1d156622a3873107b51df054d8566c3f36169b0ecd8216c2bf60ac70b1d8219c3f8ebd2975ee828343a1a6b030adfb11d43d7e2e01550e8271417669bdd0b6b87dbd25bab878cdeefb6b43dadebddf8eeaa7746e06526114e8954fc5c02a6697ecca68743b8a09c54aee8301417ca17e50beb85d5c2bae09d726c38d55c50ce4130caeeee7742fae1d7f0e3f87cfc17d2ce1cdceec2ecc9b0eb6d9496e872bb53bb1e930f36825b55b69f1dd8a4aa408363bb8edd054d87a6d86ca169b04cd85c542a8e0ac70463829742cba089d5b6e870731dbb60211918b54736dbb1e5d054d87e6c2d36085b048387f1c8c7dfadd8a2295c9c1089dadd8b0887c342a0aadb5056387b1c2d361d9b054db547325bbca5d0a968240c826208030456872b412261e130535859ac3cd6096b0ab5859cc12e61d7305b987dcc17e6090b0ae587c6c3be6084b0a658522c3a361f4b0bb98caa5e2ba1e057aaebcd743fe2231745aebc3643b7ed75d0a1b8735c15ae16d70e86a6ad59f69d75d8b0c85efd0eba9ced4cdab17930ebbcd1d051785f7c2b5e1ddf0ee285c35b65acd28c5aec2d947eadf35df4aebc3643a0a48750a6c85085beb21dbf0f6b858642f7eb49d0b0882f843f3e58270fef7d5762e923f8954ae9e09dd2ba08150ed2877243a0a0b29243aadf941461e95d85b29038352bb08010ff882fc590f1f15d8ad285d243ffe41310501822b43c260a6b0b35879ac12d6167304b9875cc16e615cb0a65871ac3936148b0e8d87d2c102a1d051fc882fc43b9217250b298f5348cc1ca5d840085d25c73a16e9058a87c542c3235a10b1d8766c2b368f9d0ad2904c41406a89d0535859ac3cd6096b0ab5859cc12e61d7305b987dcc3816090b0ae587aac17d6141b0a658522c3a361f4b0b5585dcc102a1d050546bfc75413a17250ee482fc41092178905a0875c31f3bcb9d2098829ac2cd61e6b0ab5859cc12e61d730fb982fcc12161df30a4585dcd4739cb9d8feb850dc3aae0ad70e6b9477de051e39d8f02b7673473b69871fc487fc417e2d7e97f74776761002174920988280c14d6166b0f35825ac2ad6167304b9875cc16e61f73048585a2c2b961eab05f58506c3e3614cb0a458746c3e9616ab0bb98caa5353a1ff10a0482fc43d020a8d0ee4851c553a21f41534e820542e4a1ca90bc6a82734d3b0b6505d282e1492c216530b6985c4b353b08010ba49a61c109217890bd082d043d0216211f3382d943b4a1dc90e388741490ea14e30509bc365beb21dbf0bdfad277293abf2d0e6b65277093a7a61049f9a3fc17bd849db09887f7d6c021d3eec4ec7c342c22db2d718e6a2768262166b04b5825cc16e614cb0fa5b82763a0a871cd04ec594c134617630b897fc76100217494996a5c741442158905f887a043b921f410e5485e332e3b08010bc49ced414e22166c38ec502429c63f90dd8ec2d1c298e1ec70433872c415622e01618e82f242b524671751a78c76c96278b16e8e70c763c520a650a74b05d43929dd1dc4148766c29b6163b4396734763e1a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacc34791829ac3cd6156b0b39875cc3ee60bf304858522c2ee632a94851856b5b0faf0a30babad25416ae1d9b5f7eb8b0c2f761c7b05fdb75d3e147edad6ddaa41d5093990a38fffa708bc147af230f57ab30c3ffa27dd0ad687c35b0fab0230e576bc8f7dfadd837b9163c8e8262acc2fb91c20043ffedb230f4a856542ebe15ad0f86acc8d0d06c822ed91eb30c3ffa27dd0ad6b6275c5861f0d5b416cc8fc586ed82e991c7a4c3ffe16e9729182d4c10ae1cf70acf87b7c3bfe088f4641858642f5a152d0a1b879fd47faacc2f291c7ffd02460a970f3b87c7c3abe08ff0a87a25f42c32146d0bd6856b4176616c50eeb821fc12fedbb544da6048e3ffe8c830a96a188c284a08170a5b87fbc293e1ff70b0c85eb42d8aacc3046bb6ed43a3d86238fffa688c2aee9cc3059b6688e3ffe8a23044fa730c155d8a238fffb0df43d2e175f0e87bb08c2dde14c50a3787ffd7dfa90294e11e508c17adec238fffad2543b36163b481482f5c2d8a9423d661b6ed48262f4450535855ac2ce61f734c11c2fcc12161773483a7208e285e095f5561875bb6047b4954bba8766c29b6163b5d8e7008e3eb6b13d39d87ff0e2c1e1c6d052fb070d19061d5f756173f0e2c22a9b57790a330d7d86a1c363e1a1f0d7985c7c38f088203b0f870a5f6661a25f585861c6d043ab08d56c3a0bb30f2b9477c3c0a0a9b0acd85a6c3b3616bb0afd8219c5c02f5c34a5ab570c82622a491f657d70e118a1cc56f617570f116a41310b35825ac12e60b730a6587d2c3a0a1df70ee285a64114adec3059c8725429c6145904d28211343871e110b877070e2c521ce70e36a320b7d871e11044777b0f8586b61d44be871b417ee1df74f0e878141536159b0b4d8766c10f615fb0b1d85eec10ce2e016eba7ab0e2dfec2c2d561f7f943b560bab04b987dcc2e961ccb704e78b0e112add83170070b0e3ffe09774541823fb79871fff4b0e7730e3c228c82ce61c7c557dfa35a0d661c5b156985ccc3852fb2a0b19871e11051b7d30e14be897cda61c704c1766ff2d4cb4a55c44fbabeed0f2e87a4d9286153d0b9187c8c114614a30ba9a3d0ddb5a3f8905f4b0ed5296a1cbf67acbdb6590621e7f0ef7b10c5298a433ec7a1c50dc2c2216190f8685415190615ad0bd687dfc3cfed875575a9c76d9ae2feb50a0d8706c2ce609730b2582d2c14d6091b0bc5a24743bde09c56aa1852bd88620afb0b7d8266c3b361e9b56417550e3cdea54330538236b4a871cb105a8abe0c75c2ef8304118594c388652f50e5f7250e14bec17d0ad685eb5548694b50aeb8235c13aed875575ab35c5fd6a141b0b3982d2d123a175704e287815692a20835a4a8766c2c7617bb0e3d82fec10ce2e016eba82d5b54871e930418854142c2216190f86aee0c124a15250e9287f242aa6171f0e8fb61d55d6a71db66b8bfad428361c1b0b39825cc2c960b4b05358246c2f16891d0ab782715692a1d9b0a6d825ec3e4e1cb105a8b9e0c105eaf831d708208ddf0616530e2194bd42c3def8384c9917435f07095d7bc1872e45631f78384008594c1086efb1292379e0e2db21ef90f68b91145ef62cfaddc1c2ecc2d8a99694ab882afd5d6a32a97f5a85e842a0a83830b8a8b805bb060baec1c1f360c3b8a86835b417760e10ce9efd0a337b60f692a23d14f417360e3f5e174966b88506c2ce6098b05a5a2474ccc21caf5a4a8766c29b6163b05fd82d1c3d8e1cb10558b0c7416a21da90ad4824a5b5061c950ee482874134a97e4cf41ed2543b3614db05fd82d1c298e9974db41c22942d3278210ecda720c7cee3bd6c341f90557a52d89cdd41ffcb415adda838b1d87b1c6b421c5cd541c58451905ca838a36a25f31507150f0e36a25f3650716110a1b74a0e3ffe09ff0eff823fde906143ec141c7ffc293e1e9f05cfbcff3390714db0b1d949c3590714db0b1d9a903190717bf7a41f0ff43c3e1fff404187b7413ba1f970a2b853dc15ee1d9f0affa420d6ffa1d9b04338b80595faea1d457e6420e2ff20c054a1ebdca4106d80838adf82ecc3ffe1e05700187fe4180a09e54d818265c3aee149f05eb82cbd6ffa1d9b0a6d858ed2052dfc9384166c0fe406e90304488524439220a290af385d9c1162af850b0c87d6c11b614db0e6d85a6c13361d9b0bcd859ec3b8e0b270a3d8741cdfb609c75e94879d412ea1c150f0aac40d3ffa0a5cf481ed80de20616190b2ba50f3e207087740816c40e3cba1ef90b1c827642f721fbd059e6040fbc069e037b948255bbc07f7290a6b6780fee520b67052bb81942f8a9b3d711a6d80e3d261cb70be487f2412a61553046b820bd6ffa16190ecdac77429b6bd292c7f98083e4070b7571018505c396ecfb4f101e700c2c320b670a6b8255c2ece1657461e6700fc80689ad0e9b8595ca5ea14db0ecd9bf6c3b8a1736f201c224429221c910af385d9ca5ea1f5b046d8536c2d36099b0ecd859ec3b8e147b04ddab323c0071717058b89f7410eef3fd7a5e8593deff99ffd8f2e87a4c3d860ab30afe82b0beffb1c5f6bfe6dff62b3693fcebfec20042e92987d0f58826c4897eaa1d0462b34750afae2350be282fa50f0ad474f9fec52dc2b1e1fef44be64ff63a0e17c778be68ff62d8adbb4e1fec283410ee1fff5abea87f42ff21ff9060282795adfad1fd7cfe826fbabfb1ed920b3657f6154a1c51310f9163b8bfb1f9b7c3ab0d93f3fb1f0d0bb38255c29ae0b67052b8235c2faec1fd689e8795ba3fb1fff044f87c343eada1fd8f0fa07f383fb0a19497e607f74dfaf6fd13ee6fbf62c761e3b4f7ec766c2f3617c73c10af4a4fd0df6fd8f8685d9d0af9d6fd8fff857fc3e1a0836d37ec7ffda5fa1edd04ee87e5c28ae14f70ecf857fd95fbf2fd457eee1f43e1df2fd850c8781525f9d2fd8b27b8bf325fb17c5417e78bf62e2e0b170e2fa13f305fbf1ed170085e9c3f4e08670e3385a6c13361d9b042d82f6c2d761cbb0acd85f1c1276f804c27ec7ffdb6fa0b770b4f87bfde65a1d0d05d987cfd697a1e050587828642f8a) (ReplayFast.packedGroup 5 0xb150b8a870543c2a1e4f7d098590438521f77047ba1d8d78261656fd09c5c5db826aa130541af04c3fadaa13e109ac84c17febc130a1b6c84f1ac60c050e6baea0dfe5a9c12e109c7ffc3dfe0bd75e09c3015eac5dc138418ab04b3827cd630ffcbacf358271fff6a0982d7c11fe1cff5fb17504e3cba1fff6c0987654172a081f0faf82b7d16c5d813fbb18247c3cba1e934bf182a0c2b061d830bc182ecdfe5a0a3f0b0887c344582a7b50ecd8566d1fc61f2f0ffca958b1fc715f90f688883c1281d7e38a5aae8732fc7ff2d5541878fd6151c7e3d6b185fe43ff20c050f27879743d261fff4871878f4150615830ec185e0c3ea608d30bcb823dc17ba143d04ff87f5c3e5e798f0b0c8766c2b3609bb0513b04547d221ffd7771828fc3e1a64b1301087d6c11b6169b04cd870ec2cf6147b40f1858542a2a1ef90f1c85ee303c7eae33e58857e4154a38c114587bb8e3d8614b571148720c3e5a1c7305bfbab8dc9c6dce30b4d992c414ba7cb10e1d82c7483bdeae38a0a879954052a8e30b4d87d6c10f695fd0bdc878a43c720a3b38a48266c3cf5dce3f27185a6c3876167b0afc87be43a6209d10f1c9077dbe59e4e38fad821ec2bf61c954c7187ee5abfa1d38cc71c7a641372458ed471c70ec2cf61e2938a4871443c72df2cc871c7ffddec6169704bb82d7c11febf638b7fb7d8f757a9f63ff96820fbdec71fff73b187d7c17aef763ff9687ffda50616110a1f79d8f76c616410b2ba1d8ffe5aaa830edb6ed8e2e2e1e5d69b1bad8e3b2a0b95040fa2d8e2bbe85bd0a5aa73b3a6c7ff2d61b18707d46c71c137eb170d8f1906b2836d9e7f58e3c7e0a2f056b858654e5ab21cd6b1c793d1ac5cd6385dfa358e2b7ef5638b8b8593c3f6e0b1705d9b458b4ac785630b27ac58b0ac708010fff87c04142e1e970ecbbfcb5dcc6dc1d7f318539b62c71fb768b1c717dfe5a1dbf05ef821dddcc6de62ff31c71b414228c82ef31f3f0dff8627dcf731c26242d8a1ebf0adf8593c4fba1439058b85efde986152d4791879ac3ae6148b1954b718dc8c61495058a87c542c32179d0ace85a7411aeba830e6bb6a0d956ad322ee31c54b559868f236dda829ac2ad67a610b3987dcd30466130f231ef68c14bec17d0a96ab30d1e461ffd6c3e829ac3cd6156b0b39875cc3ee6090b0a4585dcc655275610f02a7e8c16aefda30ad767e8e3b8ae7a35d4185eb42b5ae2a304eb8575c2f42b83cf3d1ff68c2ede8ba30bd0aae8c3b36159b04dd85f1db309aba384338b80569e98ba38400aa7441092b3ed0fef9e98438e20a7113bd98e1bfb47161171516f68e3d261e25049285494103e1c1f41418235c2f5a15ad0a96858442a0a1f0d0e8f85c7d59868f230ffe8200c14d6166b0f35825ac2ce609730eb982dcc2836084b0a658272c3a361f4b0e8285abc3b8ac6a30ab7aa27429c6fadd4d1ab9875cf4a1652e351ed25537921d9b0a6d82ac4f9a216bb0f5d85a6c13361cfb1af58576505921544f151f828c38be))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd053fc9eabe15d27a1d9b0b1d85eec38f60bfb7dc98280c8262166b04b5825cc16e60b570a6587d2dbaea1d050bab85024cf8dfb938ba4b35c4af82141b0b3982d2c11961d0505abbde15baea09290bab8772429c6e61cc1c9c58643e1a16110f2e87a4dab2617230a51852bdbf92f2d156417564eccc2c59305e7b8b0d6d05c593b4b3992c4f162e4151700af4a5ba39e9938f2eb7a4dbf921e9904ccab20d9fa20941059e8766c3a6a1c070e8387f5414e9de938f2eb7f2559061d9b04dd8781c3a0e173904ec87b64167a09410aea90cc30d271c6d5f767ea4fda261dbf0fffa8a4c2d2e09770ba78757c16be08ff0b7fb358c180adf62d149c793c10ee1fff624987bfc2bfe175f0fafa924c3a1ebc1305ebb5f8c3ffed2830508850fb492709895f097124fa126d8930a6b830159ac5d893e6b183014106e1cd75849bfcb5b9860ad6d849f944c3cadd093841885865de261c410b0b8515d3e26ff2d7f318545b3e27e5130e737bc4e3cba150575b1bf84d8e261fef0f6fb358c3ff2c1130a1771c4ff626ff2d0e0f7ec4ffa2608c50b8a870543c2a17c50fe2b0c4d9ac61ff96e89be84c381e1e0341a670c4e3c46fa1304477f44f9ac61ff94e897744ffe5a163ece89ffcb546c5ed138b738285c152e1d9766b18301416cefe136e0e7944e3ffebe13054a8585c3d6e1f8f0ff78757c2ebe14df0f6fa358c2ff21ff90602850bc29ae16196089d99854e5aaa1cff09c52d55505be13e3f1823143a2a) (ReplayFast.packedGroup 3 0x16991abd82dbc29c69b530e9c852e428b21ffd126b66d4e2d761ebb04dd85a6c13361d9b0abd87dec29b66b410b828979c150983538fff876fd52a61e2304918548c16461d9f046e857fd9ac617f90ffc82014180a17e50fb282794115e08370b0ca84a42e25a95393ee8717d5ca6085766b185fe43ff20c0504f382d9c2c32ff2d048b8ef742c22596175296b94f94a60b9f66b185fe43ff20c0504178235c2c32ff2d0e0fb51843e1aea530ee285abbd4a7c02362fe9808394a786937f96b358c2ff21ff904028301417ca17e50fb28279417be17ad0ad6b114dfc3a088f0afb8795c3e1ad4538b089a59dc82abd2974c97114f07261d570aeb8275c286e17d74d6cb414c2f42b83d2823904c5bc61)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfa930a968793c2e2e08770fffbb34c3abe0b5f047f873fc2dfecd630bfc87fe4180a1d2f0eeb8586410de1dc54fb187c342c22ea52f669c79743ffe8353054a87654172a0a17040f87d7c39be0adf04ef8577c170208410fee828f59ac617f90ffc830142fca1f6504f2870bc39ae16194e76851b438da15ad0f8685844281e155f04d787714114a) (ReplayFast.packedGroup 1 0x164f040085d243ffe96d3054085ac4139208e70b1b852dc2d6e1e770abb85ddc39eecd630bfc87fe4180a1537052bbfcb42c3215b7554187c342f5a15ad6a2965b4e3c3e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| pos 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 65 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| pos 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 65 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| pos 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 65 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 103)) (b22 : f 22 = false) (b26 : f 26 = false) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b65 : f 65 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b86 : f 86 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 52, 65, 78, 90, 99, 113, 121, 123, 131, 155, 169, 173, 193, 206] := by
    by_contra hno
    have : (pos 22 ||| pos 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 65 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 52 ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 131 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 173 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h52 : (2 ^ 52 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h52, h65, h78, h90, h99, h113, h121, h123, h131, h155, h169, h173, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R3.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b22 b26 b32 b39 b45 b49 b56 b60 b61 b65 b77 b84 b86 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 113261241024556)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 22 ||| pos 39 ||| pos 86 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| pos 39 ||| pos 86 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| pos 39 ||| pos 86 ||| pos 103)) (b22 : f 22 = false) (b39 : f 39 = false) (b86 : f 86 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 78, 172, 206] := by
    by_contra hno
    have : (pos 22 ||| pos 39 ||| pos 86 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 78 ||| 2 ^ 172 ||| 2 ^ 206).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h78, h172, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R3.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b22 b39 b86 b103


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 122)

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
  (sz.lift (by decide) (m.pinC 60 0 (by decide)))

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

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R2.H2 := by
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
  have b61 : CertH5.Sinz.extAssign p w 61 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (60, true, false) (by decide)).mp ⟨i, (coord (q i) 60 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b61


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 130)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 65 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 65) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pinC 0 1 (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 65)) (b65 : f 65 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [130] := by
    by_contra hno
    have : (pos 65).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 130).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 130/2=65 by decide, show 130%2=0 by decide] at ek; simp [b65] at ek

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R1.H2 := by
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
  have b65 : CertH5.Sinz.extAssign p w 65 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (0, false, false) (by decide)).mp ⟨i, (coord (q i) 0 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b65


namespace Packed33Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 98)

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
  (sz.lift (by decide) (m.pinC 48 0 (by decide)))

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
theorem Packed33Bank.L4Proof : Packed33Bank.R0.H2 := by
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


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main (Packed33Bank.R3.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof) Packed33Bank.L4Proof)
