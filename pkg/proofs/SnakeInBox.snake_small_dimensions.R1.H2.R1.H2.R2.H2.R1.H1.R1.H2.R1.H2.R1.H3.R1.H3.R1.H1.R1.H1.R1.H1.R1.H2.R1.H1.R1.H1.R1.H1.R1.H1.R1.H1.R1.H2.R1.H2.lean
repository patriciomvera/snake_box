import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(59,true,true),(35,true,false),(37,false,false),(31,true,true),(55,true,true),(7,true,true),(21,true,true),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,true,false),(35,true,false),(37,false,false),(31,true,true),(55,true,true),(7,true,true),(21,true,true),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 22541666230281) (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 86321394720901))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 113809185431687)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))) (.fork (leaf 9346855575561) (.fork (leaf 44531361898505) (leaf 44531361882121))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378251) (.fork (leaf 2080595987) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 14698111123)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621))) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 55528894341157) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 125906229436549) (leaf 1368103))))) (.fork (.fork (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540203047))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))))) (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965))) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 34637770743823))) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61026049777679)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64324987412501))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 99517816152213)))) (.fork (.fork (leaf 103915996881045) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841255))) (.fork (leaf 100617327796375) (.fork (leaf 135802505322663) (leaf 135802505322647)))))) (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 17248559295)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 1613893) (leaf 55531042086981))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 118211393151111) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 128106595147913) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 51132727140421) (leaf 59929625468997))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 61028197556239) (.fork (leaf 100949364581849158054887438) (leaf 131405666967751)))) (.fork (.fork (leaf 114912858267791) (.fork (leaf 131406606508239) (leaf 122609573945487))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62127843434513) (leaf 62127843418129)))) (.fork (.fork (leaf 123709085573321) (.fork (leaf 123709085573265) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327672045651)))))) (.fork (.fork (.fork (.fork (leaf 64327135158293) (leaf 64327672045637)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 121510330785941) (.fork (leaf 121510330671253) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 65426781003799) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 123709622509769) (leaf 123709622509721))) (.fork (leaf 119311441666201) (.fork (leaf 123709622493337) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397276985583665217688))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726917660)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 69825364418591))) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 123710025212113) (.fork (leaf 123710025179345) (leaf 141302345490649))) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))) (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 139104127590573) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856913489))) (.fork (leaf 70926084186217) (.fork (leaf 62129722695761) (leaf 70926084153425)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 139104933028069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))))) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393785))))) (.fork (.fork (.fork (leaf 66528440295481) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8523833451) (leaf 8255332459)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16846315755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985951) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358772929)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4309287)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4358443)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4358455) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (.fork (leaf 4211019) (leaf 4309323))) (.fork (leaf 4342091) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 4260175))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 4342101)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4325719) (.fork (leaf 4342103) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4489617)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))))) (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663)))) (.fork (.fork (leaf 4522431) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 4440533) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4473305)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4522463) (.fork (leaf 4424161) (leaf 4456929)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4407791) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955)))))) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12214255635))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 12080537652))) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))) (.fork (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 117661435084876))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 97) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939949187)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 39033266823171) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 22541666164743))) (.fork (leaf 22541666164741) (.fork (leaf 92918464454791) (leaf 92918464454789)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 24740957888517) (.fork (leaf 96217938927759) (leaf 18143082831885))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18143082815497) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 122109329903209914249134212) (leaf 47832446984199))) (.fork (leaf 118208171532423) (.fork (leaf 122713866609000723063652486) (leaf 31337759301641))))) (.fork (.fork (.fork (leaf 31337759285257) (leaf 84628054144109948558278664)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 12550627467) (leaf 14698373275)))))) (.fork (.fork (.fork (.fork (leaf 88521357615255) (leaf 123708011454609)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (leaf 95119098552453) (.fork (leaf 126945623585576176900653188) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 127005875364007) (.fork (leaf 22542605918217) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 59926403915789) (.fork (leaf 129363770354696766184784012) (leaf 34637770743847))) (.fork (leaf 61026049810471) (.fork (leaf 106114751766697) (leaf 134702859460787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322573477) (leaf 134702859460773)) (.fork (leaf 134702322458773) (.fork (leaf 65425170161715) (leaf 135802505322675)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 136902151184567) (leaf 136902151184565))) (.fork (leaf 136902151184537) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 134200063987519584241811612))) (.fork (leaf 8657575985) (.fork (leaf 12953575585) (leaf 12953559201)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 55531042021381) (leaf 119310502125705))) (.fork (leaf 119311039013001) (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)))))) (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 131405666967695)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 114912858284177) (leaf 51133264076869)))) (.fork (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 134705007206597))) (.fork (leaf 134704470204565) (.fork (leaf 1761367) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136904298930389))) (.fork (leaf 136903761928345) (.fork (leaf 140202699514015) (leaf 123710025179297)))) (.fork (.fork (leaf 123709890961569) (.fork (leaf 123709622460577) (leaf 15772459235))) (.fork (leaf 64328477483107) (.fork (leaf 64328209031205) (leaf 146289027247455171178430628)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 108807751456828358694338600) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 148707174052606756504830124))) (.fork (leaf 70926084202601) (.fork (leaf 138005152948451) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 113039213253971786519593046) (leaf 136905775308983))) (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 16846315707))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 139105067245757)))))) (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4309251) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4342047))) (.fork (leaf 4227369) (.fork (leaf 4358447) (leaf 4243787))))) (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 4342095) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4292991) (leaf 4358527)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4489661)) (.fork (leaf 4424133) (.fork (leaf 4489675) (leaf 4489679)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4440549) (leaf 4489709))) (.fork (leaf 4489711) (.fork (leaf 11678081070) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214951990) (.fork (leaf 1532043) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 1532051) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 14698266670) (.fork (leaf 136351119769646) (leaf 12550832180)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 136351522422836) (leaf 12550848566))) (.fork (leaf 13087719478) (.fork (leaf 136351656640566) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 136352864600136) (.fork (leaf 136353133035596) (leaf 136353804124246)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3b60db682db406d83adb06b602b6865b412d802db879b039b40cda1a6c0a6d809b071b418da046c086de006c1fad07d681eb06eb60bac03ad0ed6836b016b70cd604d6806b43d581d5b03560d5682ab40558395be0cac04ad0456802b07cb60f2c072d0d9682cb00cb70e960696814b43258125b00960f16838b40c58345bc1458045a1c2d06160216c1058005a1fcd07e603e6e1bcc0bcd01e687730373605cc19cd04e600e6fc3d981d9a06cd0d660566c0598399a0ccd02660466e00cc1f4d07a681d306d360b4c034d0ea6835301537865302534029a1e4c0e4d819306934149a024c1c4dc1898089a084d00260fc6c1f180f1a1b8c0b8df01c60ec6836340b18331b04c600c687a341d180d1b86a302a34051a1c8c0c8d812302234011a1f0c0f0de070c1b0d058680c3074360d0c050d048680430783707060306868341418041b0e060606810302037f00060ffa83fd40fe837eb05fa01fa877d41be80beb867d027d403ea1ef40ef581bd06bd415ea02f41cf5e0cf404f5047a803d07dd60f7407750dba82dd00dd70eba06ba815d432e812eb00ba0f3a839d40ce834ebe0a7402750e3a831d011d6087400750fda83ed01ed70dda05da80ed43b681b6b02da0cda826d403683d6bc1d680d6a1ab5055a015ac3968196a04b5045a005ae1f340f35039a86cd02cd603341d35069a029afc3268126a01350f1a071ac0c68346a0a35011a0e1ae0c340435041a800d07f560fd407d50dea82f500f578775037540baa19d409d5807507b541daa06d41ad5c15a805aa1cd5066a026ac11a801aa1f540f55f03aa0daa82d5406a83aab06aa02aa8655412a802ab8795039540caa1a540a5580950715418aa04540855e00541f9507ca81e506e560b9403950eca8365016570cca04ca806543d281d2b034a0d4a82a500a57f872503254092a0894009587c503c540e2a1b140b15c06283a2a0d15028a048ac02283c2a0e15030a0d0af050a010a870541828082b040a000a87f941fc80fcb86f902f9407ca1de40de581790679413ca01e41ee5f0772037286b9415c805cb0e7206728139411c801cb87d903d940eca1b640b6580d9075941aca05641965e096401650f328399019961a640a65013287190319702320432801943f481f4b03d20dd282e900e97e1da40da502d286690269601a41ea5075281a906a9705520152872941948094b0452005287c941e480e4bc3648164a03250e920692c0a48124a01250f120712e06241a2505128089070960c24042504120012f87f103f140f8a1bc40bc580f1077141b8a05c419c5c1388038a1ec507620362c3588158a02c50e620662f02620462803143e881e8b03a20da282d1406883a8b835101514328a094401458791039140c88348bf829100914388a0c4404458211001143f0a0f840785c3708170a03850ec206c2c0b08330a098500c20f42f0742034286a141508050b0e420642812141108010b87c103c140e0a1b040b0580c1074141a080a0be090401050f028381018161a040a05010287010301702020402800143ff01ff303fc0dfc82fe407f03bf3c1bf00bf219f904fc00fcc3df01df206f90d7c057ce02f81cf9067c813e023e600f81f7907bc03bcfc36f016f203790ebc06bcc0af032f2097900bc0f3ce0e7806790d3c829e009e61c780c79023c821e001e787ee03ee40f721bb80bb980ee076e41b7205b819b9c137003721eb9075c035cc3570157202b81cb9f065c025c822e401703e73079c039c86ce416700673874e034e40a7219380939804e078e41c7206381a39e0a3802390e1c830e010e6083800390fec83f601f670dec05ec80f643bb01bb302ec0cec827600767fc3db01db206d90d6c056cc05b039b20cd9026c046ce00d81f5907ac81d606d660b5803590eac83560156786560256402b21e580e5981960696414b202581c59c18b008b20859002c0fccc1f300f321b9905cc01ccf8766036640b3219980999806607a641d3206981a99c153005321c99064c024cc113001321f19078c038cf0d8c058c80c643a301a33028c048c804643c301c33818606864143202181c1983060106410300033f0ff407f481fa437d017d301f40ef4837a40bd033d3827a007a43dd20ee806e986ba02ba405d21ce80ce9e04e808e9007487da03da607681b6905b480da075a706b402b4865a412d002d30f340734819a069a7c14d004d21c6906340234c10d000d21fa907d403d4e1ba80ba901d4876a036a605a819a904d4806a07aa783aa01aa435520aa802a9872a032a4095208a800a9c3e501e5207290d940594c06503a520d280529fc125002521e2907140314c3450145202290e140614e04280829001487f203f2607c81bc905e480f207727837201724339209c801c987b203b240d921ac80ac9c059039920cc902640464c01903e920f480749f0da405a480d243a901a9302a40ca48252402903c9383920192434920a480249871203124089208480049e1f880f8903c486e202e2603881d8906c481620662704c400c487a241d100d130d44054480a207227e0c8804890444802207c260f0807090d8482c200c270e84068481424121002130f0407048182434101413c041038120c0902040404c00103fe20ff103f80df8e0bf003f10ef8837c017c619f009f100f80f78f83bc01bc435e20af002f1873c033c409e208f000f1c3ee01ee207710db805b8c06e03ae20d7102b80cb8f04b800b8879c41ce00ce30d380538809c438e018e3811c021c400e21fb00fb181ec06ec417600763fc3b601b6205b10cd804d8c03603d620eb103580d58e0ab002b10e58832c012c608b000b10f9883cc01cc786cc02cc406621d300d31814c064c4126201301e31c1c600c621a3105180118c38601862043104180018f87f403f440fa21bd00bd180f4077441ba205d019d1c13a003a21ed107680368c35a015a202d10e680668f02680468803443ea01ea303a80da882d4406a03aa383540154432a2095001518794039440ca034a3f052801288714418a008a30428002887e441f200f2386e402e4407221d900d91816406644132201901e91e0e9006910d4882a400a461c900c9102488224002470f88078881c443620162301880e88834401447c122002221e1107080308c3420142202110e080608e04100811000887f803f8607e01be105f080f80778783780178433c209e001e187b803b840dc21ae00ae1c05c039c20ce102700470c01c03ec20f600761fc36c016c203610eb006b0c0ac032c2096100b00f30e0e6006610d308298009861c600c61023082180018787e803e840f421ba00ba180e8076841b4205a019a1c134003421ea107500350c3540154202a01ca1f065002508228401403e430790039086c84164006438748034840a42092001218788038840c421a200a21e02201c21061081080208600201fc107e081f006f0705e001e0877041b800b830ce004e0807007b07e0ec006c10d6082b000b061cc00cc102608230003070fa007a081d043680168301a00ea0835040a803283c128002821e4107200320c3480148202410e200620e04400841002087e003e0607801b8105c001c0f8760036040b0219800981806007a041d0206801a81c150005021c8106400240c110001021f0107800380f0d80058080c043a001a0302800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe29ee4c2e6c5b9317f30bc54d72613b6285092e4c2c843f7139c984758282c17b6209090e4c279418860bc30bad8336c2fe60e0b0525833ac7a6217949664c31942f1134c9859985a3249930a650f694e3261aa60a4b06a585fcc1a16175b04ed858ec17860a530621838cc3da53d498fa487a325a930bb10bc44d5261492164105fd826ec3d7531499b008235242931fdb12584f9263e121ee5068a85e241a9217329524c7e0c77122249848e8354c18a60a5304de8338c10f208ab065585fcc10163f09041d888c277130d5304ed82f6c2fe60a0b045587f6c11b60c7905e182794431316830f694fa261aa60bf3060585fcc141609db1f84830ec74613c898bf982fca591338b104044d2267a620c089244c7b4c19c60c729444c28a42f29308986c0836c42f113f09848e85d6c13b60bc3055e8314a5613091d06a98842417860abd05c18314c3da609db1884c5fcc3fb5210986a985d6c11b617f3050587f6c17b61ed306718314a78130c29063c4b0261b0217b10be885e2270130d5305f98302c2fe60a0b0bad8276c18760bc315f8c314c67e309b30f6948fc61aa622f10bf98292c3fb63d310f698302410960c4b05058342c11b617db05e1826cc18a522f186a985e2c2eb609db060482f0c18a63d3104d98352c5ee31ed30685858ea4ee30c090504820c47962178891b8c5fcc7ae309db10484b5c619ca0bf90582495c613ca0c431b384a5c619060bc298b8ca4042dc61f189f38c247479a20d529b38c247418f208ab065585fcc1016175b04ed85e6c1786387185298a1c63dba0c5c9838c24741aa61edd05518eec43da527b18571831ca776309e5062182f0c18f2175b16d8c5fcc115535b18571892c24b63091d06a98292c3c960d4b0bf98282c1a16175b04ed87e6c2c7632d09158c268c18b93cb186d88b2c614620d809a58c5f6418f124b18b5187b4a71633c310fc18c2c61aa6178b04258312c2fe60a0b068587f6c11b617db13184f4c63e120ba904d485e224a630d5305258352c2fe60d0b0bad8276c2c76263185e18e8c618a60a530671888c618661ed29e18c24742f163c91048e8312c71a20d0b0f6e85f6c14a52fd18f848354c12920d490bca827943da60aa313f04b74610620a089ae8c24741aa60bf306058242c2fe60a0b068585d6c13b60c3b062d8cb4614a60c5d1e68c7b74154634d185e18934618861ed29c68c24741aa6178b04258312c2fe60a0b068582e6c3fb608db0bed8317417860a5306218e54615461ed294a8c792c62a30a0b0fcd485462f2a084b0505823aa6ca317f3050582e6c3fb608db15d0489461a3a093d18284b14610020ba10fd08360270a30c5d1428c268c14a53051859e85aca40a31e590f3c834e419b137918bf0836024f231ead0b5185cca57230d1d0fac831f43cb13d9184008302c10563ea106c04e6463d5a08c894c8c20c42f11319184758864614160bda9f48c2e6c18b92e9186458262c2fe60d0b05cd87f6c15b62ba09e48c3174592317f305cd4d2462f2a249184f287b4a71230bc31448cb84417b530918f7183172412316a305294fc461416084a9788c5a3c1bc6084e9388c5d4410960a0b0b454cc466a220dda9188c5fcc13b53d1184ed8b4462fe60a6a9a88c202c1a35251184dd82fec1491291184dd82bea622308ed0b544844618ba3e1184418308a5c230a0b046d4d8467c820a489308c7db43fa53a11844482d4c17f61fc706b38225c7dc20a49050e82aa419da08d51ff0c2acc3fa52fe184dd8df863f8e08d493f0c7c0c2e653be1846a8af86142a1fd299f0c5dcc3fa523e1844482d4c19da0aa90fe9823542e2e0cbb05e34878619da1fd29f70c359c112e3601070e49b861a3a08e7048b87d7445c316530fde8254a59c31f0905a485d242e6538e1867285f14148930e1840087c2415c216e106a84dd861aa630c110508308a56c330c10f694cd861822178891b0c7ce41a7a0b3896b0c7e6c14160c3a92b0c32ec3ccd396186008799c5e820cbb0b30835844d4136618fb68790c2fe93a61841987f4a54c3091d06a982fcc50c223209630c24741aa60a4b1b108a1862fe60a03070188a027f430d1d041e878f412a527a184f287ee27743083b15d0cc304754133a185b8838542d513da184008d0043e1135a185058302a4b433cc10f294e68610020c81065b8ea8243430d610b204fa8612320a589750c5aec2e8d36a1865d89a86117616409d50c24741aa634a107018fc8471821ed29a50c24741aa617c304118280c41430af30f694fc86123a0d5307018df024e430801048e82da42ed217b89190c24741aa60bf306058242c2fe60a0b068585d6c18760c5b14104d886123a0d5305258792c1a9617f305058342c2eb61f9b0b1d8a08661821ed305798e304104637c18fc1831724f831f090b2f85e2257831f090fff8217c2f113dc18444831a42cd20a4892e0c7c2449820d5294e0c36a41122175090e0c5ea417c21f509760c23ec15f60cbb04dd85c5c1ace22c19b008287279830d1d05fe87bf43eb924c1856985e2271830af30f818308a61830cf306218208a7e830cb10b204bd061a3a1e6706b3832ec137608bb0bb382bec190e1f5d0b8487bf45c82175898a0c5fcc3e352141840587d6a7c830cbb04fd4b90618020d1d06cc831f42c820bc10fac4890611061e749e20c5b241c392c4184fe85d6268830cbb04dd822ec15f630418b2087dc416113f81844b8d80453013781860082bec190e3d810b8482f043cb13d81860087aec15f616410bb882c225303097b05fd8359c19a208d10444828741c3a0ca904e4829224503175b0be14f2062c7a1e589640c2194178a17949240c30043d760afb058485c242ee22f018458859026e0308890f8382a1c19760bbb04fd85bec14920d7105844940619f217b89c80c279452030c43053c4c4062d060a65049c4f8063d3216409700c2be418713601920082d4a4c030c010f5d8251c3e8e16410ffc822c42d09340194008360248031ef304f987f4a50030c0b05058792c2f11) (ReplayFast.packedGroup 6 0xd53045582e6c18ba3f2106818972418f13935848e8354c14060e0305e14f8d613460d8c971ac38342d3d36358bed8342c18953a358fac8ae44646b17fd0fae488d6628209da9e1ac7ea448692c3584fe87d72686b1f6d050e490d61002091d1bea838042e020c9d04ce8fb126fab091d06a98a5545eaa32d51d2a8380c1a06171d054e82f0c4aca175b046d85fcc1416084b0604828242fa234a4996ac20043e1216e10f7082cdc14020d0115cc8fb143f06389111244bd5610021f09048e8354c14063a550b7087b8414020d0115cc8a9247d89295584008247415aa09010f80822743d3a2b789d2ac20043e1238b1060482824652a17d10fe88792412922b9912b287e0c7d120d810b9087c8460520ce31cca8be642fe6359586a9896563fb621889ccacfc24178617f30fad8236c10160a0b04e58f6441bd23094994ac354c43ca3c15138a8c3e443921ed30b518bc92612b0b9b1f908fc5612720bc31b8ac850416552715840087c24123a0d1505328e324561238090bc48f46418520bb10bd8836043db216c1100c8fca418ba0bc31d9482e6a782b0c830bec89052682b0e050529490563e12091d06a98c3e465ca17f30525822ac1736173b0bc4831747e421ee50614838a42d060a790f69826f418e521e599328e39461f232e50bf98d2943e0639649972c354c2ed609db0bca8294c13ca22309c72c2004123a0d5306998e5942fe609db052987b747e520a3112b28fa24449235658690836024acb39251e3c4e5963e12091d06a98292c3fb634a50bc487b4c163a0c2912b84c99610021f09048e8c6947192178906d8830a4176217b11dd88f6942fe60bf31a5283604163a16c11b0c4f6961aa609db1f848314c14a60e3318f44c6961aa630f910e487b4c5e4a0aa31a5285fcc2ed63f090bca8b2963dca24a89a52c7c24149608ab05cd85e247e421ee51e044bc9614a609db06ed82f6c2fe6080b05058292c127608eb1f2485e52724b0801048e8354c2e021f0110128280c1c0608d305e185d6c11b617f3050585b6c10960bdb06048af2418a5202584008247418ba38b105cd85e6c181217f3040585c8410e21fb106908276c19561edb1c808cf227d8b0801048e8e11415aa24c51e3c82da42ed208af15828c2144e8924c584008247419020b37062e8e2c417362429050449d161002091d1e3c82da42ed208af15828a21413ca0d5304188aca414120a530bc585fcc4291264586a98294c13b60ddb0bf98202c3fb6093b0b9987b4a708b08010f848247456f20d6905b485da42cae08af15828c214510a09e510c285fcc2f160d2b0504879245c01218586a987f6c3da616a30529820c456512a8585a385d1c197616bb04fd85c5c2f8e3dc118a44a2165d7217949842c7c241aa60d1504a48599414123c050bc54ac163e12260505298276c2fb617f306858292c11560c4b0bc4830243dca0c290bdc498161aa616a3197c83454700a3c058bf9822ac3fb624d10fdc4e0163e120d53064585e2c2eb60c091cfc87b4c1076163b04058342c19560d4b0bdc830a42f1139f98f848310c17861fb9041c832ac1016164b141c85e2255f316b30fe94cbe61aa630f90f6982794188617950fdc8b6c42ed530f98f8487f6c2c7617f3068585dac1a962ab895bcc20043e12091d06a9889e4150216e10f7082cdc18ba257105cd87e6c2fe60a0b04ed830ec64f324b10529489e66f723c798400824741aa60d8105f98d7442fe60a0307018bee62eb60bc29bdcc2004123a0d5304ea820fc41b23ab90b518be642fe61fdb0f69827945d720c650bca4bae611d60a0b04258b742757316a3115c4aae62f121ee50bca48ae63e120d531d9c87b4c3fb6163b0bf98342c2f1609db06a58302450b20c529d9cc279418861f09181c85fcc1916178b0bb585d6c13b60c090bca82f0c18a616e30571820e468720a0b0f2582aac51b217889a1cc7c2417161e71141cc30a412a130398f848292c1b9608ab0bc48876443920bc311f88236c18520bb105058e40418f21f1904158fe6243b31f09146c85e5411d60a0b0425820ac17b60c090629830a462e20c7906ec8596251b317d90448831e241b31f0906a98294c13b60ddb05ed85f6c565217f304058282c1a160a4b045587f6c1a3608eb046d8312c181208310bc487b94185217951c2c87b4c188634b105e14e16669920d52942cc5e24176220598bd88c7a27f331ed90b2c4be662f162dd09bccc200454c20d809dccc383411bd2b99848e82c742e3a1f1d044e832744a523c310604828244dd208010f848340410e21fb11e8c825246e320a5304ed8376c17b617f304058282c3fb6093b04758bf426e33091d055187b7471d221c918f48314a7a3308010680836c449512519845d87aec197609bb0f338225c45812e198bd2834126c3308010f848f0c418120a090be882b0449521ee5061482ec42f620c83100cccba4154638e906298c7a418860bc30bad8236c2fe60a0b06e5822ac1056165918b84c7a61aa61ed30ff1820ec10161eda9374ce6a466d13ae98ff58202c151532e984008294c6ed217db05608342c515138e984ed82f6c2fe60a0b0fed8236c7ce13769852987f741bb6080b0b2d4cda610021f0906a987ea464d216a50f5285e542ed608eb0bf98282c17e6084b06c08a9a614620a089934c20043e123c311ae88302414120d810fa085f4449520c2904a88322c2d16098b0bf98282c1a161fdb05ed82b6c7ce20a529cd4c20043e120ae10b7087b8417121fa904a88322c2d1617f3050587f6c17b630710529492a63e1225b10bc44a2a618960a089854c202c3fd520a98b5a85b327e530d5306218fc844e532d610f694eca62fe6175a9594c276c2fb617f306858292c18962a289294c20043e1216810b6887b441b120c0f06878b2224c53253118588a8a67a620a089914c247417ba09dd1614c294c685328910611490a62fe609db05468294a60530c5305de8276c2fe6095a9be4c2aec2d76177a9de4c32143d892bc98fd888f2267931fe3062948f2610e2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8fb06f38331c102e094717be85fe44d0623431c9a879fc123e08db10c888df246870cf705eb8850a5a871f910b544d50e111209b10b94879141c32177890a1c7c24123a0d530b4f82bbc2e7e1fef061282e8c46fa09db06ed82f6c2fe6080b05058292c3fb61fab05758346c127608eb0bc48cad41a621fa50bca87c142dca1ed30f5685ccc171a0ddd0541820d24d070d1d06b885b14198a1e7d0f894f20e2df21ebf06008347416a61fd3154285c5c112e0cbb04dd823ec3e0e0de704a38239c5efa2ffd05be87d6417820c19048487d741ae208bd1b01c247411fa16bf065f87f3c11be0aef0b9f87fbc18ba0c2505d18378c173623110fc94bff617ae3dfd19fe8343c49fa0c7699fec5afc61fa0c6e9efec20043e12091d06b487da4176e16cf0fa78309417460a5304ed8376c2fe6080b052587eac2f120d310b82493f619ee30fc9c7ec276c6ca20bda987ec5a7c15de0c251e3e4bdf61162090906b887fe44c0226dd04c248df63f8a0de306294b5f63ec626e09abec2224742209bb057d82c2411521f29050e8235416ce1fbb06134a9f657221f5912de85ce278fb1f0905d18294c13b60ddb05ed85fcc10160a0b052587aac3f5608eb0bc48cad43f4a0d3116b885e526b7b0de304a6496f6107a1f5c9cdec283415bd29bd868e836d410fa1fb49f5ec27342e7d2ebd8444822ec3d760cbb04dd823ec3cce0bfb0b8488db41c3924bd8b848a4447dc128bd847d82bec5d820cbb04dd85c5c71d9273d8fda836d410fa3234999ec3004125a17090584828742f8216f105a6836d2627b088905a987aec4a3209bb05b682fec112e3ee11e3a82922787b0c5304ed85fcc3d560a6b06fc83112607b0c0104448c3b42c8208b112d685c2411f60cfb065d85aec13f61e470ba382f9c14921ff904c285eb43f5a1685136ec286416c53add8621859943da532dd8f848354c2d4a2cdd8b7985e5269bb08890f5d826ec17f608971a76829227ebb0c7106f1830246c6a0c529daec20042f42086106c048d76709a17ea9eaecb84418452d5d847d82bec3df60cbb04dd87eec2ece171706b382c5c4159265d840087c2417e60a4b112ecb9341b013c5d850887a0c3c71345d8b7287b4a48bb0927069382c9c197609bb05dd85d9c2e2e0d67068b882b2573b0bb1057282112473b1683051c4f6763ea2081112e64d67618763d0c92cec7eec19ce3cc094cec7c1c190e0a87065d826ec1776171706b38fb841a2e2d6c914ec24741aa60cdd056e87f0c18860a430f69821d416662240978ec322c3d1617f3070587f6c19d63d0d0bca4f47610020d810b8c87fcc10160bca948ec2fcc1816090b0bf98282c1a16175b061d8316c7a1a2110910ec24741916364d0bf98220c7d21381d8400824741aa60d9d05018380c2f86175b046d82b6c2fe60a0b068582fcc1056098b06c08596411821f5090f6c34742f76356d0fdd837f42dfa0ce70fae4cbb61016166a9176c2fcc2fe60b0a9676c292c2f1134ed85a98946471db230d1f704a3b614e217889876c222411761ebb065d826ec11f60bfb1f7085c2446db16c905244f5b65a220c4496b6c9bd41439356d845d87aec4a320cbb04dd8285c112e26f51f704d9b617e60c0b0bf98282c2f161e4b1a444f1b63ff20cbb0f234d1b61be20a449236c20042f36085b062d8202c1c160d0b0b3582eac121633ac95d6cccb4100133ad86c0837e43f62084496d6c21c43f620c1e92d6c22247dc20e1d04dd8799c12ce0947065d85aec3ff209fb04038ddd4149216b105e44d2b6102217889256c2004123a0d690bb48e532415b0d1d071683874143a26f51d96c5bf41bfa1f5c9996c2fcc4e6a0d809e96c320c18b92d2d848e87df44b19252d8f8482e6c3f3617f3050585e2c3c962fcc9b16c342c4c5b0c5b062e4e8b61aa60b9b0fcd85fcc1416175b061d8c304431237609416c24741aa60a03070187f0a5f9b17891e9885ec418113bcd8f7c831ba579b08010fff87f8419821f4106d682e324b9b17510fa88a7042e2217e11ed04fb363e120d53163085e2453820c8b04c58d9342fe60d0b0b4187f6c15b62b609466c200417360c5b0bf98342c1916090b0ba887d442e22379091a6c2004123a0d690bb4830bc729b1e83050887d442c72304d05454b936162217889b26c322c131617f3068587f6c15b6368c9e26c30041a3a08e9067487962709b17f305254a1366b420c3a9826c202c1655204d9d948292a7f1b0b510bf98322a6f1b0b53045d87aec197609bb0b4b8225c55f12d8d858687d326b1b0d6d040e4963619fa0c5c9cc6c590414320b8498c6c5fcc10161fdb0fad8da367a1a0c229346c7a5c55f13a8d84dd8225a551b17170fe94ca36111e17310b8489c345d420cfa9246c34b41c5a178e9446c225c3fa60d671a1a4fc3611561fdb1c8087b4a4e1b0c01068e823a42dd216849186c7eb44c213d0d86a9833cc4141350d8bf985cea4a1b1759065d87c1a521b0c990f3c4c43643120bc29086c36c41b013e0d86a987b4c2d06280c9306c7c243fb6163b0bf98342c16960d4b0bc48f4c4106208c89406c5a8c4c89300d85a9827ec3ff60cbb0fdd82f1c3cce0a97046a828741aca2df585b687f4a6beb0d530bad87d6c2fe6080b0fed824ec3da616831f3a49bd616a609530f29822cc45eb1e730fe94f3d611921788967ac5a0c184534f585ed8314a49eb1fbb06734e3d63fb609390bf9834aa41eb168504c28206416c53775860082aec2e8e164106e0827042d093d758bcc87ad413413575844482fec120e311105244c5d611aa08150fe94f9d616a608330b51829943fa617330fb6832b418393c758fd687f4a58eb0b1b05058206a48eb2db106954e1d63fba0a5b0b2d85fcc10161fdb0fad8d3424f6b0c01068e87d0c3d760afb064387d1c3dce16410ff4822c43eb22b910f2c8242410060b45061e83612556b1e8306114cad63e1217a906d485e22596b08ed050e4d2d611f60cbb04634e2d61802370105848796411f61fe91b504dcd65d820b08939ac2004123a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd3066787eb47bb73edb0bf985d6c13b60c23052985c0c194616b29f6dc354c14d61fdb06228eb6e2dc61ed2956dc222416a60dc90fb28b36e5bea081c9a6dc222455363a5b0fa78a56c161208fb065d827ec149217c91efe4ad6e1aa60de311be8276c2fe60a6b0fed8d1741889295b8444826c452260a4904fd832ec11f63eb29d2dc30041112379b04d88f1ac52260a4904fd82fec197609bb047d87aec5e0217089bcdc222416a60b09047d82bec197609bb04fd85c5c3f8e0a490be48305411aa0d650fe987acc4a262c1306114aa6e11120c250fe287d3c199e0c991bc085f946e0209bb05fd8261c148e1fc70524823541ae2205106c88e2d27a3708890416824b417da09ed07178d5ac40360c250fe287d3c199e0c990bf28906c41c60cbb04fd8878c1491241b84448f1ac1ae2251113da4806e58c6082306c1895ac57d6362b0fa74afae11120b5316b58292413f60dfb05fd85fec3ff60cbb0b5d826ec17761fbb05e385dec188e0b9706c382a5c11aa276b0f328359460960cd90fe985bc412f208c50fb949dae180208d50f328336416f20ca104bc4b5ae182a21e29ab5cc5ac47a5256b847285f9474260cce98b5c30943e9e09651d254b9ae17a217310fa7830946ba52a6b9d298b1aa64d70c01165582c2278d717711c454b1ae11120b53142587e2463561ecd18768b6ac11f60afb065d826ec2e2e1fc71f708d8044e552dab860082c242e120b311dd98590263570c011f958d8042e2e0897065d826ec11f61ebb10558954c59571709059885cc42c821f4f06128aa2a4157255305844fcae44561f4f06128d8aa4e570dc90fd68ef8256570c0105a9820b4627a1641059885c24497a08fb176087eb419760b6d15464d8ae17460a5306ed8202c3f562e189115c5cc412ca3a4b1c658b72c136227cb046a87f1c13760afb15e985c224f9708e50bf28333c607a084504168df4a5b970b53182582424137608fb067d8301c3f8e0897065d85aec11aa1e47050a85f943fa61ff90fd68ddd4179138cb868e8aa2c121208fb067d82bec197616bb04dd831ec3c8e17670ba387f1c11aa17e50ffc85a14130a173d0fae87ad41732264b8bc88268274971fc5066785f9411aa1fc704dd82bec4902092d13694a12e57162e8a9825c30043d760afb0b20822c41211278b85e385f246c212b8b84448d8042e2e0a97065d87eec11f61ffb052485f2449261ecd15494ba2e7ce62f7313058ca2c7bf92a8b8fb88822a65173f0b1d08826ec15f6248105848e22e199e1f710fe28822e5c160e2e9f85c20b4125a0e2f19f9826ec15f60c8705638af4c3f8a0ccf054c85f942ee20cc50f2c8321412112e0b84d885dc47c25260b86008b3cc105a092d07178f7f46be6164104588cfcc13761f7b057d824244fe627b50b7849fce11120c1504548878a67e7088905a982fec3f8e36f29af9c222416a608bb0f5d832ec13760bc705fd8dbce112e0a49060a8878c19da22f3846a8f3ce1aca1fd29679c3004742209bb0f5d82bec2c82170904588f7f25ee70c01068e87b34742209bb0f5d82bec1a4e08e7058485c24776616410be089cf43f9d3e73844485f24149209fb06fd82fec197616bb04dd823ec3e0e0bc704938799c2ef61ebb12d987b3416122bb31dd9c7dc445252bb3860085904139a1fcf0717823c4667925b3929987d3c184a3d331b598face2e120bd11ae94dace1aa6082d071782e8c58c60a5304118276c1bb617f30405829ac3fb61fab0f69834143f6609b305d28311411aa17e506674f4ce3d46235314e98294a4a670c01151987f14199e0c990f2c85f943fd220e30bb88590254672bd311194c8ce6ea634d29119c3004161217091240826c411620ccf0b2082b943ee208451be9c38bc14d6231111be4af4e105a0e2f11e9cb18c18462dd38f41830ba6ba70ba312e9c294c2e0a29d386ed8202c3f5521d3860082a84114217789b69c22843cf126d3861287f143e9e0ccf0b9889ed42ee209089a69c354c14a635a305ed8308c14160d33047585e526ea70b151ad18b3d276a70b4f1d298a94a66a717f30bd548d4e184a1ea30432834126aa7089112804954e125a1fce9ca9c354c2c960d4b04058342c1956163b1329cde4c3da53a538506830ba54a71f0906a989e4c4426175b0bf98292c11561fdb0bc48de4c3da6166519f14de4e188627a093c9c7b946b253b9386008243411a20cd104c8838442c81359386a9822442f7208ab065585fcc1016175b041d8308c618221889549c2c2416e2229384e6838ba79270d530bca8eb743f7124939b0085c5c112e0cbb04dd823ec3d763b1311898f7f27627082d0496828b459452313860082c242e12097117804944e174a33e29c89c26c452270b7106b8838bc7c270ccf11be8378c7a2216449d09c8df41bc63d6d04ed4884e18463c1398608b04e3e120d530b4187b4c3fb6163b0bf98342c1a560d4b0bc48204418ca0c3899f1c7c242eb61f5b0bf98202c14960b2b0bc4820445c0121e3868e82d4c56c62c630fe28a98c199e0c9906b88838c197608c70ff3827142ce60a7d0f894838e11f61f0705e3824243cb20a85046a4ad8e10460c2306c18a98c4ac6237d19314958e1aa609db0bf9829ac3fb6226306678378c188a1fb310c44a98e3f8a326386678898e193228629e31c5e9416092c63846d8d68c14160ae31a7a4a18e6d4627b504dd8261c148e1fc704bc8ba8c11a92ba3855e8317267470adb1ad18f68e1a1609951e914d68e1aa6175b046d85fcc14161fdb05ed8c9e25d471e65066c4da8e12e20a9906c885aa42ef20d0705dd8591a59470c0105a9823cc13e60c550b2a835542eaa1ef306f68988c157e0cdf0f5f820bc5a453d2384c582d425a471fd30f8b8225c2d7609bb070387aec2c82097105c885aa24c470c0105c085e043f021e41055f82d4c790639c305be85df43d7e1fd3154285c5c112e0cbb04dd823ec3e0e0de704a385d645efa0c991b014e70e11be0af90b5f82d4c3d7e1fd3154285c5c3e2e0897065d85aec1376) (ReplayFast.packedGroup 6 0xc530b7182b8c199e0e2f0bf282354178e0cbb04fd8281c14920cf10bb68b50a445f1f0904448276c565217f304a48292c616e178913c5823525f9f24971f674df3e1aa61ed30fed820ec2c7617f304058342c2f1609db0b358352c18a63d311dbb4fb3e1aa620cf1e98885dc2fe61fdb0f698d5dc2f2a08eb06758282c1c160bdb066d8bcda419f0d5305258352c2fe60d0b0bad8276c2c762bf104114f53e1aa61753124b8823c711e17f305258f4c4571e239c9727c82443e120bdb0bed8aca414160d0b05e8823ac18961795060482394145208d5154282f94178e16850bc28f1b2571f1f09069582cac2fe6080b06b587e2c3ed60ddb060485e54511e0c529747cdc3c2d063a5310478308c11b60a0b05ed8294c1aa60c3311eb4e23e7a4e0d529447c7e1414520be49047c354c1a660e3316144dc3e3e12088916bb82e9470ee080d1c8785fcc149630b71ffb4e43e3e12088906a985d6c13b6082305298314c13660ca3047187b4c1076163b04058342c2cd61edb06a58cfdc7fef08d505e3832ec13f60a490be48b32267ef1f090444830544ad617e5151b8deec14920e2f0ff187bb4136209fb06fd82fec573a0cbb0b5d826ec2f120b4705d38251c2d4e1fa5066687fe43e9e0b0d0bc68261276ef1f0917cc830242f122b9d102c4b5de60ee38769abbc354c17661fb306298a244104521778f848354c2f16176b0bad8276c1812179504118314c14521f8504d989d5a70ef0c2f05068feda60ef080d131b481de19d617949fdbc30bc746e0d1505328aeda776f0d4b0bc44aede3e12088906a987a0c2f4a0c65061187d3c2eb608db0bf98282c14961fdb1f6d82f6c2f121ed306678314c2f920ae30bf282924601a0e2e985bc23942fca3edb06674bcde18a609b3041149cde19320ac49d9bcf8dc1aa52b379f4b8b75a666f0b4f169b830ba7a6f0ad91b1b4b4de1aa63a370f41829941846175b0bf98f8de11561fdb13294d8de792e0d1c931bc30bc746f1e8311eb4a8de11120b53047287e54182a0a150bf282924199e09fb0ffd832ec3f761697054b87f4c10663dda99ebceca4104523d786118dc5414712dd78fd48a55c3f9d25d79e1a82d3a73af31910bca4a75e1a3a08d5154282f1c3f8e0cbb04dd8791c2ece0c870f2c8ae443eb20c990fae87fe4187a1e84986bc7c2413b62b290bf987f4459d9275786a987b4c3fb6083b11abc5fcc1016176b05b582f942f293957938b87d3a52af0c01044487f341c5e2fe7163189c5c10460c230fa78360c532e17c9052489e4c13f60dfb05fd85fec169e0cbb0b5d826ec1776256b05e38311c3d76219706c387fa44ed6164094cbca29c1972201690cbc9a5c1a393e979a4b82d3c652e3c34934bc321c11ce3a34954bcc8d43eb132978f2885944592d3c9785f48a9f2592f3f670fe74d25e197224978fd4830343f9e1fcd0717895ac58c62fe7158b49c5e17460e3112e94ac5e111220170be485ec4149209fb065d82f1c11aa0ba5120b85fcc2dd61f1b06ad87f6c1a6a2c170571879b41a992c1786a98590c621924178bc5834ac18121e51061c4805e3e1235e70bc44bf9e1aa60a4b06a585fcc1a1609db0b1d8294c6b620c529af3c354c18ca0811061c8b19c1a560b2b063885fcc10160d6b0fb58376c2f2a0c5305d982f9269cf08f90f7c82d3c74a627931cd34839e3ee61fd29fb3c354c3f9a0e2f18b38de4c2f720d15061c834ac165635678bf98202c3fb60ddb193c4c59e1aa608ab065585fcc10160d2b04ed820ec62020c53057187b4a58cf0c650418830e43fe20b2b1833c202c3f1520679c1389a9c57160af91d298ae9a774f17650fe94ae9e5b4e1ef91cd389e4c169d2da79da98a12c7a3634da9cd3c7c243df20b4f1d9385e2418ca33e3110949a9e11120da10b7c8e49c5b8e1ebb04dd82fec1492391318534a29e78260b4e9853cbc9c182a1f911aba4bc9e169e3b27195a88d32764f0d5305258e54c2fe63d278bad8276c18460c3305294e49e1802088904068b01c760e1641045d87aec197609bb0f3382fec112e0a491b008954c59693827844487e242c923ec70baa8d8042e2e0897065d826ec11f61ebb1ce38b71e18020d610b3085902738f326b05f682be454d63b529f63c7c244a8e08f91a638dd1c101a255305a98c3b4517a326a9a63c30045e8e080d16038ec1c2c8225531a6e4bd1e3e1237478f7c82d3c4f26178905258e54c7a8f17f30b418d51e2eb60c2292a3cf91c169e0cf91da94c51e112e21479e3a8fb827c8f33071dc38a91c74a60af9145d4a91e105a0e2f12b58b9ac12120afb04dd87f1c11aa09650fa78f4cc15f236b304068a9aa770f16f912a983004710e0d610b308590411760abb0f5d836ec197616bb04dd82eec11f60bc70f3385a5c198e089706a3834242e623e3a9c43c3004101a2c071d8385904627a2b0712b5838ba760f1e610fe74ac1e6c0e08889983c3004111209b11e3588bec1c1216f9180382034680e2c070b208d81e11761ebb065d826ec178e3ee11e03c372411a92c0785b087f3a680f0c0112b5838bc627a21a09803c300416a60d610b20822ec15761ebb065d85aec13760bc70f3385dec188e0987044b8bbec142a3a611bdd4bbee11120b53046a837243eca0b65153d48bee51f624fb057c8f46c54d524fb840682be454d528fb9c3d8e94c15f2088905a98faec3e9e3d331bdd8235415920dc90fb282d942e1208fb057d832ec13760b7b0f438211c2e2e0d67153dc33643fa62adb040e835cc2de2247b864c825e270f70bc70fe3832ec137608bb057d8c9aa6f770d53047285f94199e3edb042285fcc2cd6175b04ed8202c10460c53041d8cfc27d770b530b98825942e1208fb067d82bec197616bb04dd85c5c3d2e1fc7149d4a2ee16a60b09047d833ec15f60cbb0b5d826ec3c8e08c70b8b87a5c3f8e0d671f1d82594527708d51fed8285474c13e3b844482d4c3e9e17f91e998ff6c3f2a0dc90fb28ab6c103a1fd30717879cc56b616c506674ff6e16a608d50472828542fca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63a186b69ca8287430a830b7b5f686a54209f6aed0c5a842c816da1848e8354c157a09b3062e82e6c3f3617f305058246c18765720a8d0d9c841aa561a1868e8321c11ce091720508f3043eba09130f2959a86128a0b150b225ea862d9a0b093550c369c95430cbb047d5ca86ca0252a18444835b46e6a1f7105b88acac14914ca18bf2832646f0209bb04c38291c3f8e1e79046a8336416ca37011028502861a3a50c11e6085cf412a54f21858a85c54fc8157218f6999c8612660c3304c65ec861aa60dc5299092c868a421753329054c861aa66a211047830cc14a60ddb040587eac160a4d00b290d288412394521bc1098882f2430c3b0f69564862d460b92b490c2fcc181617f3050585d6c6b3a0c22bf10c7c242e921e4905c65388617e60c0b0bf98282c2eb60c3b1e868208ad44321093fa05288618ba524119eb82e6ac443091d06a987b4c711e17f305cd97c0418ba0a5314488e302f043091d0fed830ec2fe60a0b0bad8276c3f363871061157f0618ba0b830f6953f063cca0be914eb55f061c4a1fc50b4751f0613b60bdb2de0c5fcc14160b9b0fed8236cc7835ec1041150f06158a73410f895770618ba179b040582f2c2cd665c18b8c879128b83091d0fed830ec2fe60a0b0bad87e6c422161c18fc8879e283830c5d05c18208abd83091d06a98210c2f061ed31c60831728d830aa10b205eb061b061f72ad60ce844d58309bb06438f132e5830d1d05a98254c2ca61fbd0b91879cc19254cc1860087aec15f60b090b84825c47e8158c18b298794c187a1f62b860d03043da550c19e6087d62c1833c410b845030615060c22bfa0d490410455f41848e8354c1c460923042985bcc685147418b798d68c18455b4185a182de2d68316bb055d52d063ec61652b9a0c2d4c142a16730f39825e4143a2561042353506123a794105298314c1b463090bca0d8504123959418b7182ec43f261ff1050282912c28308fd0bbe83172fc83648104db5790617461f92b720c32ec3e0e3c4cbb20c23643c71564184008aca4181230d7061888432d4831e67070e529061c621ff0b920c7d9475fd5241848e8354cf0821ed30fed830ec2fe60a0b04ed87e6c57460c52bc20c24741aa60b8304d983174f3020c52b020c2ab42e65404186a9822ac3fb61ed306218279418f157818bf487d72cf030d5305cd87f6caa015b8185298a74c16094b8186218a5c2e7030c010fac85d641b823e00bec0ce1d41aa55d81868e87d0c3eba08030bb3832ec2dcd45819f868354af303231105cd566063e120d5304d282fe2e3031f090fff825b410520d290bca57a062d460d8cb740c7c243f922888bb40c2474189630b1068582af42fb60c52b540c24741aa6178b04258312c2fe60a0b068582e6c11b617db2c808314ac90308010f8485b443da21ff0b440c320c2c7148818bc58312c2fe60d0b2f8085f6c4e7d5f01848e8354c17361fdb2a0055c062dc65200b380c200413b617db0bf98342c1b960c4b3e8085c62c6030d250b9287dbafa0309210b9083022da030da312e9534062e4a0a76ba80c5c942ead5501b20087b4aca030a1d12b0827eaf2036a0104005640613660ce3143882f0ae203091d06a9830cc15462ba305e15780616a6171706cb8839aec03313d0bb689462cc030bdb05058236c2df23934b500c5f4411920941050454806123a0d530f258352c14160d0b0fcd858eca8033951062e59006123a0a5306298368c19c60c5ca400c20043e12091d06a98260412d20b690bb487da42cae0bb705e7822bc2e02099d1177859244dfe0d250b928333c3e9e26ef1e998f3fa4dff2d1f157f4ebfe3f5a16b2957fce55c12ca0af913bf4f3fe2fe609db062985b8c3da6083b0b1d8202c1a16166b06a58cbba4eff0c010f848354c667e3b3f05a78aefc3da637cf0fed820ec2c760da10bf98202c1a16176b04ed859ac1a960c531e9885e2411c6179515ce82394199e08d514eb83264178e0be90ff48bc7a577f1f0905a987acc617e08d505e385f1c197616bb045d8231c2e2e1e970fe987eb458be17f3052589bbc7a621789066783794193239d716af4c2fe4c7e17e50bf98333c13b6273f8b718314a767f39531e988cbe2667f0d53054a834546f3e1eb3151f898fc2fe6175b04ed8314c13662dd305e1498fe616e3b3705a74a8fe3e120d1d05a982354178e17c70613832ec2d761fbb045d87a1c108e08c70bb385c5c3d2e0b670fe987eb458be17f305258232c7db63b370bc48333c169e0c9916af82f6c141608db0b6c833643cf2097906888360c178608230b81820342d660c1d04b1829b43eba0b29053e826c413892d5f86008294c18a60ca3047182b8c2d6609c5071785c0c13620af111f8859041b421fe914eb4b17e1aa6175b04ed8294c18a60ca304d985acc2e060bc29bcfc30043e120d530f698df3c3fb6083b0b1d836842fe6080b06858276c1956166b06a58314c2f1216d904718ae74199e31e91aa982d3c4ad60c9914eb823543fd20bc7178fc32ec11761e8704238231c2c820cd91b69827125a3f0d530ba9820cc7a661f4f04b2829943e120d1d05a982be46dde0ccf1eb885fcc14960d6b1e9885e2473921795047287b9411aa0b4f05e38326419761e87042385d9c2e2e1fd31f7782fa410320cd90fae8250c12f13eef94eb836845c9d36ef91b889bbe3e120a4b05358cbbe573a17889177c2be471dd3cef85a987f1c112e3ba7046a4e3be1aa624af16578f9bc152a0d1514b785fcc775e1ed30b1d834942e4a0d0b066787d3c1a96226e94b7c354c3fb62faf0f694f9be7b5e0d530f698eebc2fe627af0b7288eba44df1f09068a87e947db617890bf982ec42f1609db1a0a87fc25f5f3baf0bf989ebe7db623ae9dd7c276c18a616e311d7c3494199d3daf8f8487f6c1076163b0bf98202c1a1617ab0b358352c1a4a1725066787d3c573a09050fe885e22595f3d330b9287d3a495f20af18574e2be3fa60e15046a4c2be74a633369057c222419722e8f159b836847a9e37cf17e782e94445e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb08bb24c222416a66c490f96822b4a8126bb1050f988243dc60a7f047882c24d5420cccb624c30041a3a1fff2024833a42dd21f2f1b0087c5cd76216bb05678331c15894049bd04956246c021717044b82a5c197609bb0fdd823ec3d761ffb0b8482c24bda275892ec450e2646261731052457626d76262090f718307aeb137f09044455626123a0d530fff9aec41c3e50710600834741aa60b530fff822f43dc60ce30b3f87b4c11e208330584823ec19f60cbb0b5d822ec3c8e08c705538369c2ece17170ba385b14138a1f5d0fe985fe414e60ccd0b6682c343d420d6305588e632fe137ed11ec057c268d821758b784c24b4105a173ebb84c347416a61fff0451837fcd762171f3304988243dc60b7f047882c24696a16c4b684c24741a3a0d5305a987ffc8c121f2306ff99824a0e26bb10f7185c7c16fe08f10584823ec19760da706b683332cc13092d0f5f51826c0127a09be0487ffcc4121ee30b3f830b4117d6209848e941c41aa57c09848e8354c125a082d240485cfaa813091d06a987ffc2efe082d053f9202615c61ee3301887b4ac013088905a987ffcdbe2172d0f9682cbc2efe081d06b3826ec15f60b0935d88287c11e22481053f85bbc184a7510b6f8c30041a3a7af1067485ba493e26bb10567567c62f120ae51640527c6cde208f13f78824bac3e31fd3372085c5afde3751106128233c789a76f19b8082594651966f185848d2d43d897af1848e834741aa61fff34389aec41c3e49710584823ec15f616fb065d826ec177608bb04fd8231c2ece17170fe382a1ce7a25371045e82af419c61f5d041187b4c2eb61f5b0bf98202c3d561fab05fc9c4c2a6e30889068e87ffc9a226a710612829243dde1fe50b628271411aa088504cc8aa5a92e308890fff835c411e2167f0f719d444184a1eef1240826ec17f61fc7044b82924d4e3091d06a982d4c3ffe0c5d268882e6c184a17f30f7785d6c12ca0823046a826cc102a56d0b438c24741aa64bb12838c3174173617f30bad8308c104609b32dd85dec613761fc7044b8c5d28f631fad07068fb82b763218906a95aec63f8a5650a5d8c2474117a0abd041185d6c3eb617f3040587aac3f5609e322d8596c618321640a2d8c2fe4bd6179b18600932c4111169b184008ed743ea20c590ba8823041022265caf58c34741aa61ee3067187b4c10666631369892ac4ea620b08a558c3004111250b132588307c2ee20d710b20932c617820b3112888865ac9630c012f6887dc417f6164104dd9c2c617822196a858c222416a608bb0f5d832ec13760bc70f3382fec112e1fd329988307c16da0b7111b682072a663088906b88205414920ac9046a5b4c61a3a17093a98c23ec2df60cbb05dd822ec2ece0a870fae9c4c6180217fd0fac85d643dd20c19040c88d4c2c821e990fb7598c616a61fef0b9f823c4161208fb057d832ec13760da70b8b8359c3fa60b6d040a828742d9a0cf52f005e0c616a61fc706b38225c11aa33e1040e580c618ba3d4705cd5ff462e125ed105845bf463dfa1e52a7e8c32c411621f62abe8c300411120a490b7882cc42ef66b410b205cf463ffe08bea9e8c347411f61efb065d87eec2ece0b1735f05d7461a3a08bb0bdd832ec3f760a1706739af8293a3091d0485938841a160abd13165fb461ae26550af68c300411121f713aa85db461c1a68d0ab68ce9843da566d1844482d4c2e120b09065882cc414921f29045482354103a5cd18559831b2d9a3091d0fed830ec2fe60a0b0bad87e6c57460822b468c22245aba7fe0b868c3474117617bb065d87eec142e0ce71d968794aeea3091723f085bf43ca547518600822242e2e0897054b832ec13761fbb047d87aec3ff6170905849d5462c820b7132a8c2cc41491455186008285c1a2e0b17065d82eec3f7608bb0bb382a1c3df61641286082f042e11565184f193442cca30889045d87aec197609bb047d82fec2e120b090f9882dc414915c518bf0830e2d8a308010f8487ffc2da21ed104e8837442f6e0bf70ffb8283c161e1689067b9864495220dc53dc882c942cee4d1104f19c642f723091d38c893444157a09bd041185d6c11b617f30505829ac10960bdb2790821142cee0925053b9a8843d460a52b8c8dec8468520c52b0c8c7f34125a09f704db838949a226a213a888b18c18a60c2306ed8d444a3414a9186a987ffcca2236010b8b8225c152e0cbb04dd87eec11f61ffb218882c248e224d11351092c442ea6388f062985fcc8f821f1b04cd825b41c1a1e4d3ed051c463f8a0c250b3b8920414ed4b1184f187b8c2cee08f104fb50c46136e0e2526889da04cc214d11a5908354aea231ee3057191482ca23091d22f08208c2eb608db0bf98282c14d61f1b05cd87f6c10960bdb062e93f848c2267e0b308c7ea4fc814611870694044a7420c01048e8354c129a1e4d049a836f414da0873050e8bb04128a0d670b84859dc13760d271ec085f041b69501186a9964843da540118fb885902ffc317091f7085b2474214fe1b3f0838343dc653a0b3f0ddd84136d47e1868e8239c122e6be18fae8794c187a1652a9f0c3474166a0d6d06da85ed4143a0a3d0f33957863eba65e1865d85d9a8bc3091d06a98360cb4c209b72d7082af413660c5d05cd87e6c2fe60a0b048d85d6c1876572106115eb863e6a1640ad70d1d84184643a10706824741aa65f61062e82e0c2d7a1ed3041d8202c1136094d04fb835b4166a0a1d0f33832ec3e4e08a7063a827d2bec30b9b0bf985e2ceec31fa907129f902cec31fa905a851d86123a0d5305a985d6c11b617f30505829ac3e360b9b0fed8212c18ba3f21279082e0c2d7a1ebd063b825143da6094d0b3b83834106609f70bf2835b4143a1e67065d85c5cbc020b130fe956986123a4c61061185d6c2fe61f1b05cd831742d7a0abd203053186123a6da127d097e8410760c3b04058282c11361f9b062e85af480c3094d070694e82bf430d5321d087b4a9f43091d06a982e0c2f660c5d0bcd838341016089b0f2694e8613ee) (ReplayFast.packedGroup 6 0xbc93c188378410664969058e8c8a48a422c5f0bf9827ac8bf265f9870682cfa8bf308010f848220cc3f209e1043a91f0450a161f98611825d4fdf330a90fad57be61c1a0cbeb77cdf86417361fdb046d8e68416ad46f9848e8354c17361fdb0b9d8922418b952f98fff85bfc13fe1ff7042f85f7c15f2677904ed82f6c2fe60a0b05cd8236c18460823064182d4c3ffe49691f90820cc57c21e6ebbbcc7a8c1b464968b3bcc294c18a60da3279456de613b60bdb0bf98282c149608eb263c50de6141a0bbebebcc7c2411121fff05e882cc42e6216c90f9883324e8f209ff049b87fdc2e5e085f0f778309417460a5304ed8376c17b617f304058282c14961eab0fd5823ac2f120af90bd282c1417f20ae5263cccad42f297479840082474a37269b906129e6e4bf725eb9056a827541746407985298cc441b195fb9848e8354c3ffe0e23069182c8c3ea60a5306ed82f6c10160a0b0fd58346c3d3608db058283634131a0c9506d6829d42cea0c22bcdcc2e8ccc020a52b4dcc37bc13de0cef2f5c546e61002091d06b487da45cd55eb9be1c96ae2dd731fc5061287dbc7b020aef04dd91ec4f0615ab9a79c83834a5720c25057754ae6917254b90b7c925a4d8a24f290419957a4f06154b98f848354c2d4a09a5047782e8cb70148b9857c82bbc167e0da304418b0a2fe73173f059f8b18c7c214f3986008347484d22ebd070e8fb8411aa16410f338259c13764669065d85aec1c4e0d27047385f9c7b020b090f4385b1c3e4e08a70b8b85e1c3d2e08a10b5097964f4725a39046e87d746cc2091506a197562f4731fc50ff7568e62d3e16f936ac9b144a6b20bd7066c9c962f8730801060087c241aa6080d21348baf41c3a3ee1046a859043cce09bb0472919a418420cbb07138349c11ce3d81058485b1c114e09b10fb8822842d4269d92f2c87fbc2e7e1fc506f188df413b617f3053582914134a09d10b7c98b62d3b3091d068e82c7411ba1f5d2f2c87fbc2e7e1fc506f188df413b617f306e5829ac3c8a3661048a832e410b21718b16cd796417ae1f09048e8354c3fde1fc50b9f8378c46fa09db05ed85fcc14160a4b0f55829ac3e360b9b0fed823ac2f120a450f22831741bf20dbd06a6820a43cda2c810f6954d661a3a2361056c859e4bab30c7506fa5b566123a0d1d05a987d742ec608bd1b30831743fa60b9b04199c9042fe652410b818bee2bcb37a59068e5b9663fba1f050f2d8382c10d566598713919661a4e7a5986da85ed4147a0e34a52cd1ec43fa57259ae4c8e84413761ebb06bd82bec190e0d27047385c2416123c4d31d08300411120a932ecc91e6414926e490be49330446261eb10f2082f04432e2142a3ccc2d4c13f61ffb065d87eec3cce0a97050e838743eda3fe0aeccc300411120b531abe8292413f60dfb0ffd832ec2d761fbb05e38799c188e1ec7065382a5c11aa0a1d070e87db43fa6083305d6925a4a3d27c9912408c0f42d4208a12c8c5f266f3621eb0ae4cc300411120d530fc4991a484d22ebd046a823948cd21709058482cc42e6216c9070e8fb843cce09bb065d8321c1a4e08e7042385b1c114e3c4d0b2098e842d4208a12c8c947a415de173f05d1925a45fce1753195a8d34ab2330d1d06da85ed4147a1f5d1b3085ef4a2d17e198f8482d4cbbd216490706997a4167e09bb060387f1c1ace08972bf487f4c10661f650fd6925a4103a0b150fe28309414da1ef50ff782bbc99421731063782f2458c23f2906f085e24104654a904488ce8aafd308890f5987db4103a0dc9046a820543fde1fc524b482a0c8e817de98bfe8b0d2bbd308892f748292417f655e984dd997a61c1a0b3f28f48314c92d20bdb05418f572a3d31fc5061287fbc49020aeeaf74c5f241c1a0b3f3174820cc92d21fc5061287fbc15de4ba90ff2835945fc162e9b6d487e54a1d209bb0f5d835ec15f64cc10b8482c2446261eb106b882dc43c822142a874c7c241aa60b53044b85e5c8ad21fd3065687bb43d661f7306c18208c2eb61f5b0bf98202c149609eb0fed87fac2f1208750f698304415060d74a2b4c2d4c1ace089710f08207292d36a2126885c5a62de20b08a8b4c30042ee20aa106bc82452bcd30c01045d82dec2c8217713954824528cd30b53047d82bec5d820cbb04dd85dcc2e2e2146a134c22243f8e0c2704dd87eec15f60b673060591a611120ac906e4892f2b0d3088933d4826ecf06216c90bd685c2419f61efb0b5d87eec17ce0b1725a059ea615f617e7048b85c24b8521652a5d4c7aec15f60b091189835c43edd7da98f41828447e296da9844488f84dd5209bb057d9330416121f29046a85f1c184e16bb0fdd8319c16ce0c6d040e5baa616a61fc7044b8e2baad53088923f094f44137617090b649e0c2955317a330205caa618021709058497b44afa24ca90450835e299530c01055085bc2a953082306398d4342eb578a98f8485a0c1846175b0fad85fcc10160a4b049d85e243d5a1732a794c347416a61fff047182294d9a261490f2e835742fa617370f7f92744d8526bb1068f5b4a611120b09047d832ec13f60aa706d382924161a176d06665c4a61802088905e385f1c3f8e0cbb0b5d826ec117609fb05f382bec122e170905848594c9fa2164104b8829242e625c298f9887d8ad8535149048e8354cd5920abf29e487e54a0e208890f71825fc11e20b09047d82bec197609bb04fd8791c118e0d670b6285fe412ca0a490bb683834143953c9844482474c4120abd04de87b8c1046097f0bad823c42fe60b090525822ac11f60afb065d826ec13f61fc7046a823943fca17e50524835bc2c920a79044889f02d5930801060087c24123a0d53062a98824157a09bd0f718338c1046097f0f6985d6c3eb608f10bf98202c16120a4b04558272c1656093b047d832ec11761e470463827142d8a17f90402829942d064741058a87a4c144a0c990f4c835bc2c820a790f20836041bd21691049c8b3842f115149849682afac2936d09062a85954ee127648b724c5c24eb12))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173133a25bcd6d92a08bd3a2a826c4e72a5b34a39ac218c2cc67154ad9ad2cd41c1a0bd6a59ac2224123a0d53311a8248c1a460b231cb087bf4bd2a0bbb0b7d85fec104e0d170b848235498ca1e530b9885b2411ca5ed10489837bc103a0d7f058f829b4178a0a450f26825ac1a16169aa91ac38342d7d62358600970d42ee25554ae1ac30043e12091d06a99d954e2aa08330fd697b541b3a16d306078e4d4123e09ef0bad8236c15b60bc50bf98282c1a160bf30525820ac1316178905729c7543dfa5e9505dd8371c104e0d17046a931943ca609150b208238c19720c2136925c756656a69b11dae8346470397ed58706833dabdab1f0906a9913542d4a1ea504d282fbc11de0bc50f7e97a54177616fb068b85c24b1aa1e5305e88328c11c60b05260a8291289ab3b99042c90352b1ab22e1068e5a3563ee20d6d386ac5904103a2561045d50356eaaa0c210fb883834ceaa1fef05e282bbaceab0d53070682cfc2e7e1fef22e08e5843da6081d0b7282f8c14da79e50621952a2eaab0c012aaac5904caab08bb0bdd832ec3f761f07050b9e192e2ab0b532d6287f4c3e621717255085c22dcab1fad1ac6539563faa6e58bb2ac2d4c2e621709047d833ec197616bb0f2385c5c2e8e1ff90fe98318c13095c558600859046f9216f0ba2ac300416a60b09047d82bec197609bb045d831ec2d8e17170fe38359c2c821fd3046a87eb4103a1eb50f7a826847aea0b99048a52e563d6a264ab9cac2004123a0d6905b487da4eb2a09b123a282c22eb2b1efd2f4a82eec2df60827068b85c24161208d50f2982f443e8a6695066757a5618020dbb0543859041b321758b34ac5bec1a2e17090f298254c2e6208e3065187d3ccd420bc53ff2829aad92b0801060082224123a0d1d05a987d74c98a17670fb38239c19ce08330fd6832ec2d7609bb0fdd823ec170e0bc70f338285c188e1ec7040b82fec130e17bb0b8482c2411aa081d3b6897b442c820bd10b9883324136208a10bb88239414da72c10b7a83084122a0ca30f99945a419720cd9045c821643dd254153a0a82da43ed20ccf0fa782f142e0a0845260acb4442f557415865f97f92a82b091d06a98248c1a460b23058f837bc1afe1e4d05e287c6cffcb33530b8257f9611be169f057799f94178a1feeb3f2c5cfc3fde0d5322f285f8cc7ca1ed305c1952a2c7cb091d0fed820ec2fe6080b0bad8226c104616bd06a651796167e79e5848e8354c8b821ed305f19b494141608db06118220cbb816ee5868e829749aca64c50fd187eb4e6ca08d528728594ca7a247e1050b82c2413760cbb05fd8261c148e09c706b38265c103a72410b7a8260c19b25e68a872df0947f4216b31bc685a5c3d2e0997065d85aec137609fb0ff3833ecdc9262250b845cd962f8e1fc70b5d826ec3d2e09171fd09c9029acb088905a98274cad5209730f39823543f8e0c2704dd87eec15f60b670b8485b2410396e658444909a411aa46690b8485b247dc209bb3532c321c11ce6524b932d619411aa626585e387f1c197609bb0bb39549298cb08bb0bdd832ec3f761f073c32c339cfa895865860082224ce8a0b310b9885b243e6261a50bb387d9c11ce0ce7065d85aec13761fbb047d8285c188e1ec7040b82fec130e17bb058485904bda21771068e82d4c934a09730649829f4c64949a58fff9c6963ca61ffd045f5869616a643c504e99c494c94a3cc106008794c142e0d17058b832ec17761fbb045d82dec13f60a870f7d85904161217712f68932a42eb164a586008347412260e13053e93c942c8208bb055d832ec2d7608fb0bbd9c5a29e4b552504dd8261c148e09c7319282c242df61efb05dd87eecc6896325860082284a2d25d258b6c83362da4b17cb0f3599702ea4b792506a955496190e6525848b9f5128a4b0e3505da5e49618164e2105058210cf2417125868e87d743f4670253e128fe842d66378d0b4b87a5c132e0cbb0b5d826ec13f61fe7067d8f604c44b0b092f688324af84b0c01050b82c5c19761fbb045d87f9c3df61641058487dc42ee20c92b812c30041a3a1fff23f094f44eba2165304dd82c242c820d1704cb85a84177622510b5982c9ca78b083d05da822fa878b0c01068e82d4c3ffe5ac505b9825cc998a0b09045f9c3442c820aa10b509db143eba0dfd0f298345c17760a870bac5db162dfa1e5306be8285c19760ae6ad62c347416a61fd3326285c5c112e0a5d065d826ec1bce2d7ca662c7becca8a1fbb058b5931618020b530fe985c5c3e2e0897065d85aec137608fb040b87aec7b0247e1058490044192567458b8491d1611f616fb0f7d832ec17761fbb0bb398d16150e0b173ea2c3474798240a10f2985d643cfa1f5cb2a2c2d4c12e625a0bca2c34743ffe7d790b84823ec19f60afb0b7d832ec2d7609bb05dd822ec3d0e1e470bb385c5c2cf608070bc385d1c17ce1e9704bd87f1c150e08d5047292a143f8a0c2527c28387c3dde5f85040c87d741332175904fe822faff0b0b2b049c57e163cb20d450b4253e168cd21fc5061293614d309478585c982f6c1416087f25c2c236c556973858f418308c6e2a1e38a1c2c7a0c18467ef906ba5b6163d0661f8a6c2c2d4c3f5a17ad0fe9820543ff220f50fb75a61617926e85375c8ee4c12220e0d0ff785f947a6d6e8586008347417020dc13d428e8d415dd7a859bba87fe41a8a1e58a542c2004123a1fff2c42835a416d217690fb48595c176e16cf0b97822bc3d5e2066ac42c7ffca40a16ff04ff87fdc10be17df057c90de4123a0b530fff94be43dde61050fe9820cc92d20b1d1914914848a0a46050459879bc177e0b8504d18220c3dd27d80a282c7ffc17922c5f06f085fcc13d645f905df584163ffe1eb3040a828548a420e1f0f378278c16323c3ca302c2d4c142a17e50fe987fe411660984a902d19a4101a0af91dcc9d014d80b5f410f41821fae80b2e352f7c8247416a65bf90fd687f4c3d660a1504b991484163a6c512794925a418a6388f05ed91f042fe60a0b377c56fe6123a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ff06f78ab6c1afe087f0f4183094139a5f40b5cedce74973b0e0d32345ce763ffe16ff0ffb85cbc2fbe1eef048e83094e33a6779229082f6c163a0a0b24b48236c59e9719da48e82bb4166a626d0600834743e9a08cd068987dc43eba4bad0b205ea763ffe08bf0fb682072953b0c2533bc5ca76b1820d1ca94edcad4829a511d248e8faf41112709d0b6485c2411f60afb065d826ec2e2e1fc7278e5c2761c1a4269070e823543cce0cbb0b8b95c729e3b571d046a5dc761c1a0e1cab8ec30041112791d0b8482c24166216c90f989d474b8aa16a1068e838347dc209bb332c5d47616a63d81040a826ec94b1791d8706919a2b23b09cd0f3f5a476139a09f6a48ec7ffc139a167ea88ec7ffccb1a69ad27b687dc4803a08d5210e85bfc13fe09370ffb85cbc10be17df0fff82be486f2501ca10ede07416621709057d826ec1ace45ed05a9919b4f3d9781d85a997334ec5a1fd30fd69f8b2a03b1fff3bf6822fa803b1fc72666826ec16620afb0b845dfb63ffe7ded0f2082efc3d060c230bad85fcc1496265d195a957b287db0b350fa65f7b616a65ccd2c9687f4c835a762caaf6c7a0c142258eca2f6c3834565579ed85a99a3b413a60a152e668790416621709057d826ece7a246693c1882034195a169f065f85afc18de0cf9265a87f3c11be0801163082cfc19ee0a111f668cad46f321e830510963b66c9a0b50b476c2d4c3ffe1fd33b1682cc42e120afb04dd8359c98594f6d85a982c2411f60cfb057d85bec197616bb04dd82eec3d0e08470b6382a9c1b4e1fe7043d8201c2f0e09a70f4b87f1c1ace0a87059382354b4da666d3d3682d4c13a617733c18833342f5a0b0cb336c2d4c8cdb09733d36db9543fa55a6d8fff822fcf8da0b350566989b62e1a0b0ca136ccad416a17c6d85a9825cc3fa641ad05989d6b4161a43ad05e4832cc166a0c01068e82334975a1f5d0b8987ef414fa1e7d048a82ed42f6a1fc10f7a822e419b20d78a5d6c3474146a08210b1e82ed2875b0c0106e08ae443cb2174504495d6b61a3a086d3a16830d43eba08b527165a6b62e2e4751065d87dc4c35b08fb0584506b618020d1d399682c2411f60cfb0b7d832ec2d760bbb045d831ec2d8e0aa706d387f9c134e0b270b20832d4a15a08cd058687cc410da742d0fae85c4c3cfa4b95048a542b61a3a472d048a85c4c2e8a1f5d04d087bd41b6a0a3d0bda51cb61a3a17e50bc88224c3cfa09a0b996c30043ee208f10b20822ec15760cbb0b5d87c1c3d8e0817048a997341125592d860085a5c3d2e0cbb0b5d822ec19f63040bf16c30043ee2174d386a538b63f7a0bb4bb16c300416a6782d0584823ec15f60cbb04dd822ec2e2e0d670b2087f4c3ffe642d2616db954117d742d91288798c1099642d865a85c349719782d8600822241a3a0b530fff87dc411e2164123a8822ec15761fd3065d85aec11f61f070f3385a5c3d8e1709048a85b246b1a08bf32e687d742ffa1f59069e85cf42d6565cd8b4c8b1028b9b0d53276685e4c13b60bdb0bf98282c3fb66acd046d87b4c2f660822a766c354c2dc66cd10f6959b36123a0d5307118248c2f256acd848e8354c17361fdb062e87b4c170646f8ae66c2d4c12e664cca666c3004178e34410fe35933618020b533ba682c2411f60afb065d826ec11760da70fe38590411aa177310545dd36180208890fff87dc42c8208bb3328832ecea9a08fb0f3382d342e1216c9040e82cd4117d754d860082d4c971a0cbb047d82f1c161208d50fb885dccc89a1640a0a6c30041a3a0b5336ba9b2d4faea418d32c69de34a09a09d306098794c2ca60c3d0fae9c4a410fa08d50bb9991342c821f713d505913615760dbb332885aec17760ba70f538b632a09b0d1d335a9b6343ca61653061e9bf443eb9778d86008285c162e0cbb0fdd822ec3df63040a5c6c300411760aa706d385904161a1f7105665b6361a3a0e133e12908343eb9658d8bb38239c19ce0cbb04dd87eec11f60bfb0bdd9ff42831b0c01068e87ffc8fea66b5388682974d11a0a17070b8345c162e0cbb0b5d82eec3f7608bb051382c9c3df616410b8482c242d421f31045f85bf48a49688d868e87ffcb1aa4735045f85bf43ca60913053e859f43cfa730d067d85bec2d760bbb051382c9c8a49730d860082c24b8aa08a124869f514bd2a1f0705dd832ec2cce1f27045385bb418ea1ff4a486c94342ecd710d8600834743ffe5c0d210687d742ece1f670673832ec2d761fbb047d8205c2f760b090b2085dc4192671a4a106c7e8ca1ca1652ae06c30041a3a1fff050b8385c1a2e7c25065d85aec177653d13ae885d9c3d2e0b270584859043eba22510b5087e8ca78a16b2a3fac30041a3a0b530fff8274cadea0a17048b8345c162e0cbb04dd82eec3f7608bb0bb387f1c150e1efb0b208235416120aa10b50825cc16e608bf3b6287d741bfa1758ab7adcdd418020d1d05a987ffc8eea1709058485cc43e6208bf287a837f43ca6095304b98284c167a08d52e2a87f1c2d4209bb069382ed2a1eb0d1d05a987d742ece0cbb05e38379c11aa1f6304b98594a8eeb0b53057d94f44137609731bf05cdd63ffe08130f2985bf4117d7d75844485b24ce896d75b73282034d96a0b533772942d4180266b5041987eb4bb6a09b1346a85be410b20e0d046f87f3c2d7e169f2ada824741a3a0d53054e822f43eba17670706832ec2e7e08fb05e38799c836a1709046a820742ee217310472829b43fde0aef05e285f8cb76a17f30bad8208c17061ebd0f698791465da083aaddac24741aa60a6b0fed85cec3c8a1ed30f5e831cabb6b0d1d05849d154abc208faaadac26c41c1a16bf0b4f9a6d2b36b291d048e5a6d6197e41b50bb89bad4ecaa0aeea0dac30042c82455126325bad6184217710ff782f14cea966b585a987f4ce2aa08973b2a826ec7b0172b5bca29c99415f25cb4a15ad359410266fd0ae5ade2d4d96b0b3133a2532d610021f09057082784870a1fd6bc5ac2d4cdcca080d37729bcd4a16b09d326b28204cb0d2) (ReplayFast.packedGroup 6 0x168b04c58d9342fe60a0b068582e6c1ab61fdb05ed82b6c9d857ca386aa85d546c021717044b832ec1376092710cb83834d1475d23068e5228ec4460c5506aa85d546c0217170f8b8225c192e0a97065d85aec13760bbb0fdd823ec2ef60c470f5d8361c3ff6752318705748ee60617fd0f9e87ed2ea470889064585a2c1316364d0bf98282c1a160b9b06ad87f6c17b60adb04118ae841b065ec105ab99b0cdfba0c57066c82c24dc920b790b949caa2c44730e1064585a2c1316364d0bf98282c1a160b9b06ad87f6c17b60adb04118ae84bd820b57336187be418ae08a5266153f0e1b4263c306a98c3841916364d0bf987f6c3fae73c385419ae0c3da563c39e8687f6c2fe60c8b18705b70e3d521e69062b82d441916168b04c58d9342fe60a0b068582e6c1ab61fdb05ed82b6c7a1a4ec395d08208cbd8266c3848e8354c1c4a52c3062e82af4170644c2a961c24741aa60b1d0f6e8590c13661792a661c315ce9875d5d23ee5530e2fe61fdb1e865130e3da60c330bc95630e1846082306418fc82e1870a1d0fb6823b481877e4305245fd0e3ca65f43bba18254ade871e5335a18254aee870d1d05a98304c1c264cfcbda1c7aec5b8e6a64b5a1c347416a60a63043187d7410261fd2bea1c21c459615d438bad8ee82da870b533132823543eca1fd30b8b9de0c112d5943b3de85d62d2870e310b825250e1532169935de5450e1b1a0a0918338346afc87314705a95790e180a0df8b721c285c162e0cbb0fdd822ec13f61efb3fe85690ed35a3600b521c5eec49ea1f5cb921c7ec42e31524385259160c2fe608831aa35710e10220b50b621dee0c2e114c4385089b612e88736010b8b8225c152e69ad065d826ec3f7608fb0f5d87fec2e127b8305e891b72df0709fb05fd9de0e197609bb0f838285cb7057b83a1c482222b70708e73ea25ae0e1316221d068582e0c15b60822a1c1c79b411220b28aec1c2004123a0b690bb48ecdaab0747453a4182c228b07091d05258792c2fe60a0b0bad87e6c83816183840087d4416a20a210f485ba0e10021f090b8a837942f120ae10b7082d42b5071fa90bf85aa0e2dca0a44a541c2bec1a4e4e02a941c222416a60bfb06b38225c14923c75040e5d20e11120d7112889868289070af9344185bccd8a16883846e9780cfdaa7f02a841c290c15220a78a041c284412e97f03b4819dc0c13767303067b5dc0e7dc20cad0b7b8220c3faa1e8d048d8c6341a3573038600834743d760c8706938239c3eba29bd04fe85ed4156a097d0b2087f0416b16903867b82384136e16f307128c8a4dbf97e0386ca92ff2bc070a0d0b7b5b80e156a1640a701d0ff42e120b090f989d7728c07088905a982fec1ace08971f7082874175a17ad32fe5f00e87fa6402ae01c354c3ffe094d0b26836cc12d9640384448b57448ba75fd0b8482c2413760bfb06b38fb84143a5ffd8b64822a414914ffd86a985d4c2d0635a305e151ff6116a0cb50fae828d42c814bfd85ca8f4343fb62dc93f2050ff618021e6105b085902dbfb09a322fe8294aebfb08e7048b97bf2cbfb21e10524517f666223e34bcfec5a0c3c7159fd8fae828d4f5c149fd86a985b4c166e0c0f1c9a881347a615efd868e96bf4eea209530bda87ed42cfa0b3d0fae56bf6765a0d1cb57ec247418a60a530f7188ac2c5fb1ee5059450bf61a3a0b5304898284c99fb1f5d0fd187f4aa9fb0801048e85bcc2efa08fd2be09c9f48efa16d504ea8363c3dbe0cef0bf782e8c18e20de3346e87e4a8efb0801048e995f4aafa1f690f87838bc3e9e0ccf05d1831c41bc61f933abecf444cd41557daf3e82472cafb164f04f7879fc123e1fa905d1838c418e20de30fc98d8d43fe15e7d862e82e6c2f360c5b0bf98202c1a16178b04ed859ac1216627cb93ec27342f9a084eb13ec20043e12647d243e87b4413a21677279082112c8fb0c370bab87d5cb0fb0ba3343ec378c3f25487d84009bef43f522c513bde828245b5a2cb0b7decbc44bc820a8ebbdec7ea458a20c08b3dec30041a3a09990f4c9aef6cb621f5ca5dec34743fd208192f4a87d72877b0d0b04858b142bb7b47dd38de936f6141a0b3ebadec7c242eb61f5b0bf98202c1496174b1e7a526f63fd60b74b8dec5bcc2e1a7ebcb0dec247c46fa1e7ebf5ec5afcfc7a1fcf057c92af2ed7b0d5305298314c9a821ea32d5ec2b8c4e516abd8be482922957b169f325e8faf411be173f065f82cfc58c67f390611952f615064968b25eda6b4c7420c0104449c4f4197608fb05e38219c3cce1709058482f4416e208f10fb88292417f609bb0f5d85904116208df065f82bbc3fde0ba306b695b74167e42dd04198235411ca45cd0bd287a0c13d24e54b89ec222413f60a07211e82922fc7b0c250fe282224a3d209bb05fd87f1c14ce0a490ff787f9415de08d506b290d748ad1423d868e82dc42eda0b093694823ec19760aa706d387f9c161a08cd0b3e82bd42d5233a13bae500f613ee691d3a888314adfbb0d1d06438239c432e65cd2bc051f761c1a3a1104dd87aec15f60e27069385c24161275dd20ee5777610463b29237c53776139a2c62baeec300411120cb1266085904149216a104fd836d419761f8d352050776180270b10600834742c8216a13d2c55b7616a60c6d166d51b761002091d056a827543dbe0cef05d18273480f142dd84338799cf6b95cdd8400824742daa09d50f6f85fbc139a0de311be9a376446a094ca46ec2e7c2de609cd2a5c583763e120d530b5283694133e16f33eae5dd763fca0892abaec305411da08d53daed0d7410395b5d848e8354c120617bf0b79828448709435dae6882d4afabb0a1139c25757611121f890b2485bcce2b9555d9fc687f6acabb088905a9837243eca22f5040e52576c8d26e64b8aec222416a6529d05648372412ca1f650f6485c2411f60cfb057d85bec197616bb04dd82eec11760aa706d385d9c2e2e087b06b382c9c3fa61eb33d4e82be43ffe505d0406991a486f1505dafce9ae743ffe4b9d042f57e763ffe))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fdb2f6050e2e19725a8abec5c7c242ea229c10b8885e24e4a621c13ca08de62f3170c01068e8249c164e1727065d82eec3f7608bb0bb385bec2d0e1641058482a84fbd21758bd45da90c2c815a8baae9836842f7e16df2f858cad4fca61ef7041b85bcc88e60d550baa827cc3de65f0b284593c2c15fa23211dae5422e19162e912045c5fcc17367940af85c792ceda62c60a785c383410021f09048e87d0c3f7e6ef33cf982d441a2208910b8885e24aaa60c650f2082d041a82740b1d169630c2eb61f5b19f19d6f42fe6080b055c85ae413720cad04ad82cac7e2a310106418d65418ba5ddd045e8338c177a0a6d049a87fb43cce5c0b865d8229c13ce75d2ba05c30041aa60b7d047e9e5041736179b0fcd85fcc10160a0b05a5834ac2ed61f3b061d8232462020c3906568fca43da616b90bca8264c18e60a6d0ff68799c1ace0cbb04dd822ec1a4e16410f9a85ed2f3e708010f84829442fc208112aa985e24184209210f7299bcadde70b5306e782cbc175e61f0b379d2bcc86e60c4f04c78353c87254af3868e8e8b4464227932c6182f643fb209d90bad87d6c2fe6080b0465822ac8b02165b049d9934c14f20a6d1f9082374154617330fee832b42faa1fed0f338359c197609bb0bb38349c537a0c7f0fae50dce18020d5305be85df411fa794115d685e6c3f360c5b0bf98202c14160d0b0bb5878ec19960cab061d8242cc9a63901053c85ee414da1ed3046182f642f2a0d930b99832b43fda1e6706b3832ec137608bb057d8349cc1654473af9982df415fa794105cd85e6c3f360c5b0bf98202c14160d0b064582d2c1a56176b0665832ac3c96090b070687e3c145e08010f8495acc16a208910b8885e24aaa60c650f2082d041a825c51046485ae4195a1795070e837143f8a0d6704dd8f604103d56b38400830043e127a530bf082044c9a60d810bc4829b4184209210f72828742f721e6706b382f64197609bb0bca822ec15f60d2706e2982ce2c8217090be087ed2be673a2d11908b1845d223b5d2c6185d6c2fe60dbf040087c241a3a0b530465822ac12b61fdb15d087d6c1016174b0595908ccf4a617e104089934c1b021789053683084124217c90f72829e41c1a0d83050e8799c19761e7b0f938229c10a20bf50581831d2846708010f84824741a3a0d5305a8822442e220e0d0bc49554c18ca1e4105a08350467c63101049c82324157209b90b5c87b4c19060cad2eee836cc18ba0e1d0b8682ef412ce0d67049a85aec13760a27232c5d74e2e8617f4aae9deb4c2de6282d0bad82b6c2fe60d0b05258262c656a4052a0e9d5b4c2f5232b51f6693b4e3c9676d398a89e502ada73d9d14669e5045d217ad3b9698f674519a679317485cb4e2f5232b51f668792c14161f9b33c95b34e123a3f2104dc85b74d10164d3840087c2416a217e10408836042f120e21317e5834e3e120a51044885c442f1255530632824c411916753bca98308a8ea71f0916308e8b4656a0b51040885e243dca50830455832ac2fe6080b2ea15d54e58c232b4aaa9c20041b0222ed05305e54e1aa66e5310c45a54e1af208550fbc5c54e1aa60c8b1b2685fcc4b297e538f3487e3abca717d90fe15b94e123a0823061182e0c7a5966538fa885d44f4a708010f84820442fc2225cb929c20043e121f9b062d8282c1a161e4b048585e2443820d80b229c2e6c3f360c5b0bf98282c1a16178b0f258242cf6c540538fa885d44102217e1132e53e4e10027993048e55e4e185e6793856f9e5028f271fff3ca094e4c2fbd6b938f5d87e9c5b8e0b2ca9c9dfb8c1b1d639386aa90e4e2eaa36010b8b8225c197609bb04939578acb270b6d0bb69030af3270ad50b6a87b5413aa5892b8c9c22ec3d7617bb3ae8832ec13761fbb050b8225c19ce5f42b349c7c94d8854693b8f1834eaf5276e030fae56a4e11121ebb128c826ec11da0bfb237191ec414915c93863897372d927088921fe87aec4a3209bb0fb6823b495c55893a0498cad4149617f30bf59178c15bd4093b38982b7afe2709bb2f89c7aeccbc56f1385258833c2fe6388eab89d904c15bd6713b2099cc4c7a1a1fdb0bf985fac8bc573138f7c9444c3f5e08950f41828448bc61feb060d8202c1a160a8b0fad87cac16a21fc304dc878e2a2271f090f7c87ebc3d060a1122f185fac3fd617f304058292c11561fdb054587dac3eb60b510fe18224417720db904dc8f24c2f117413ba619518aa8272c6306115904ec7c61ecd046f8354c3f9a1edf3cf185bcc3d0645e30bf587fac2fe6080b0f8d87f6c3eb61ed30fe182b8c2f660a4ca5f1c354c2f2a30f9124858f8e11be43e387069cb8ccbc65ae326f1c26ecebc70d272af1da28c432d65e3af71830028bc71e8320415e78e155a16a330f18b1d42d1971e3850582c6aa3c70a0b064d5878e15060aad0f3a5fb8e125a08deaf71c25842ec21640a771c7a0c14221f511d74825d28dc7288d05a95eb8e13765ae386b38d0d4f9c54ae385fd9030ae5c71ebb128c826ec3eda7ce3bf218e842b9c71e6910f69f00a99c708010f8485d443ea21fe1060888972b1c71f0914e08cd843ea170e39b2687d42a1c70c0933508b4442f157f639e4485d6abec716951c7a8f4329ec73a8d1b005dd8e18024943068e59d8e110654bca3b1c2a642c817b6386048282410021f090fe8830c461116363840087c2410e22c08aeb1c36842ea16d63ba9287c0cd2417563869691d12aac7692105418354c181659b527108282c17067920a8b1c308c11060a832fe05f98ebaba5dbcaf31c20043e121fff064082a0419c20ae10b7082e243f2e1e57066b87b5c2c6e09370b9b82adc14020d01057c9918aa8c75d5d38de5918e10b26dc327e19c18c172a555d1e865c18ebb460bd704969ba8c18ad7fa3856d8f68c58c56fa3860082224caaa6f8331329ed0c8e8a5d5d04dd82c2414920a6706b3825c4cda21640aed1c2f5c91467ca337518315c14c208a5058585c2c998617f3050587be417361fdb046d8ae8416ad6ea38fd482d441916) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ce339e18d932e37708010f848322c2f161f510ba88282418121e490fa08348418523da0bd5dc5e2c109617f305058292c2d164ce2b15dc5d6c15b617f306858262c80a54cbb860682a445d221750b25dc30041a3a0dd505ea836d419bd48bb8f7c829bc141a1e8305089c38afe774dbd2f9dc7ed4f5b617b4a79dc5eec4b3a356cab9dc30041a3a08e9067482ba42dd217b704e782abc1b5e165d044785be43f524e5b2b1d964ecf2761ef92acd5e4ee2de6613aac9dc5bcc8276613b3c4d92f6c119d613ba12d8b14282774e3b04679096c58a2789aa71dc2594b581763b85a1825e2ac770da104179b76cab3616f33c4d87be4119e4bdb0fca8359412ca3a1104dd8321c158e17a7060b82564136a503b04978fd7487820acea81dc222416a6300d052485db4143a1e67065d8211c2e2e1e790fe985ca4e68216cca5edd4f6cf5c61f46a9edc7a144e1a0ca305e89372c14a56ddb8ffe8a67412b21ef90ba79676cf3b72e911ece5676e141a0a2eb4edc34942d1d49db854182194955151db8fda85ed4ddb61fc10f9e9ea4addb70c01356d835643d421640b36dc8df41bc6757cbd6dc3004d9b60d1cb56dc3474b9b61fb50bda83564146a097d0fae5736efbd20d1cb66dc5cd4b3f94cdb87099c64ae9b71ebb04dd9f38c74220a1515835636e123a0d5305018380c2da6164f0b799fa6afeb7460304dd87aec95054f5b84fc87d849bc63f80b3adc22ec3d7617bb065d826ec3f760a17044b8339c79820953217e8794adab70a3928cd837a2eab70b15044a9466c5759455bb195920aaf2b70c01068e820643fd27a8ab8adc7aeca2b70c8704739f96a82b71fd105045f96e2eb277630fac5b96e2fca290ca72dc3894111d765b860082c24dc92465b855087e62f4b70d0b0bc1898b2d4b70d5305298314cd5fa16a32d5e5096e98b6091d04858fa246c594c5b848e82fcc121617f3068585d6c13b60c5b06298294ce2021edd1c045016efec617c2bfcdc5f6c70a15f9b841887ab43d194f9b864c85f941589579b8f5085ed2cf370a31159490e6c123a0a5304d185a8c18ba5241131450e6e17361f9b0bf98282c2f161e4b15145566e2e9e16f31e1a5166e3d760c87047394304798277630bac5466e10021e390460828e2fd3708010f8482f0c93fa175b046d85fcc14160bf305258212c4ee14a9b840087c24172a3d0d0fed830ec2c7617f305058342c2f160c0b06a589dc2f1370d533e8d9914c14a664010f5187b4ccf020c3b0b1d85fcc14160d0b0bc58302c1a967b62bd8dc24742f3a1f9d065b8343ccd9a7d1b04a750c6eeef20a52be8dc276c2fb630d70bf98342c13520bf3062595902f2371f0906a98276c1bb60bdb0bed85fcc10160a0b06858292c3d560a6b049d823ac18963d31260d87b4c2dca16e30bca87e942f120bb10ff89790c14894c1b8f8487a8c10ca0a830b99826b4b3e1581b8f848354c2f4a5b79057285b942f121ed30f568f832dfd71f253a618d8042e2e0a97065d87eec11f61ffb334952fae1aa61fdb124891be2c7d716a3053289912fbd709cd0506826fadbd717d90bca537ae3ffe5e6320f59a7ac7d7a09cd0706859fad3d7482b3195987ac1c1a6e2ab0f5c7ffc177d41eb8fff9bbaca996167eb775c20043e12091d24b583684f1d61ed106e882c04d23a403d04fb8276c8f824ddd3a8885fcc104616eb0f8d825342d7a0d34bc75d23ac7d7a08e1393e523ae3e120d5324159c0acde2609db06ed82f6c8f8238fd31958cad42fe6080b050587c2c15d60d1b0f4d85a2c11d608db0ba887d441846524b0644824a44cba179506998af32d2d708e1052b525aec2d6416b2a65837dac2d754cb051b505ae10021f092bd58e3f45d222a6116309e0ac9056403d1f5e82734e4fa092f04ef825fc14fe0b7f0bcf879a4ef56438b195a9638c745a0a112af687a0cb1860a21044887d6c1b021789040585d042d5a49bcbbd5c27e4a65557aba3d59532c13bd47abadd59532c125d5babaad594eac139a1ef90b3754eae905609db05ed85fcc14160b9b0fed8236ccea555abaa5587aa43eaa09550f349c9f490566f130bed8342c18967e4126559aaac13767aab2e5585cfcb796178ebd55c2dfcb7960d4eb555c222416a60bfb06b38f7042e5a1f2d0bf6572aec0561e4f3af1532ae2f3e5bcb04c7552ae815609770bcf82734a8266f1333b18cad4b7967ecb0f4f502aee996572b053f82734a826676306df55caeb4566e2b359585bdcc656403cb595de4ac2f9a727d2995c2294e715632b848e8354c13b60bdb0bf98282c17361fdb046d9458c1045792ba4159bc4c17b60a0b046d8308ccec609bf2de59672c3f1d6e2b9f5e920ac17b60a0b046d8308ccec60b3ead15c25fc139a541333b187efaa45716a305329810284570c01068e87ed48ffa17b4a615c5f9448f5742b95308ba4458c22c513ec55e0ae2f9a482aac15c5f34c056482b85299c0ae2d4609a324b4580ae13b60bdb26e585fcc14160a31041882fcc2d16265d162885d42b797751106298276c2fb64dcb0bf98342c17e60c4b31b19def29b9709db15949572e2fe60bf316285172e3cd208a505845672e1b7e0c7f0fdf829bc3df208a521c99d04afd970d9f3b6582bfcff160c4ebb65c7e3c1a3a0b533fc585c8c3e4608a30bb7822943df25f4b266582c24a99658cb05bf5332ef19674cb85bf9532e9bba09cd2fc58308af19770cb2c65c23ec19760da723c55c32e2e125ed106fd85aec174e478aafa5c22ec15760cbb0b5d823ec3cce177b06238331c174e0b093a25831544e6e171f23c58354c16fe4ddd04e68378c46fa082306118276c1bb60bdb23e08360c2fe6080b05058874c3e160a6b0fed82bac1a36168b0b788d50c2f921fb311189492e3e12091d0bc49860c17c27e2104ee820d2e8970889050e822a45d79444b85258792c1a9617f305058342c2eb61f9b0b1d99d4aff171fbf3dc557e2eea220c5304ed85fccaf170b9b0fed9e54a8f170d6d21f65ee2e1b7e0a6f045287be4e71743933a6154e2e1736) (ReplayFast.packedGroup 6 0xa3f0b7c85b7c842e0cdf06d083834c9f60db4a24bd5e1c12397897baa99cd1ab12f5f672f7c85be4fdaa4fe7171a9025e842e65f8bf8bdc45cd6ce6b87040082474997617510f8883244e4a679170bf985d6c10465ec10bc1820ec2c760c5d04058342cdac6088b06a59885af22f080105f987c2c14966216b88bc200415e60b951e869d49499761fdb041d858ec2fe6080b06858322c11160d4b0ba887c4419226217b1bd83602842f55632c0b82e547a1a1fdb0b1d85fcc1a160c8b06a59338ab02f0d5322238cad4e02f0a4b06a59490c2fe60d0b0bad858ece1814fe786d09839c5c6a08a50bba997e497ce6fa33f3152f9eb3ce169505ca8f4343fb60a3b0bf98382c1a56175b071587a0c142265a73b205679e10020e0d1de687a0c14222e9116308308c656a175b0fad82d442fe6080b0510827ac3fd65553043a85d0412e952e785a887d6c1442089104059554c934e1788ba73c2004779a508b05488b1848ea632b5049082d4412825552b073cb8d4b94e65f8bfb3c7a0c2c715f678b7c9a99c1b42496733b355d9eb6f61ebab3b3d359c132a0d9536b390d9ad6cf0c8b04c585fcc1a160adb20c350d9ed2ce4447047082cfadacf08e1067b5359ed2ce16f304529659c5b8e760137755659e9e762dc6b4b3c23842d3d4967848e8354c14060e030b698303c2f86175b056d85fcc1a1617bf05f98292c13167cfab533c2294c1ba6466b933c7f14184a0bef1240823baf8cf176b067585fcc1c160b9b066d9630ac8cf091d06a99d69c14060e0304818340c181e171d054e832fc2f8674c30bad87d6c11b617f304058282c2de60b2b0ff582f6c2f7e1ef904b796d74eab645e306468294aeb4f6aa70b7994eaacb4f1e830508957b43c7209b90be15269e16820c653fc25469e17e60c0b04859a4842fe60a0b068585d6c18760c5b3ca951a9e13720d8105a09f6a2d54f44fb0fe2830943fde0aef2dbd89202f94f44472e53d558c76b96ca78444822ec5d7a2519065d822a4c35978a784069eeec13761ebb06938239cbe4d60a7a3c5908ac3f7a53e0af93c2834d64d6f278bbb90ff419ed7727bb5e96de43dca3c7ca393c599473217b2786f2879b416516b27a9938337c11c264baa993c28bc5b8e0b3f3e93d736cfe755d27848e8354c1c4609230b7c9649c1b2a69fb23c25649ed3f66c04b493c276c17b617f322dd5449e123a0d53366383714a84e0e2305698343c844e094eb313c2fcc1816366d0bf98282c1762178b0f259056c4b8142278b92837bc2de60a533d8d9572c13b554278b7c91f1cb04e7827850687e3ab04f67c72f0187ea4141a4fc716288302c14160c3b04cf953ea9f8f099f0b799096c8d8d67c7850685efa8f8f091d06a99371c14060e0306078593c2f864f470fd485d6c79125986a6e3da71c3cee1e8f0fd49171e890e176b2ae599a1ad38f72c72f6385bcc2e4a0a8f218d98cac3f1d5ec78fd496b1cc27671bb0bf982fcc8d8f789b3ea398c02b58f7c4716288a1347a1972c7840087c242da21ed104db9f80c9c0d6cc7840087c24d10e080d21a383684fe8e16d106e8836242f6e177706078343c89057f47a7a38b8d4a46a6b46a7a3c24741aa60a0307018593c2df2405b16285ad1e2df253473ac35cd1e152255eca9a3cb144aac665f8a1a3c5be4ac8d7d47840087c24fc8e0a09060487ec417620d810be885e24149617f304ed8314c14a609e32b805f91e18960d0b0bed8314c96f60a52ab23dfb54f48e523536235e91e123a0d5305018380c2da6164f0be187ea4c5757c479e868c424e3756c47adc3826541b2a2e3532fc9111e1aa6556337c385fcc1916175b26718308c1a96524305418bdc2df0f0a4b0fed966eaef0f0e0d041755e1e12164e2136b19e96af70f4cdb386856e1eab0e7586b5c3ccad414961e4b06a585fcc14160d0b0bad87e6c2c7663c0bac3c38342f1d55878fd4838342d3e7dbabcc3c5aa414915987846d82b6c14160d0b04258262c850d4187a9c58208afd0f0a17068b832ec1776176705439f96acd0f176b0475833ac2fe60a0b070582fcc10961e8b2143c3024aa0e0a08ae43dc6ec2fe60b9b0fed8f434c5766752a243c7c241aa61ea5196e5a21eae7659070f848354c2d4a1ea50f3b87a3c2df21fa90b79838942f2a176b0475833ac2fe60a0b070582fcc10961e8b16289def41412550705068267aaa0f08010fa885d443e823564ac83c20043e1266070b6887b44181e0d0f04db9f80c2df24e078fd49d81e1c4a527b0ff85981ee7f61e9504ca83654112a0e2504a78593c171e178f040087e3c141a40070f7c99fec191e7d5d0508957b43d06171104dc8fc5416823798a003dbfecfff709bb0f5d91beadff71fc706b38fb848ff60a1cb3fdde76c917547fb844482d4cf9c63a110bb98f01ae7f7091d06a9907ec1c46092304a785be43f5259fb162882fcc2fe609db0429567ee93f669fb8506821fa93f771bb0bf98214c8b760bdaa0fdc24741aa662fb05018380c2c9e16f93d7d9636a8df765e33af15ebee58a20bf30bf985d6c2f7e0a0d0be158bee99f616f92e7d5f3ee656a4ce2ae7dc7e3cd9f70a0d207d533eed6f616f93c9d553ee7a1a425ab27dd6dec1a4d44fbbddd826ec1a4e08e73fbd9cc0cb9b60a350fda503ee2de6455abfbdc30043d760c8706938239cd14616412e6d95e6c16b15b7b84dd9eeead6f70af939bd52dee13c64880b9bdd95ec3f52757ab1bdc7c242f120be110e082544181a1e90babdc5bcca4f62a68b2bdc7ea4b2f616f3233d565ee10020b9b0fcd8316c873617f305058342c1916178b0f258242c18126a7b06c0519ee1002425b2a3d83602d4f71f0906d892eec2f11527b8bc58312ced0217f3068585f6c14a66a812f80551ee123a687b06259da041a167f9ab43dc7c24123a0a090604820c41b621789052585fcc13b635c9062983174157a2530bdddc222417f60d67386152eee10021f090f2485f446aca0950bedddc6ec2fe60bf3052587f6c7a1a59bb059f516ee1416168b2029566ee1aa6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6daf869582cac2fe6080b05f982a2c58a24052acd7c7bc415f216f320579b7dc656a0c7f3f57c7a0c142262af2b5782bf4f94d56afa85785fcc17361fdb3ca08d934965e6c4f346796bdac55f0801044a82894a15e17f305f9830ac17361fdb3ca0966ecfaba55ed051091a9c11b150af86459c8bc965d40af8506831fafe5f0c01047d85bec19760bbb045d82a1c164e1759307b91d8ad65f0e0d37fd52cbe10020b510fa882884aaa60b410ba0904bc2fe60d2b0bf585d6cfece45e30fe1823643eea092b043a8342c17d5412f8615827ac11b27f67059587cac10160d0b0fad8306c3f8645e30fba821d2e45f08010645834ac2eb63d9d05a887f0c2e2209b92aa982d04fecd442fbca082e6c3f365f0b284595b3ae05f0e0d2817d0e4c800d602f8f7c93b4c123a4acf2ae78322c1516098b053785fcc10160d0b0f418284418560b9b059582b6c11b21fc33fb3832f42dba0c5caae7c200414de0a1105a887d441442555305a09e50417361f9b0bf98282c1a560a2b046c9fd9aad9f17f3050585dac187668cf362785e52959f58cf0fed830ec2fe60a0b0645834ac2eb61f9b2bc99533e3d060a110fe19b34c16a158cfaea79a33e3e120d53068a87b9413ca17890f69820442d065b4f05a885ae417721e391b8a87f0ab69f0a8b04c58202c1a160b2b056d9e7f43d721fc2aea7c7c241aa66e4f06458262c5e3a17f306858299418ca08ab056d87b4c2f120c4304489794c18f16e4fb62785e542ed61f6b067585fcc10160e0b05cd82cac19b657930f41828443f8671f71f905b13e3e120d530532831943da6178906218224416a20bd9041c9010476521fc2a027c7ffc9f1e1ef93887879ba9f1f1fff3887879bce2b609bb05fd8261c148e7a0f0fff9e5042efa08bf05cd85e6c3f360c2d0bf98202c1416167f064585dac2eb609db04458332c16d61eeb044d87cec3c960c3b294785d643eb265cd064c82a64f2b60e1f2c3e87bbaa51f0d53054382eec2df616d9066c97c3c2f2a6d0f25fb8299412121ed304d882b8c3cda7b2706a682c4419220d34af87c354c3ffe08e5398787b4cc61e1683057287f0c1c3e0d83123d5cc3e3ffe67f7374158c3e1aa617530b519a1f417c96d0f8f848354c5782166505a487b4cc3060ae304219243e2cda0c72b887d1e4c11fa5f0b284582e6c3f3617f30505834ac2ed6175b061d9283af41f08890434829a414914a0fba078af043dca08910bca82d4414ca08391f9487f0ae81f0d5304088319416a217950b5c82794f3fa1ed2b807c354c2f4a179504f2833943da659810b4187a8c7c920b04b3fbc5b9410220e1f05a883444dcb54bf7844487ffc2f4a0c650f778af042e626abcb6fbc292c3c960d4b0bf98282c1a16175b0fcd858ecf2826752b8fbc247419ba16dd049c507de18021fb50bda85f04bb414ef7860085c9cf3161fbb05e085a1c3eb15af7be3385e52d5ef7f17224b8ed72e5ef2e41232d54bde137662f78f7c9166a85ef32b520495f3ded35a658d37219fd0a99ef08fb0f7d832ec3f7617670b8b82c5cde8568f7859b832dcbcc570f78b4f9025aa1ef17cd207d583de18021fb50fe087d62beef55b71f5e5bdde745a58c2a7bbd8e847d797777844482fec3f8e0a6706b395d7414916b77bb1d8f3ca96ef17f1058282ec43f4a25c0a1bbc5d6c15b617f306858292c1316426caabbd558c76ba4216a2bbc2a4c92ee08f90706959da92ef0e0d273b989dc114a4eb721c99fd6ccb6e7deaa73bd41dcc1ba4676ab3bd89dc3de2532aa33bd2edcb4ed7a77b80b8354ab4ef6277045290e4ceb6e63a126f5589de1112447704dd82fec1ace08971b0082874cb26727ca23bc7aec1a4e08e72e6d908ace4f9707796289a49aa0ef099f043f85efc2dee77b70be694cac3f1d77b78f2a93d6c3df20a6f28d39074c58a2438aa5dbd9b3417b60a0b25c258edeb2861f58a1dbc321c11ce21972e6d9650a9b6f3b5d3e7d5d6dec742591caadbc3554b48565b7868e835b4143a1e6706b3832ec13760aa706d385d9c1a4e0b0d30535bade57421e90a75bc7aec9ec66ca6ab5bdae5c11e60c550b2a835542eaa360106f987bcc13e62a850b8b87c5c112e0a97065d85aec13761fbb047d87c1c124e0b070f5d8239c3ff64c37040685be4141a4737325d8f13487260b3ea39bc30041a3a0da10b6f9a4dc11d216e90bdb8273c155e0daf0417954dc11c24e5aaa9bd14dc11c2088ea29bc7ea4a7b6789b04675a4de10021f093b1b85b443da20d8906078343cde4e4e37a703826daec6f46373d1b9978c2d7d4637b2f1832faf46f65e30b4f9c8dc1c4a6b56b91bd096cd6ae1fa9211bc2004cf360d812cbd951ea986f091d06a994f5c1c46092305698343c1b5e093f05c98276c2fe60bf3052585be4656a69270b5f8368458a2094f2e6d85c24fcb6175917209d96aa7af08010f849275c2da21ed106e8836242f6e177706079120c2df24e0716e3826da93af091d06a99535c14060e030b6982abc147e0dc30bad8236c2fe60a0b05f98292c17b616f9195a832fc99ae164f21fe9a6b4dc9261bca66bc389458a25986aa6bc2be49eae09cf044f9435c3d1e1fa907129171aa1af2dc70b849a6b4cd26726705e8923729eaf6557210b9b55c2dbe4b5705179978cd6af2dc70bc752d5e3f520e25212d9c6ecb30e17f32bc58308adaaf16df252b87ea41c4a5c86b2abc368488ae16df252b8b14417e61ff306058242c9c422a6134909125c2fe6080b05058342c13b60b5b061d8316ccd854a57a12b8f1343f1e65f929955095e105e178f34d69b924cd261fef057782f149bd54457aab198cac58a26ef3302b8337c1c1a64bab02bd7e5c2f1e758721c957e5e1802170905849ee0cb72e21972e6d82f04be115b97a54e82bbad72f51270f789749cf14e5a972c4b85edc139e0aaf0b7c9ea5c1b420a2f2ab18ed74114a778724cbc20043e1216f3234b87be42e9e2e91163087a0c142232b529738308a8d2f6ac137fd5ea5e842e0a2ead4bc30041a3a0dd505ea85ddc113e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66db06a68e3841b7a6700c440c2d4cef627ffed840c2e94f3f9d0818718821949c0e0b0506389660301030d551b008225c192e09bb05dd8239ce1de21972e6d87d5c977a0c71252085d5b4e030801048e949fc12d20d6905b487da4179e0c9d04ce920044e2e0c5506aa87bcc6c020bed0fa78225c192e4ebf04dd82eec11ce7dbed680e940412d21e57043b85f3c111e56b77280c24b4105da501e48087e5c3dae68f7062b8203417ae092d364994cab9203de01066a87ddc1b1e08df04968229411c27443325f60406de12fe018bc787f34109dde01fd0087edddc036cfb0f7b6b8061ad20b690bb487da4179e6ebf0f87658062fca7fff04dd8225c6c023ceefd00d71fd100256b6ed00c7c24123a0d530bc7820b42e7e4ddd17f39a96ca99609db06ed82f6c181a17f304058282c3e36099b06ad87f6c127608eb0f699d4fc2d060a650b5185ccc9ffa2c1738c087ab4157a16bd0bc49ba041a998801f00085e3c105a173f26de9532bc003092d0fe68213cf04e54cabfffc7aecc7fd5fff8f849606c2dca0df90bca99ffe148a0c6514765effe6f2609e536f55affe2fca579f275f826ecc7ff65e321db50ffe1aa60859281787f343dbe4ddd17f39b9fce1de09bb04c38291c3f8e0897066c8d804a6fe0805237f9c3fcaefe0de90f658d59c139546ff85a987acc15c61fd306298359413b60bdb046a85fcc141608e50bf2822ac3fb6168b2dbc87ebc708a6c4f0b288e402e1ff39bd38a98208c18461fd905a88344413725eef0fd755dfe9cfe437f04118308c1b062c1313c9930ac3f5d537f8677838c48db9437fabcf87ebc708a1e510b288c59c2f720879047283454198608d5061c83594165652bf04058238c1bb60c52b73fd724c2fdd4e7f86a985d4c15c60c5304ed85fcc3e363b370526879b4402d527fa12d989fe58a24236a13fc21c4eaf60d80ae3fc2004123a1fff04c0825a41ad20b690bb487da42cae0bb705e7834bc2e5e0caf064e826743f9e45bf0f878389490020d551b008225c192e09bb05dd87aec11ce0e0d3edfd978ca05e43b710cb9736c3f9a4bbd23be516fe3de2092d375f83714184a1f4f0470992fcdfd60c550f7993afadd7f08a5103353afe16a608bb0f5d832ec13760bc7044b8d80445e54abfa62182b7ae57f6b932b1f54afe16a60d67044b85e5c6bea1fd305e187db4102a7ac0b25fc2384125a7e62bc5fc33dc17ae08df38af832e4fe7e0da126de9074afe7f1f093f3187b34105a173f289f9a96c5fce09db0bf987f6c2e76753f062182b8c13ca0c730f369b4fe2f120c652dbc5d4fe1aa61ed30b41829949ffa63eb0fc187ab4594a5b78a89fc2654162a08950fe2830943fde0aef26de920faac7f0d1d0f5d82bec190e0ac7047389ed4987e63b70bb887a643f7a2b911de482422987f0d1d0f5d8321c11ce27b531db87d743d323c80a41fc7c24123a0d530fa19b7dca34e6f7728458e8b471fa175b0fad85fcc10160d8b04658372c11561f1b0fed85d2c13960b2b049d9f37c3d061683064187b4c9e520c5d1f9487acca9520b93045e997e414da1e6d0bc49074c10220b5106889834c2e220cad0f86859c4183a094d0f33824d4b8157cdf86a99cbbc83a665f937af8fc84188609a30f6985cccf1520cad04489fe8cc9a617e105369467c6f316f5f840087c241aa67d5f279482e4c2d461ed3237c879b42f120811049c82d041bd17d5f8400824741aa60b1d04d182e4c15c61ed33c548224414f209210f8c5c57e18de4dbd36fb9d97cfcc6082d0b9f9717ca995765f86d08b71c3d7670f704dd8cad4c57674db061187b342d060c832fcf925a2b8bf0d1d0fe283094bf3e1fef0577826ec193227b5053d8321ce2b61e590bb8858f4972a5d80afcfc7f14184a1fef057795e7e2fca0c992bb751e7e16fa5e9f049694e4c19ee0bd70b5f832fc2d3e0af93ca09b67e3f360a0b0f25936f4c83d659f86a98290c3f8616830f6982b8c13ca490ea8cfc307418420d6704dd89ed2bd3f789f04708b71c19ee0bd7046f85afc197e169f0f5d9e50413760b9b0fcd8316cdff617f305058342c101a0c8b0f258242cdfdd789fa28f82034a13e1f1f06af9987aa13f52352d8f5827e152a32b505258252c2fe60e0b0695838acec81671f85488290c86ee1fc2ad8fc2004123a661f056a85b543daa09d50b6b82ddc107e0adf057c9547e85ee235d22f15147e18026ffb275b826ec15f6170706438239ce2b645cb0b8485d64c76e72f6bb0fc7f0ca4563f28b30fc5be4b03e794105cd87e6c2fe60a0b05858322c1a561e4b260f9407ce83d4c1fb40f82002e83f702f067b9907e656a7eaf059f5e07e656a7eaeac0fdc0bc197d681f85008340414c230e0a80fc7c241aa616a506d28f174133d6fef86d085be4c7dd77efbf31836842df270f6a3f7c3004111208b10b988d52297df2c9106455cfbecbf253efa837975bac7df32b52671997e2fbdf534728f7577be3f524092b6f7c2fcc3fe60c0b0bf98202c1416178b0bd5859ac3c96346d25bb547be19ee70f6b0f7c590c178541ef96e39d8047d795eef8f7c83264dcb608470623832ec2d761f070fb39736c2eb14aef8f7b9cbbe141a7a773f5758bbe13766aab3ddd5f3be17e623570ff95b3beaece65e2a677dfc4cd55574ef840087ea4ef7a7d4305045e3be18e235bcac77c7ff4f70e65e2a477d15dcad6d70ef8f5d90edaa1df0b9b11ab85e6a81df0bf3048585fcc1a1609db062d9abf2aedf0b5304c38291c3f8e0897066c9addc11a9736f844482d4cd5566ffb0b9683872badf6daf3cb78b14417e617f3064585d6ca99d796f848e9b6bc3d060a11315d87f0c3ea20cbd064582a2c18ba17f3040585b74e3ee0c2b04f587f6c3fd6394d114e82362a4df506f3ca0921ba84df1f150b4a836547a1a2f1d061d858ec14160d0b06058352cd0df2c513329521beaac62c512223541be17361f9b062d85fcc14160d0b06458792c12165daeb3d7c7c542d2a0d951e868bc741876163b05058342c18160d4b2ed7cb14499c5) (ReplayFast.packedGroup 6 0xd67044b8f705adc208af0f5785bcd7ec1d6e1848e8354c2de6f8e15fb085e741c460923065b8343d09c20e250fd4a6c843d9a602b0fc974b86cd9a09db1e449c1db45c3088905a98799417d208d5444085f943fca0ad9052485ce416720cc97c5087ccc170a5cdb32f082d1b09c386a104a77e386123a0d9d059b8303c505a175b056d85fcc1a160bf305258262c656a80e143508593b01c32c51267185efb7ec3088905a9a1e84174a1f950f32825941aca0cd9052487f4c2f920ced0f59a1985fcc208010f84a4d85dac20a81057085b84d1ee508b33b0a5a8326c308010f8487a042da21ed1635083895bac31fa90be6bdc83dac3d56143508363dcd425f0b3f5787e3baac30801048e8354c1c4a1fa940b082b542daa1ed504eab7104e6de0c1d0f66832b58e421ed30b4185a8c2e6646930b4660587e242742aff30c2004123a0d690bb48595c176e2c13051c834ac2e5617f307059760c16760e0d1f3a619861002091d7130835a42ed2165705db82d3c1932097906c18b04c4a261fc2f130e21850d4209b706c78315c3e129461325f8323cdcb66df738a9834442f1232b52e21651863e12479f3ca08323c17366e5b36fb85fcc1a221789195a8322cb88588618fd4820043e120e253e77943bdaf427941347ba5e842da21ed1063b9d81cdcb671530f66915dc1a225d62ebd0d5e7c3f5d97a1bca08b1452442409739b761e86111208d54440823942fca1fe50419829242c921fad6ed082d5c18ee0b4f0fd7af6843f52526f05376f6870d420c8eeed0c2004123ac5a1475082b542daa1ed504ea85b5c16ee5def43508363b8b4308010f848247416d217690b2b82edc1c0217012ec18e54c2fe632b50bc482c2c1916089114e089c8414c20cab07128ecfc1016083b362763a871942daa173509a3dd2d43479f062b79a86be1632b56350c26dd0d43479f325f7ea8614221e83338f76a87b9425f0b2845b4a84136e8e21049691e7ce825d2a18f8485e2411220b5106f082f242e620a110fc77728610021f09057085b84a1160b50c650c20043e121fa95f90a028415c216e1284599d83094353ef76907e28611120b5305f482ce42e720cc90f9982e14168e1747065d85aec1176088732f19ce0301430e2522179d0ab7e4308010f8485b443da20e257b9087b34ee39f721a7039e5047b921ff0cb90fc4851241e7218bad9572cc575c7218f84858ec4c1a0d0b04088eedb36430e0d39b77ac862ed608eb0bf98282c17e6084b6990cb144e9dd9321b46785e53c64316e5057287b4c2f1208113cfe6f48618e20ce510a887fc3da430a0d0fd4921bb9a430a0d2abb634862f4a09cd3b936d4867a620bcd052585fcc13b60a53062982b8c3dc65200ec90ccad4e01d99219e98bc483d24309c321376a486181a6af6e490c389512431fa977107c4862f9a794105cd8316c2fe60d0b0bc58242c58a20a090518965eb3c4343bd062d7b8862de6da20d710c7fb43eaa17ecc710c2384136df62184708263b6c43080105e6949ec84b677bd1628909fb0c43b1c15fa07e8862f165bc10425768862f9a527ecd10ea884e5de16ded510f48843cd208e124779cbbc145dd221b97787e3b24431ecd04969096db842627f06a78295d4841dc218fd48cad45fcefe00d610c7e5c3f6e80c10be692bbc656a444b050687bdb48431ecd0fe6824b484b6e8210fcb989fc1b6de821840087c2527820ae10b7087b843cae0cd70f6b8315c186eb1c1352db4e0413b60bdb04aa8f7042fe60a0b04fd82fec1156168b065d826ec12a21f070f5d8239c1b427fff2e6d9f96c3eae175905ab8386419ca2500c9e0d89fc131e0b8f0447bf8045fce6a5b04ed85fcc3fb6b1c16f00825547b8209fb05fd85fec197609bb05dd87c1c3d7608e73fff9978cb9b6168f0fac92ef4b0360a8ed8e0c2d55bd81d1c184008247415aa1ed51cde92afb03830e0d3b009978cc4eddec1fec082004123a96c10fd4949fc1ad20b690bb48d39b2d831f097e6095add02026a5b17f38276c17b632b50bf98282d3982173b04758ef35b4020ae30621827942f2ac0c106397f3061002091d04b4ab80339830d532b5b824b502026a5b26ee8bf9c13b60bdb0bf98282c3fb608eb0f7c8323cea7e1753446087be497020c8ec460c7c24f0821ef906478279497d617956060c79b4599180c18fdb87ddddc01bf41d68087bc43f52f7410fcb87edc3eee527efba0c2004123ad381066a82b542daa1ed504ea821742dae17cf048087c04113a1e9d046fb5105d48217ef6ea083494fffe09bb044b8d805b8824006eea0c354c3f9a35a30f6f94dfc5fce0925772087b4c3fb6083b061d85fcc10160a0b0bc58276c1796166b06d58314cb30291411e1a8226476ed914186d0831843e3270ef04dd8225c6c02dc410b6c90ffbdc830d530b518294c13b60ddb0bf98202c1ab60d1b2f4085a3470b2323304998bc94181a61eef520e710415be1f09050682a0cc3f26f1310478308c18220cdb0bc48382c15ca2076ee20c2034ae259c4186a987b4c3fb617f30bf582b7c141a45e2ea20fde055f0216e30b728314c13b60bdb0bed96de42fe60a0b06858292c3fb608db0625afe0418c20adf05069e46c618267011e1e6fe063e122b290604825245a91af818bf7b2e041a4a43e2fbc0c7c241aa61fcd0f6f82b8c5fce0c5304ed85fcc3e36094d052685ec410e66d3ee5c0c35546c02089704dd9fffba703a38105eb87f3ca4fda381eec0bf604b8fe56b6fec0da3dd7b030a0d0feb7760610021f0906a987ffc3f9aa701064082b842dc21ee10f2b87b5c14020a890f449a3dc186e527b352d82834181a09db06ed82f6c2fe6080b050587aac14d61f1b04cd87f6c16561fab05758346c3d36168b04a88368418c28081764087acc2ea60ae32020836b416aeaa813a80b0a035503091d05d1838c49c0e0b8d0638820d4b30217dd368070a061bf217574e4087d5d2c026bfece40c31c4d505ec81848e8354c3ffe096d0f69820cc2d46d0813a80837e5610288810fab831c41bc6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0b06058b143f56365e32e6db6ac61c1ad2b0cd58d6a4cf77609bb06938239de5635cdb2f9d6cac61376ed50e958c30041a3a0c8706938239ca3b582b1850687efbf9630c01068e87ffc11d20ce906ab821dc1b9e0b2f0f9785abc175eef3105beb42c4f282082f0fcd8282c3c96c8b10496ac2c391637787719882295616399210447742c61b8a4e5b0712830943f8a1e6904178233c159e092d5c987bcc73662f73106e29de1dc661f7318b79820bdce62ed21051779cc6111e08a5719882034145e8e91195aa6883366393310b79820bc125a1fcd0447824bd6a42da20c998f94049cb5e331ce98823cc2eaa09f30f79820bd59a26ef2ce98c5bcc105e16f9042cbb8c532620b7d789883894184a1fc5272d8233c159eb93184709dbc416b199318517a6944141a421706d09265be2630b7d3ca087e6c14161e4b195a9eeec13760c8705ac82385e242088ef718c79a599a1ae318f9e87d739c6370f7042c8ef3458c232b532fc9e25cb3ce0d950f8a85a547a1a2f1d0fed830ec1476163b0bf98282c1c160d0b069585fac18160e2b06f58352c99c6ec31046c8f173d863080151e8a0f4410ea0a510b8887a0c12ea0d810f6097d8b88637f13044b610c6b3023c62fc18d33bd5061b831861782834495998319ee09fc4c17f5a83190f69978b906308e10527620c611120b53046a825943cca0d650524833643fa61f912da06ff4611f616fb065d82eec1176176705439736cc76db7d1844487c5c152e16bb0fdd8381c3ff67986fde8db7bccc4dbbd18549b9743b7a30a0d402866f46182a61c0f5e8c20043e1216d10f6896a0be7a33f1106046cf464e225a82e9e8eba44dd6d93d18fd499ebd0941a3d18548bea8507a31f150b4a8bc7414220b50cee8c7a0c1422609ed6e8c7d442ea229c10ff0830442e223da0cae8c36549535e5d1fa6883685c5a299d1044f85a7c5c6a4006cce8c5bcd63a20bcf21f187f3b13a31fa9047087c3b63a3e1d1049f90f8c2d7de1d1c0e8828fc87c60cbec0e8fdb4419be0cf705eba3b44167deed18f848354dc6421794c768c5be50da1f6d1a1f1833543dae17770b6fa694411c20b8ec368c28349f2642173ca082e6c3f360c5b0bf98282c1a160c8b0f258242cf9f5e2d184b48795c2f6e09cf0be782abc1b5e16f30417ab34611c2ccd18447a6944145df4d1d228a5344179e8f90ca68f9d4419be16f90b79a3d443f520e25046f832fc17ae0cf70b5f85a7d34a2bf510637936f4b0560b7d38ad826eccbf26ffadfa8d36f5bea3742b284597c2cfb169e213ca063d4611be0cbf0b5f85e3df722b710f3a8e954526a2702f066a87b5c2eee089f051f824fc10de16df067c828342de6d351af859e07b26a308010f8485bcd9aa20a81057085b84166e0cb745287b5461a4e08e72f9d73546e05e0cd50bbb8227c147e093f4d2885b7b4aa3a151046b87c7c113e0a5f06af85bcd92a216f944a87254744a21e8ec4a8c38943f5248ef22439e5045922176ad0a8c20043e1296510f4085b443da2177706078343dc4a216f304db838942df2dd60cb28dc0bc19aa1ed7051f824fc2dbe16f36528a69462df20a0d0fd4949bb94a3825105c7629462df2f251dec0ac946d1ee676125f79e503c4a31ef15128df98c16fac790c128fd144155e0a3f05ffa3144fcc60b7d63c8832fb18a3f991065f7d147c8a20ab70587826bddd21e451e228a9146ef0e4696e228fbe4419aa1ed70bbb82f3c2df216df0506b41451d2232b50b799cbbba0a316f33ca087e6c14161e4b3c0f601479a422d2d05cd87e6def220c5af7c8f6e44fcc6fb9147c8dc0bc3f9df7918bf98282c1a160c8b0f258242c9b6dc791b8ad826ecd65dfb91842c85bcc8f3ddb91d5c885c34a5ee7776d5c8c300411121f892eae9257416fa7cf742c8b6644c5eec69137c19d58d952242b504dd85c241612528304c38291cafa216f50f7a82a84ba4a6952c2c8c7cc57321f99187069738b73234cf70b8476646111209650fb282b242e1208fb067d82bec3df60cbb0b5d826ec3f76171705f38359c162e655d394e7ba463c7e59aed748c5e2ca986fa20c748c352cf4ee0d0b0b1d8f4332d2317c5041287dbb4d2308253db171a462fca0d2d654899d6c3ca62dc705099b50cab05ca91850b832ec11762dc73f4374a47c122e8911d9b85fcc1a560c39051c820442d8632f8ce48c7c25c922308505328ecdc72a617f30bc48322c5381e4918f84b8245d1223b370bf98322c3ea229c11a567a24615e6239d069582cac2fe6080b0fed87dad2641e09185258e54c2fe60d2b11ce7fc461aa6179b0fcd8202c14161f3b061d89ec43da5f7119ca985e236e230cf705eb85e3c157e0af704178337c3d7e1e9f0beb85a7c3cd216f94488bd4443caadd11418882034cbf251ef66909679b0623ad110f66907bc9eeddd11d49083034e9ce7f16d688e1884132a72ef059f7d447f222e51106e2936f59c21e511ef0087b34114a41ef3f317e446101a51ef06d082294fcc6ce110f66b780312230d550baa8d804112e09bb0f5daf845bc021ecd16e397ddb7c231fc506128b71c3fde563f057773846144a1fc5061287fbc15de088905a9bb0442e5a1f2d0b1b82fdc1a5e0ddf0fbf833fc2de61f3f3fff826ec1acefc11062787ea53821c211bca08a545b821fc118f34824b41039dc118712a64833823526f06df7b047c3c216f305ebb60443d521e69067b85afc197e1fcf046f85e3c1c4af1212c1576046197e1fcf067b85afc11bee7e10f66bff858022178f2a319dfbc83ddc0118fd4949bc167dffe1bca082e6c3f360c5b0bf98282c1a160c8b0f258242da7c232b5343779f8727c2794105cd87e6c18b617f305058342c3c96090b195ab4f841c4a2c5138dd74f868f3e178ec9f0efd04ad6e0995071285e3c145a082d395f826ec17f609870fc387f1da3c21f0904448799417d208d50bf287f9415b20c6f052482ce458c22e910b24837842f12089105a874786f17e178ec8f0c3894f055e1e1bfff826ec17f60c0704c38291c3f8e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff0f7f837fc2efebcc9045f7db263ffe0c5f04af87d7de691e6c98506a1b2534a21e4ec364c7bc5b691fac98f7ca0ac41adedb492d457ab2779920a23055b82c3c135e0b5f0f1f82ffc2df216f3042c831fd34a2bf48de64c7ffd2492f4c9055282b5c1aeee8c9042f7d3263ffec4c90b5b85c3c2ebee8c904ff713263ffec8c90f9b8383c3cbe16ff7464d8e4cc5de8b48e464c5bcd1193d549057cb3d2419c2085704ab8275c10b2ef49041bafd26141a8788efa4c2654dbee7eaef7a4c38955e931fa94b9073d263ffe934963a487fdc2e5e17df0fffb4924177dc749cda482b443f6e1f77652476d27b7a28788cda4fcd253fe2502f06aaa6ac316931ebb57247cd2612ee1ecf064fb6e23269308010f8487ffc19020a81057085b843f2e0cd7049ba7fc4c726bbd10452a294418add549847c82d542eaa1e5542a4715265fce32b4c2a4c7ffc3df2894940a482b4410ae09774d5887fdb12930801064082a0416ae1fd7050687a0de21268f6c0a4c7ffd1c9209570fdb87b3d3562172ed724c349c11cec388c724c2004123a1fff552482b542daa1ed504ea8275c3eee0c9f0bef82b7c141a551ed524e29259493d2490f7b62927a49208376dc4987aba4930a0d53c4649263ffe080d412483834101d82498b7c87ffda8920e0d042f6712617f617fb5624c26ec177608e710cb9736c9779d4498fffa91241c1a09fed224c7ffdf0920e0d0b977e12610021f097dc4bfe2415020ae10b7082cdcd1eeb251057e9e504173617f305858322c983dff898fffa7e241c1a17decfc4c7ffd9f120e0d0b7f73e263ffeb789070687fdb6f131fff6dc485bcc177ea789ede8a69450f13d3516f047ee263ffe0e0d069b76e27eb121f3f76c483835b0e21e6706b3832ec137608bb0bb38349d87135cdb695887ed43caa7f7b051a9cc0bdb130dbf6de88238506120c4efac4f1a243d3ee58905068367bcb1308590b79a5a242f5e1ef96b448263dec421e6904528367d63128e913c0f6c6261a3a0b7d07069fcbc8b961709277b87ed483ee08bb0bdd832ec3f761f07067387d64cb9aae30eb44c3895b5119689af85b4024f03e0d9ee344c5bcda612080d0706baa23b5131ef16804a53c3d513b3097784bfc25f1120d5506f98d8042e2e0897054b832ec13761fbb047d87aec3ff684890bc7adc445b8e66930b8482c242efa55b72fbb9d6246c058489cd28997e3f1130a93784485e3d6e2208a55de8980bcdbee32b4f844f82241a4a1fef40389f7bbc113bbd10fd49f7bc885e3bccff84c7aa43cd2178f2937997e3de130dc504caadc243cd20e250bc76dc277612bbd11de6b1c24fbdece30e384dcfbcdbee7eaf32fc6ec262eaa0df31b008225c1c4a09bb0bc787aed7c21b309ede8997e3a613fd09071287ea5e242da20e184c21650613d0096a787f427da1209550f34aafc42f1ded09fc8482cfc18a2b509047087e3b6a131f8f045290e4ca05e1ef90537a2fc48715f9098549b04256e2279410fcd8282c3c960a0d3c0f7c426f28208fd05cd85fcc2eb61e3b3b0f704277c120d553677a38237c139bf14bf8778263d060a114ee89b7dcc55e56aec704c354c1b8a08a534ed85c9491de627705479e50417460b9b0fcd85fcc141609db0f1d830ec3f2649db1d6d7482611121fff054f82f7c3fbe0cdf640482e3c3cd208e1045283834c9760927069382c9c197609bb05dd827ec2e2e0d671f7085bec6c020a1d22e597ff42e11c8098f7882165a9e283f10b6f74027fbe21fa9400487dfd07e20dbec004c5bcd47e2cff16ff8fbfc42f7d9ff184aaaafc3dfe30a0d5f388a0b39fe3df510406aefc412aa0d554bf8deeec13765a9306938239ccbc6f2b0ddf8eafc517e29bf19b00b10c48725abf185aa9ffed90e18bf1bddd826ecb5260d2704739978cfa4da3f18f2f8367d07e30a0d49e87f7c6123a0d5307118248c1646175f067fa27c515e21fa905aa85d5410fe1e830506b9c842de60e0d061182df4b5267bbb32f1acac313e30dc50b92834941bde0b1f043f85bcc19ca1fa90506a5bc458a20bf30ff985fcc101609db0b3587e4c17e20a44cb78fef455ba27abb064582a2c2fe6080b0525829ac3f564b771a36a9a4315e31fa90b79b33c47b82bbd11b00821fc112e0a0d0712b4b8413760b7d0f5d9978db561ccf185fd826ec3d7608e77d58753c61c4a94f1dc78828fc127e16df0b7c87ea520e1b8f1848e8354dd2e20e23049182c8c19a6175f067f85a7416de1ef9407885bcd1ee180f1b2f187aec13760bfb044b8f7055ee3360167b8c3834b5258f71fb38923bc10fe0b7d050685be43f52d971069282c7d1ae293710ba887d443fc20c11070689974c4ee17f338dd64dc658a21fa105d082fcc3fe63d1d0bf98202c13b6166b0fc982fc4cd418d71864582a2c2fe6080b06e5830ac14d60b2b046ca81c41a2a3c5cecb8eef449ec6715af4b8c24741aa688714638a19c414060e030b7c87ea42de617bf050687f0d7ce3175b056d85fcc1a160bf305258262cbb5df67184aa8f70417f609bb7338c7aec11ce5cdb28ad619c7b4e216f34d28836fbb4e30af90b79b09c412aa0b551ee082fec137608e72e6d9c56d34a20a6ee138d23bd34a2807105378207c3df20d2538176b1c6873608311296631c6cbc608bb0f5d832ec13761e67044b8383590e2d8711b009eeebb0e3088905a985cb43e5aae20e438c7d54d55588718f2f85be43f520d9f4838c2834cf5e9a50d038c2914e4860c44c038c5f3410021f093ca082e6c3f36085b062d85fcc14160e0b068585e2c1696176b048d8276c3c960c3b070d8242c7a62f5b10fd8831c417620d81068685e242fa2439b0ba0af6c47a921794ded8c354c1a2a16e50fc29e4043da60a330fc97d6c610021f09060487fc41a820d810490ae6c415ca2990dcd8fa6c448d9d9b1871885e957a41e9b18f848354cf2820b9b0bcd87e6c2fe6080b050585e2c2ed609db0b358792c18761795164087e943da659410bc47dac61bf2b6b186388378c71c196b19e86a57441876) (ReplayFast.packedGroup 6 0x17f304058282c1c160d2b0bb5878ec2cd61e4b0515830ec175632b54e8c8323c11b21ef97338826edd631d19984ca87f15fd321ef97338826ed0931fe998647beea4f2821f9b05058792d9d331f8f474cc2834fd5df69986d0bd884d2d6b129488cb0c65463294a9708cbc4a5b71216d95e5487b34125a1fcd4080a60c42de665e3055d87aec1b7616bb04dd82eec198e089706a38d805f1320dc50fe283094151e849906479074c141ac918c24cc7be5c631f899c9109e5041736179b0fcd8216c18b617f304058282c1c160d0b0bc5834ac2ed609db0f1d859ac3c960a2b061d82eac121632b54e8c8323c11b21ef9758c820141746487d0bfc87e4c1a4a08e327cd7ac663e120df9054785c95c6320de3776883454cffde319abcf85a3b463308e106c770c6611c21e4ec18cc222418920a570496bab233a331f0906a9910bc3d860ac3628c8345413ca1ee50f6989e442f11c5198f848354c2f2a0c65053285e243da61e6d7f8872466d2d6b129488cb6e24125a1f8ec88cc23841a9de11986eb823dc1a7eeea8c08cc2bfd7951fe19ef0c830fde241de198400824743ffe0a930b7982bf42efa08fd78908335415aa16d50f6a8275413ae1f77064f8377c2fbe1e3f048087c042f9a83690f6fa8da41b42f0e9620c7086619ca0c713c7787c6c1136169b0bf98202c1a16178b0bb5826ac12d61ff10bca9790d6d61c4198f84a0fa42f121ee5044885ec527d2efe93c7787c6c1136169b0bf98202c1a1617ab0bb5878ec1356083b04b59c03ded61efe986a9b1fa43da61683053285e543ed6080b049d948ac15bdc7e98fed820ec61f217f304058322c17960cab0f8c85ee414f20bd9056182d4327d30ae33d9382534a3c60acac1f4c7c241aa60b53064485924106208110632af4842fde0d256174a4ba42f2a176b0fb5833ac2fe6080b07058372c11561f1b04cd87f6c2e76174b068d8336c3e3250832e0187b4c11920d8d22c08383413621eb3062182b8c18e60cad065182e8c1a2216510536833bc3f86b529415485c0dc3c20c1d042a8295412ceb7d10b5d89a3325d30d5304f2bf3a43da5c2e9af40b48a48e4dfce98fff87f6c107617f3040587b2c1a56091b05e58286c11360d9b06c687c641746169306f4829351cd2093904b687ae42d721ec3047a7c3a61aa60a4b0b258352c2fe6080b068585dac1236175b05e5832ac11360d9b0f9d858ecf1dee769063297e6c6921e76986a987c65c6d28b690bca829943da60c431c809effc2ca21fc2c5b4c34543dca4be32e01827c4bd01e36986069967b46d30adf050693b8b06d31fcd75649978c3d7609bb0706b21c4ec01cd698400824743ffe096906b482da42ed209570fdb87b3c179e0d2f0b97832bc135e0e0d0b79b45a41c4ae3a90f87745a768d2f4c90f66824b43f9a1f0f071787ea5e0d2b26953348345413ca8e69e9488b04c15861651051c891d410f1a6698f84b69a42fe6176b4fd485e53b4d30a4b04559760c3f720a650561ba243e4d30ba334a16c9a61aa61ee5044885ec44e4208ab065585aac2fe6080b070585dac107616cb0bca90e0c4991b46986d082384cbc689d10f8787aec13760bfb044b8f7046c027bbb0f6687f341c5ef069ce4887b0c1586bfa90f7285ec43f720c0916e4822ab7f531f0957d4a7ea618ca0a657b886bea63e120a39704882cac2f12080b041887e2c1411a7a98f7f87efd0f530a0d77e47eea61a3a0b530fffa3ca587520b5d0bae8374c17a60dff06a787afdc753092d0470bab2387530d1d05a987ffdf352095d06ae85f4c116e090f0657830fc3dfe1e4f055f824b42de608e142d4ffb243f7df9a9d794bc2a52a52a9a90be7bf2c353531fff7f54833543eee0c9f06ef85f7d7e520d8ed0d4c24b5d59281a9dfe490ff3fd531fff6754823dc3fbeeea9e904824b4171dcea98fffbb2a57952bcc90f66b4aa4149e0c2d0b3f85bcd1552aaa8dd54c30951a41daa98fff82efc141a99c8d554c7ffce5de0bbec554c26558a91f2a985aaa7124f41dd2a98496838b42de6922104cab48830553175567148d80379531fff0bfba37242efdeca98fff83685c95217f70bbf8313c125aed88ca54c7ffd9061e4a98fff82a4c2de6c8315894bd624125a922104ca9e09c58c22e913ec57c2a63ffe096904ab87edc3d9e0bcf069785cbc3e1ebf298706824b43cd26c9375646bca63f9e9529469463ca63f52c52906d0a9ca43f9e17d7469469ca61002091d0fffb34a41302096906b487da412ae1fb70f6782f3c1a5e172f0657826bdd5921ecd071685bcc1c4a2717431087d3c12aab528e694fe4a592418d29846fbf2c58251b52985aaa71247b81952984448312413ae9228e294ee0c57252f9298b79b470372530e257710764a62fca0c99733893f041376576ec494c5f951061f129f094a4f23625308e106db744a62dee080d7014784a61c5ad208d094f4825b711c1298fff822fc19be0abf0f9f82bdc3d7ec628d714c22dd2451ce29844bab124192df629866f82afc3e7e082f05eb85be58c53f5890f6685a7c15f20cf7065f82f5de45296b1769082cfbe453248d0b79adc43a45371e30fa5648a618021fff04208310419c20857056b834dc3e6e16b70f5bba0a43d9a17d70fe6824b4146e0a570b7983894d4b640ef0bed8342d30530c4b69907a0a62df29029040685f5d899208e164908295b2053efc9041b780a7d59281c904db879a4de4ebfc98f5d826ec112eaf70f7e4c22242de6632b63e482124121e0af77690836dc125ad9c8e3e4c2d4d0792abc90be9822dc157e0e2d6ae46af27e79217d77690a5723e793e3c9057f87cfd27930e2d6dc478f278792e1c95f6470f27da42248cc1e4f77243e7e81c95b8877727039295c95ae4823fc15fe8dc98627824b5b711b5c9d0e4b5727c392fec8cae4c2224189208b70f5b8295c125ae1c95e6476727c392eac8cce4c7ffc3fee1f2f0fef85bccc65691e150e4a7b25c3930da1210b687263d9adf492415607261c4a50f6ff64f9b257d93db89756487afb3d93))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fa9759085e53640b79410b799b67b240bfc0549e4b15e43f52e921473c7f0161002091d056a827543e021e9d7402835542eaa3601044b82bf41376c5790f5d87bc41c4a65e35e6487b35d171e805f1fc87b343f9a092d29c987b7c1c4a16f3057e87ea5f2720cb90f7caafe5d1720da132f1822ec15761ebb065d85aec13760bc7062382fec130e08971ee0a0ce419de0e3105d19450b57f30d250b9285fbca9fa0cef06f199c04bc81e3f9f5649978c3d7609bb05fd8f7059ee1ddf9e6fc8237c2de6d77962bc737e618021fff47bcbe7e414820ad10fcb87edc101e87a90f7b7e7e63ffeeef905db87b3c179e0d2f0b97832bc135eb1f98fe7b07e41c5a092d6fbc87c3b83f3eac9054985bcd1cf21f0f0f34a06a3ddf30d1d0fffb5be412ba17370507a9ea3adf31fff537c824ddb551a6f9cd7c858dc17ee0bdf057fb6be62de69778cd7cc20043e12c8f90b6887b44131209770bbb82c3c160216890b79833ddd1f2d12975648368531f209b7071287ea5d7a2178b042585fcc14161f0b05cd87f6c11b65e0369e8acf4331f31e6936497a3e63d9a092d271b723e7c1f2fd81068ea84a416ba87a9063f783e73ef20ab77b14838b4125a0c576fbcc5bcd1cf19f79e094b3de41b2ac778e7bcc5bcdf6f18f7984448312412aeae28ebbcc3895f6f197798f9fab9e527928e78e3bcc2a4d1cf2c578fdbcc2a4da3820b530fffa35e586f217d3048787bfc157e89217b4c8793c125a85a8e1bcc7ffddaf20af7045f87cfd4af19d79c73ca15e3daf3ac21473cab9e50af18d798fff823dc3fbe163f066fa39e510b1a579c73cadc438af3f6995c2c615e63ffe08597b4cbab2570b20a4f0452830b587b2167f0f7c879bdf752794105cd87e6c2fe60a0b0bb5878ec3c960c3b746c6b9e615fe8ed90f9f639e63ffe1ef10712b09e42c6e0d2f05ef85dfc3efe0aff0f9fb6e243d9a1fcd053fa2484f2820b9b062d85fcc1a16178b0485b4c8384f3091d6e3c82e74166ea3d8ee3cc2004123a1fff545c835a416d21f690b2b87b3c179e172f04d787f3d3f721fa963dc87b343f9a0e2f138b87d3c2e4a907906d0ad4a50c41907992ebb66e43df20ccf3fff826ec17f63dc151c067ee7d37287b96bdc8f4c4149617f30bd5bc9a3af73c7b90f6687f35c5720e2ee3dce03c5d59187b98fa785c943f5292b90f7ca0ee41c5e1fcd75649978c3d7609bb05fd8225c7b8236014ce860ee6179ad1b932f1822ec3d760cbb04dd82e1c178e0bfb04c38225c7b8236016cdc8333c2fca0c99517095dbbb3730c7106f19438bd3730da1756487b343f9a0e2f0fd4b46e63e120d53715c87d3c2e4ab5294154bcae418e20de33350829ac2cd6096b0bf98202c1a16178b04ed8592c1076169b0ff887e4c1062088d0b5185e243c9a1e6d0f697cae6199e92b90f7cb64a32573cd6905a778ae63e120d537934838c4174617ab0fd5831ac2fe6080b06858292c3fb61f8b06ed85c6c3fe21f930bd882b8c189a17890f6987ab41319e8b9c49cb42e3517308010f84abd2415c216e17928742e61002091d0fffabd2415aa16d504ea85f7c3e021e9d7c9487f343f521edf7c9c832e5cce209bb05fd8261c148e1fc7044b8d80506720cef071882e8c1b1a091b0b8d85fcc1a161eab0f8d831acf1de8430c19cc20151252b9390bf78226c1536169b06388378c10160e0b0685826ac3f96096b06fc85c64cd41f939ff0c87ebb72730801048e85b5413aa1edf3c7785fbb12731ea9609c82adc161e0b5f0f1fa20e41a9dc1398fffb98e42c6e0bf70fcf8377c2efe0c4f6dc487f342de60e25053fbc4856c41e639f56487b35d4720aa5066b825dc193e883904c77a8e610021f090fffb70e43d0216d10f68836243fee7e0304dbad4a414ee08257b90770e63e120d530fffb60e42d4a1ea5046b87c7c10be1e8f5a9487f3411de0b9f0412bac8459b9d8398fffbc0e4126e17df0527a20e61c4a9720f81cc20056a523dc17b3887f3413f60bfb065d826ec3e0e08e73fff9736c2eb20e1955eca5a45cfb20a810b79b2f63cfb316f3040082475c7b216d504ea87ebc3dbec2190bf76af6618aeb858e5ece5a45c7b20c3705ab85d5db3621f56f1ecd53f59241a3d98fd4b7fc387b30b530fffa27651bb217d30b9b8283c2cbec1d90f7f637663ffe8ed9756487b34125a0c2d049b87fdc10be0c5f0b3f85bcc2db2f5590402bcaa57db189d985a987ffc1ba60ab7058782d7d70b20dfee0ecc24b43f7e16f37f646fb663ffe9c49476cbab24125a0c5f6b6c63b662c6e0bf70fcfaf2a3adb31fff756487b34125a0c2d049b87fdc10be167f0b7985b6545b209956d549e50565b31f9b05058792d1d320bbed16cea36416fa7941047e82e6c3f3617f3050587b2c1a56176b0f1d8792c14560c3b746c82364656a404f0f6182b0cdab60d15628c7a366656a9d18d46cda96c5fce09db06ed82f6c2fe6080b05058232c18561eab053587f6c165608eb06a987ffc656a8459065cb99c411b209bb04c38291c19b2eb59070f8378ddda25fff12647ad663e12088906a9aff44193217e5372d825e537a20d110bc88360c149247ef27fe8592412121ed30bc4826c4f64df5598f848354c3ffe1eef061282e8c2f4abc590f37b99c41376098705238225c19b2c659352d8bf9c13b60ddb0bf98202cb6f21eab0fed87eac11ca581b070f9660419320b0504bc834c41b06178927fe837943da5c65986a982d4c3ffe794105cd87e6c2fe60a0b04ed830ec3f260de305718387c3da60c990bf2820ccec761fd2de2ceeaa4f2820b9b0fcd8216c2fe60a0b070585eac2ed61e3b0f25830ec1756d920c22cc7ffdf7521e6edc2cfc164125a8859418cbab241bbe8118c42cc3355c231f05986a78313c131e0b8f06c78295c1b6ef129756485bcc3d9a1fcd408085b65c73208050612b2e643d52095505aa8f70548420bfb3ca0826ec17367fff0bf98276cdf79cb99c3109e5043f360a0b0f258cad59d31e399854785c956a5282a968cca1884f2820b9b0bcd87e6c10b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xaa50b5287a9411ae0ad706bb8273c3e3e089f0fcf8217c14be165f06af82d7c2d3ee3a90f47b0b142de6ccc53ca0b9313858b1ea904aa82d547b820bfb0b7c826ecbe26e638e662c2e6c2fe6176b071285be43f5232dcf262e63143d9aeac9047087a3c179a81c105cf66316ad6e092d0fe687a3c173e0e250b7ca2813a18bf4450f66b03143caedf84e062c22243ffe874506708312413ae0d370f9b822dc2d6e92290beb824b43f9a0a57051b83895868987458fffaf5143f2e1f7704078383c2e1e0af7049687f341b6e0df7071282be59bf2c345bca08316c877aac70dea2e751411feb184cea2c7ffdea8a1fdf0b1f834fd0b09f5458fffb09154a8a0a2342c2827fb4a8b1fff7d2285bfc1bfe09370bef87ffc10b208bf6f22ad91411f2cdf97f22826541b2a0a933ca0a39e565b1fe45854985bcd3af1de458fff83714114a0ca5052785bcc15f2c278db22c2a4c2de60af90fffa39e4149e94a946ec7e9171b0ac585752287d7d0b09ea45e92282be54d0a1ebf06a7838b5bef1d2458496832fc3d7e0af96302709163ffe0c030b9b830fc2ffe1eff0b7cb37e4a292c2110f277d1161a3a1fff7ac2a011412ba0d5d0601822dc121e0c3f0bff87bfdc30a1e4f062885be42de6c045045282afd8632fac961ec70117b7a21fbec022efe14165eb184dfc2fbe15bf0b17cf06d7a4613df0b0c0173c2829043eee170f70c282bdd6252eac8f3c2c7ffd570a09ff0bef87f7c3ffe9ec9045fb86152951ab85fec2a36141a3a858505ae8288c17fe16f90f5fafb25c30a9118fec2c7cdc2d6ecd850b7c87bc58af217d6e6c2fe61414ad8d858f1fa1613eb0b1fff067087e5c3cae09370b9bb1616156e85858b7ca9a13f30b1fff70c28275c3eee17cf06ef85f7c187e1e3f68c26c6162df2f684e8c2c5be53a0991858b7cbba13c30b0af90fffbba153d0a0c030f9b8383d5d099e85e108b37e3dd0b0aaf7e586ba16147e0bff528285bfbed0b1fff0f1b85fdc2efe0aff5342eaa142c6e0bf706978377c17be1f7f067fb6be3550b0801714282604176e1ecf05e787abd63f1e285848e8354de10a179d07118248c196e0d0f049f85afc2de6e8850f66824b43f9a094f06bf838943f2609db0bed85fcc1a160bf34c147a217d59208590470a0c24129df0858400a741411020a81066b87b5c166ecdf905ebbcc15560a0df30716bab241b420ca504709978cb1de0c5733ad830dc61c21fa90fab837342d1617c50638bcf43560b16f3473cb8ea418adf30584068270d060a8e79062b824b411c288c8c182c37cc1c5a88c90652be0c33a0b091d5c8283674181e1e5f051fa94142c9e1e6950d4832fb4a0b1ef1065fb7de41c5ac308dc82ec41412ee0c9f054fbbd24131e1e9f0496bdb23620b08010f84b18143d0216d10f6885ddc19eecdf96702826dc125a8e217564738161c4a408b0bc5a98143d9aeac906d0baf434c0b1fa90ff871817340a0cd5066fbc4a42de68d78cd02f77e5240a08df77a4ac813140b) (ReplayFast.packedGroup 1 0xfffb471412d209570fdb85b3c2e5e0caf04d7a1613a38b1f090fffbbb1415a20d89042b85edc3fee0a0f0587a1613dd8b1f0906a987ffda18a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b102 : f 102 = false) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 72, 85, 90, 113, 121, 169, 193, 204, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 204 ||| 2 ^ 207).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h65, h72, h85, h90, h113, h121, h169, h193, h204, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b36 b42 b45 b56 b60 b84 b96 b102 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3b60ffe83ff40ff837fb0db605b682ff406d83adb835b015b407fa196c096d805b079b41cd83bfbc14d838da0dfd02360036c3f581f5a07ac05fdc1758075a1dad06d602d6c3358135a01ac19fdf04fe0f5683ab40d58355b05560156872b032b702560456802b41e580e5b0d96059680cb007f787bf074b41a5a052c092d804b078b40c58345b828b008b4385a0c2c082d800b07f341f980f9bf0de6077e877340b98339b00e60f6681bf435f80d9b82bf00b34399a0ccc02fd8133073f4019819fbc3e981e9a074d0da605a6c09f83a9a0d4c054dc3298129a08fd007e00a6c3c981c9a064c1a4df05260126871341898089b0426002683e301e3705c601c6876341b180b1b0cc604c6806307a3783a301a34151a1f7c1c8d8323012341118011b87c301c34361a0b0c030d87430343402183c1bf838303df40efa1b7c060d868302834041a1c0c0c0dc0818101a000d0ffa07fac0fe817ea03f41df5e0df405f50cfa827d007d60b7c1ef5077a01bee1af41d7d057a835f00bd61cf40cf5027a047af803d07dd40afa197c0f7581dd06dd416e806eb875d035d40aea19740975805d079d40ce834ebc14e804ea1c75063a023ac10e800ea097c1fb5c1f6802fa1bb50f3e05dac1cf8076a1db40db5f816d066d4136a01b41eb583ad01ad4056a1cb40cb5c0968116a00b50f9a079ac0e68366a0b340335e1d3405350c9a824d004d61e34067d0d3e051ae0a7c02350e1a830d010d6083400350fea07eaf81f5009f437aa03d40dd581750675413a803ab87b503b5438fa1ad40c7d82b500b5439a819abc09a811aa00d5023e0faac0ea836aa0b541d55c1aa80aaa087d0caa04aac02a83caa0e540655fe1a540a55012a831501156085400550fca83e506e5705ca01ca876541b280b2b0cca04ca8065001f787ef03ef40f7a0e941a9580a5072541928092b8225002543e2a0f14071586c502c5406283a2be0d141bbd05de82450045603bc06150d0a050ae02141c15060a81050205600141fe507f203f2f0ede06de86f9417c81bcb0cf204f2807907b9707720e728139411c801cb0fb207b2816f066f7e0564096500b287990199604641fa504de806f02e970ed206d28169433483d7b04d2075281a906a9782a900a94114a00a41f2586c902c9406483a4b8349014941d7a1e240e258189028940448384be0c2404250412800901af60fc407c50de205e2e1abc05c50ce2807107b160ec406c50d620562f016206628131411881e8b03a20da282d100d170ea206a2865141578057b0e5e065e825100517f0f22025e839140c88348b05220122871141888088b822f02114017a1f840f8581e106e141708070bc1b080b0a198500c20f42c0d08150a1c840c85c0908110a1f3d00420f82c1e080e0a05040905f079e039e8041436783c0b0702059e80cf018170d02000287fe41ff00ff30dfc0e9e834f014f786be02be439f2193c08f9803e07de41ef00ef3824f02de406f21e780e79871e031e4027808f3f043c003c87ee43c781f7302dc00dc838f02ae7015c0e5c832e4097011730f9c079c86ce018f782ce074e41a7205381939824e004e41c700c73868e028e404721c380c39868f010e410700073e1fd80fd903ec86f602f660a3c03d9011e0e1ee05d819d904ec87b603b6606d81ad9056c016cf0e6c061e8136401b01eb303ac0dac82d600d670eac06ac8156432b00cb3021e041e800f00967fc38b03fba0c59022c042cc00b03f320f9903cc0dcce0b98039907ee866607a660e9807dd034c0d4cf054c014c87264193009330dee0f8c83c602c670e8c008c8086438301833020c040c800607fa7c1fd017ba03dd0eee0ef4c1bb80bd219e809e9c03d03dd20ee903740d74c05d039d20ce804e9e08e800e903b486da02da603680d6902b402eee096801690f348677027761a6801dd05340634fc10d000d21fa907d403d4c3750175203a90f6e0ed4e09a80edd0f5481b703aa61adc0add016e0d54f05540e6e87ca41e500e530594066e80ca074a706940294824a402503c530714026e8237068a7c145038520c2902140414c00503f920fc807c9c07903b9200dd06e402e4c33903eba09c80f5de075c1b5d0f6483b201b261ac80ac901640e64e0cc808c9006487d203d2607480b5d0da405a4fe035c03490ea4835201526094801490f248392019270d2405248092438903abb022406ae801207e2783e201e240aba1b880b8980e2076241b1033138262006243d120e88068986a202a2405103913e0c880489004487c203c2607081b0905840184e195c1d09068481420242601081e0907040304f0d040504808243810181304ae00ae8797039770404000487fc41fe00cbb03f80df8869702fc7e0a5c1df106f8809707bc606f01af105780178e1cf00cf10278823c003c61f700f7103b80e2ef05b801b8875c41ae00ae30cb8062e805c079c707380338869c414e008bb042e002e87e7011c7c00e01f620bb101d80ed8c1b600b6219b009b1c1f3803621eb107580358c3560156202b01cb1e0cb004b1045887cc03cc61b3003310e980698e0530193103ce824c06e7601301e31071805ceff01180e18830c408601063001801ce87f441fa00fa386f4077441ba205d019d18274007443da01da3c0da035a20ad101680ecec1b3819a204d008d1c01a00b3a1f5107a803a8c36a016a203500d51f02a80cce8267403383d3b00a8074e8194069470528012881a7438a018a30d4e054e80a70727783270127410a200500f9181e406e4407203b238364022740b2219900991806407a441d200d23f0d48054880a443920192302480448802443e201e23802701c441a2201101e1183840184434201423c042038220c1104080008c0fc037c20be01f1dc07c01e3a1de1038e0d8ec1638063a1d1c0d1df06f002f08678413c003c30770057080b8073870670028e813843ec01ec30db0048e82d80047787870158432c20e1c01618187079841cc00cc386980298404c21a1c04618218001843f401f43f81e806e84174203a00a1d836801684334209a001a1c3d40043a0ea103500d50c154005421ca00ca1e04a008a10e0e830701076081c1f2107900390e1b200b2101908748034860520092100900f10f8007038843fda06201a218288008843840084383fb000841f8207c01bc182f000f043b801b83c0fd8138201c10f600760c0d8035821bec0bedc058039820cc102600460c07d801820f400741f86d0077b4168203401d41837b035040a800bdb86500250433da01401e4183900190434801483c0480188209ed00f60f76c1dd8088208400041c3f000dda0f8103c00dc0c170007021d800d81f02c00cc08260435d815db017600c083a001a070d40014087204190009030440004087c0073b783c001c0419da04ec08ed803b02c043ed81edb80c0074040a020900010187800280410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95b19288316c1ab61fa705b38c0c465c132498b9d8316c3f0d3c4984258312c13e60bf306d5822ac7f1130498b95826ac7f130cc507524be262fb217009bc4c7fc46d412789840585c0277130deb1a8485bcc4ca1238986288f6261b2217c896c4c264c72213589859e82c74127a0e3d1818886263f060a430fde4ba2618261fbc9b44c7f8c516126899144836e27513170105ec87e64197922898400834f413b22aa1065e8e3442e012889851e8209c18b609db06a38259c1da224609d84c25241a920809189848c262f860cbc9e84c34f41b0621b09a84c33241bd617eb0b7982fcc1b160c4b1ff84b8263fd60cbc9b04c2d4c1bd617eb0b7982fcc14360c9b11a08e64462c124098bcc85c0270130d3d05a985d0c3e860b629ff8c5f245922080904a449fc62e8a0cae9df8c24c41a6226c1052883a446d412df1866482d4c474217c913608222c131633710b798302c10461f1b058d8b98265e3080106f587fac2de60c0b04458202c51e3093106988294446213f71861185e441a620bf91db8c99c419152b71862885f2266e3088b04c585bcc18161f1b058d8eac272e31fe304594a5c618020b3d074c826642f712e718b7987e2a6ce30cad052f499c613e60a2a9d38c38c42de6088a9938c2cf42ea60a9304c9820cc3f7a0b671438c356c164d30718ba98216c12b60c5b06ad8239c16ce3e5095d8c381c41620d9305b24f6c6135a1eec96d8c2d74187935b1861d8341c1aca0b6506c98362243630b83065e4fac61ab638b09758c308c2f22385107664eac666621f629558c356c16cd32b184b3820ca456332a1071d4f2c63e3a0b1d05874d2c616ce08331c58c289c6ea128b18549820ca61630b670419482c63fb60e0706c4835926e630c01059e83a641b320d249998c2d4c12e627209e98c5bcc1b352d31853c8d4c618b60e7a9298c30e4170939318729821942e4931318504839c46d413e31866487c6c1d3616f306058252c1c9617c91648831c4175134318bae820ca486308c90fa4823c45da130318ba98354c12a60d331be8c5ecc106527d1846c87ef277a308db0b934af463e361ff90b79830aa7ba308b905c6829826ba30ac9045d836ec50220ca898e8c2bd4106a08329f68c217410652ed18b84832a26da30ac90fa885f5419520e55057a48b4618b60d469e68c3324103217e90be44934618b60e069c68c2964177128d18fce832a261a30e791e888250c3f792f51862187ef26ea308dd071e49d4613e60d2a9da8c7c6c73212b518ffc8258c46a33f8105154f546100e0c07062d8396c2e76096705438f7044b213e518459820ca5ca309d50be44d9463f2a1fb49328c362c71213a51840089e842e013251842d8256c18b60d5b041382d9c5181385186988a1463ed609f306454814613e61f6a9fc8c36342fd92f9185a98228c764236610fa94ae462de60a1a99c8c7c841b092391852d8396c10752d918b798362a6b2308550fa94964658020af49cc8c208c3ea529918b7982bca632317010bf885f227d2316f30f8d4ba463ea60c0b074d49a4612920d49063885f242fe23c91873885c0259230cc90ff482fa42f913891863883522512308a30fa94c2463f6a178b05f9821aa5e230b3d0b7e8cc424e23080104b085d842e01331184fe822ca46230e910b804f446167a0e790b8185ee24a230b9d05d44e4462e7208e49488c37ac1979311184458262c2de60c0b06f587c6c16362ea09508c37543ea532118ba2821ba44230bf30bc54f04615460a729608c5bcc1355341186ad822ec1951381186ad824ea50230cdd04f44c046197a0bc30fb14ff8617721f6306e582fcc12353be197c0832a257c30ac90ba9822ec1d0e0a2705b38cb8419520e3d0f7482b7415ea1f3304194db861d0e0af49370c31cc10653ae186ad8289a55c30add04194cb86144e0b671600824f259c30b3d05938319c3f7a28e187298340c1aa520e186ad835ea7ec30cc904d4836a41c652761840083a8415420ea499b0c33541dca0da49eb0c3b842fc20a409ab0c200419920d110588828c262c30b5311a089c843ec52e6191a087d4a6cc317eb05f98326a74c30c5b04134a9861802082713208316c13c21fe111504918616a6175304918228c1a5a1f53046e830cc106527a1869e82d4c15e625a1119048e861a7a0b530fc58d8844b4316f30ba187d0c760131a1859e85df415fa0d529750c8d04794136a184008d00419913aa190608254a55430ed906dc4ca861cb60c069150c216c14813ca1869e82d4c61421f431d908ad043ea530a1869e82d4c1ac617630ba189c861ae61f529d90c34f416a61f431be048c861a7a0b530579837cc101616f305f98302c14360c9b0ff58a0826c430d3d05a987e2c18960e4b0b7982fcc18160a1b0bf583a6c504323410fa9835cc568217631be0c5c8c197927c1866487ffc113e17c899e0c83043f7123c185ae838f27b830ac9070c83464195125c18b9d822ec18b60d5b0fd382c9c41820d529b60c3a441a6126c18bf48254412612ac1840c82a441a6122c1851d824ec18b60d5b04b38289c51832c01071e4c30610261fbc9060c2cf41c8608430fde4dd0619920b5306e487d4a56830d7306e187d8a46830973045185d8a5a830b3d04138289c18b60d5b04938319c3f7a084306a94d9062de20a409320c2cf4104e0a27062d8356c10b60927049d835ec3f7a08c904218de0414f13f8184f98386a5f030c5b0b9d4de0618020b3d059c85c0c148223818fe0839e27b030bc304664b60610d2093c9ac0c310c14f12581862d8356c10b6093b10c0c290419121f489740c356c6d030b6716008b20275030c0104ad824ec148208890fa44b2061bb608bb051385cc416620ac9071e824f42dd20a69065449c062de6176a9d80c286c1ac52b018bca82b943f69230186008256c12761f4904648222452030af105204c40615920e7b05bd8316c2eb6173b069d832a42e121f489100c375411460d849600c90042ea53401940085c02480317730479820ca50030df305f98312c2f91) (ReplayFast.packedGroup 6 0xac90fd082c24195208690fd48bb941ab60d7b05938fb9641820a789772c5d4c1d0e0a2705b382bd44dc20c3c9172c23244cca1f489672c210c12a534e58b7882bc4122538e5860082b2419520b890fb8820ec49f20a4093b2c7ffc127d3b65859e828ec16760c5b046d8249c1cce3cc492b2c2cf410b61f5b062d8236c3f4e17271e624d9962e1239249332c300415920c891a924c996724a0a409132c2cec7b4a08db0fc18399c12a53865856485d4c11921f490b7887dc419520ce9057482bd4187a23a58f99829727b4b0b3d051d82cec18b608db04938399c3f7a0a4304a94ba96167a085b0fad8316c11b61fa70b938862412a52ca586338ab143f0609529c52c33541b0928a5860082b2412ce0b670fb38316c1ab608db051d8256c157608c90fa48d49614821f091c92c7dc419512925860087e9c14ce0e67062d85d6c11b6085b049382dec16760a4116fc87f04119124259f2c836e2704b0801066a8ce441d492025866485e54560209e3055282b543f8a0b710be448f161ca20bcc9ee2c2b2410b6095b062d8356c147608bb046487d2419e21f09065449b16163a0bf69d62c322414812ac5859e82c9c18ce3cc58fde8254c3efa0e529262c7ef418b609269462c3234148130c5860c838c2418b086105204fd16167a0d7b05938319c628a2b45906087ef4132609529ea2c7e94166a0ba49aa2c5fb43e920ac714a2c316c14753145859e8b7e441820dfd06a94d9161dca0ea49322c326c3ea53a458ba085c02548b0af306f985bcc17e60a1b1cf487d8a488b0af306f985bcc17e60a1b064d8ccc42ec53785849085c024f0b17690be44ee162de60bf306f587c6c12362d859f8285d8a6b0b333114dc82092730b0cbd05f5827cc15960dab1742c7f642f493685869e87c6c193616f305f98286c2fd630109642c2b4417093485865e8348c2ec53885860082f6c1cf6238106f84fc161a7a0b530f9182c8c3ea62b41065e4cc161ab60d7b14b84f416167a34050ba94d41615921fa71c028ef82520b0b3d0ba98354c1ca60d03057185ecc3f253a0586008256c12761f49046482c246c813405867182b8c1ca5380585648319c1cce0d5b046d8289c16760e3d057487d2257f30e5304a987df412253df9967c87d4a5bf320c1073c4d7e615920d55137c8301415f60e5b071d8309c6df32d81046449be6159217a9053482324127a3ae1049d4b3e63f861f629a7cc368c108924f9872d8296a71f3091307294a3e61c1217a4987cc20245b7120f98704839227ef309790bfc4bde6104e093c9bbcc5d544f7127798baa832a276f3099d07194ade616a6092b0f8d87d4c11460dd504c2495e619922c910fda8335413aa0ac50be4821c43f8926798bac87ef274f308010664822c415621fc49e3cc332416a61f150562491e61b2a1fb49c3cc5f0c17f1287984008332411620ab10be24bee676b21f5d192849ee610ba08b29ddccf58418012bb98ba983a1c16ce36b9057a4b6e6172a17c89adcc392c2f9125b98f8d8ae442ec529b9951c87c6a63730b3d06bd82c9c61a12eb984f982e2a6d730b55041949ae618021fe104f08290265730a1b0fb148ae616ce3cb99f688cb8259730e69057a4d2e614563f810fb14e2e615921753073485d5468620c3c979cc7dc414813739860085d4c1c3a3b59052087dc411922f59051d88b0410ba0c5b0bae8cac242730cd105304f8e612aa0832971cc27cc1d553639860087e842f420c44951cc5bcc1555323985a987ed462b20e84961cc5c74117d3439860087d2411920b0914804c0e61066179d061e4ff6619920b53041187d4c3e360e9b0b798302c18560e4b0be4836443f2a09f894ecc3884148131d9876a8e64243b3091316704fb662fb20d090bd24db66115a0e5e936cc2cf4189a0b0306a64cb6612a217c8916cc2b2410b6095b062d8356c14760827045d823247292093c97acc2324702232e093acc396c12f53b59856485d4c12b6325106ad85d7411760b6719708fb44195131598451831543ea53e598400835843ec21700932cc83241d9a3cd1192ccb9c42ed52259851d824ec16760c5b06ad8236c124e096705138399c6b112f9984008332415e61f8b15cccadc42e01339994788200247331791061185fe25b330d3d1e8482ee466e2176306dc835f412060cbc974cc7e1c108e0c47062d8356c2eb6092704b38289c14ce3588924cc7fc415aa0ea4944cc300415920b3d065485cec11760c5b06ad82f6c100e095b052083a641b32373105928284c13e131198411837e242330d3d1b548380c68513619840082bcc2e0217d906048c12244330d3106c88efc258332de911f483a441a62088b074585bcc3fe61f8b05a585cac13561f1b06358d9a247d3080117c488aa25bd30df31bb482fcc73d30c9b19984a7a63e9e0d431774487a611b6172710604bba618020b3d074c826643e9e0c79058e8f3a61cf60d7b05bd8316c1ab6175b04b38289c65c20a6714a44dda615e61ef306f985fcc2de609f305f987fcc2f56174b06d58312c19360cab0fda8331440d1366986628ccc474d320690fda4a9a61a7a0b53063e839f416c608a3065187d4c2e9a0a331ec0481a619920b530fca821542f921f530ff8825441b4a0ab30bb44b6a61a7a0e030fec496a611160e8b0b7987fcc3e360c6b1754cccc43f6936a9840085c043fb22aa98f79827cc159522a986648eca4181230490b798222c1b160d3104988312418a20ea91e2485f2276530801066485c0415e61ef306f985fcc2de609f305f987fcc111617ab06d58326c19560d311998833143f6a0ea504d48de2268530801069e85c0415e61ef306f985bcc13e60bf3050d82b2c19361fd919988240c2ec52dc98579837cc101616f305f98302c14360c9b0ff58ccc4602126c9869e8222c66e216f305e18a44279930b3d0fad8c52411b60a430fc185c9c3f7920c984568bac27e9309f306d54bd2615e616f3058549d261592085b04ad8316c1ab60a3b045d8cb84119239498434832a252933031071e4c52610b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2afd04a98394c3efa2ce50fde48ff618021fa707338316c11b6085b059d8860263fb0c01042d85d1c158e0a4104d68322417d92afd859e83a4c5eea363d0fde4b3f6124e0b270b938316c1ab608db051d822ec3eb622e49bbec3004167a1fff1aee889b4417a0abd143e87e9c10ce0a6707338316c1cb6175b046d8216c170e0c47059d8290411921f490430833c4127e1f831a7a4a1f6167a1fff1c568d2b4127e1f8304a98264c3e0608830641886f41c760d3b072d85d6c170e0c471a7a486f618021f491ce685e84617a3cb51ea6839ec2eb60c5b0fe38391c1a8e09dd0fa682cb2617b2d310493482f618020b3d0fff8e8f46c7a1fbd04938349c2e4e0c5b072d8236c147617a70fad87d24148208890fc98a7d26c7b0be31b468394a747b0c01059e87ffc3f4e086705338bdd418b60e5b0bad8ed944aca092706738311c3e920a410fde8bc4410c20be314ba822ca6bbb0c01059e85d4c3ffe08d31eae87e9c18ce0a6707338316c1ab6175b046d8216c124e0e8705bd82cec14820af50fa487e8410c21fb30439824fc42ea1fbd0521829e27abb219d060082cf42ea61fff1ace823243e9208f10678824fc7f3a0a4304a98354c3f660a9304fe82bd4739a0e8704308356c108e0e4c9fcec2cf42ea61fbd04938316c190e0ea7057a8244c3f660e529acec5d4c12763b6506ad87ecc6dc1219d8fff8224c12a61f83049f49a761592086918da4aa76167a17530fd9831cc76ca0953058185fb2713b220d0b9689eb42ea6224d15568300444da0c33042e8ddb417e228ad05a282ae4195a0c5f0ba785cfc1c3e336d069e82cf416a6173d0ffe87ef4124e0cad062d828fc14760c8704138f9b411920af5061e8222411e208d5072e85bbc1ade0ae50b8989bb42de60a1b0bb18348c12061f530bd28fd24113526ed869e82d4c13561f1b06cd85e943ea6090306d9493b61d820a0b070585bcc13e61f8b0645887326edb0b3d0fa48fb34498a0a3a99b6c2fc4195a173f070f895b26adb2dc9069e495b61a7e3e6d0444899b4405a0d6e9f36c30041482292511fa499b61c4208890b7782b947659226d8ba9820cc785a0b6710168356c7501286d84008f9642e02085905dc4beb67a1a0893167249eb63ee231b49dd6c2cf42ea63d0d0449831cc10e60a3504a982c0c3e9a0ead076882cb27d5b08010664834443e2225350fcb4aab611a63d0d04498fd5411e231b49a56c5f8c14263c2c9c56ca384167928ad864482d74415b0a41061e8e98410b5372d8b7782b941add3b2d85a9832b4187e0a3f0b778da1454c21f53061e83b5416260e5d14a68228c6529362d842d87d6c18b608db073d87e9c73e93c2d8ba98e9d410660cf104b38a5141191302d842e8b6c2405b175304788232414760e3b062d8396c17f609670603827146b9b08330ff185c92739b0c01052088e44171121cd9e68834c27d9b0c010ba987d241476093b062d8356c10b60adb0b838259c1d0e0a270520820cc15ea085d061e82e34105a0a611ee887ce41269234d85c6884e27a9b0c0105ad82dec14820b39053c4a5361a7a0b531b4287d4c16262af505f98246c3ec60bc31cc248936167a0abd1e868c1d417c6085d178682bd46d1a0e531db28ab143f4e1f4906ad8316c117608fb06fd8221c144e0ae7061e8dde43f9a0a2306bc8cf526d1b2f7518d0822cc60e208e7067382b9c18b60e5b06ad85cec174e0e3b170a883d411912f0d854383a1c1cb60d5b06738319c634237789e86c2b242ea608d31a2a87ecc2f660af507438261c1ab608db049d8389c11920869061e48836159232d5057a8e7541192086919708356c401b0d7b05938b3d25feb0af51bfac321c1d0e0c5b06ad8249c79e923f5842d87d6c18b608db073d8e7d62e4e3cb494fac254c1a86093e90fac7d247deb0d3b059d85d6c11b632b49d7ac5de41af12af5876582eac5d0922f5927a82d4a79eb0d7b167ac319c796934f585868393249eb0df3122282fcc3e462644907ac7d244cca1f9297bac30043f4e0e67062d8236c10b60ba7059d829043e920c89044487e4a52eb177d0726824fa42eb1f8304a983a0c3f4e0c5b04534e9d6167a175304198c1d412ce0b67055e8316c1ab60ea710ec4c1d61802175304198259c1ace0b67062d8396c1ab60a3b0bd38256c75022ac50fa48eb143f2531b58464886d614760d3b059d8316c2eb608db04938cad616f60e671e5ac2cf44182314504a9829e4516b0c830fde4c2d617c60a4306a94fcd62ea62b350ff1820cc3f663aa0959ac5c94726209c4919ac7ffc4c693d35861187d8c46a217f8929ac308c3ec6363505664c4d618463e34909ac32b4187d3e358fb1833346c6b2051070d498d6115a0abe9d1acf0d416792a35845682efa646b178704238f0d6189a094d047e82c32486b241504194e0d612862f50941ac5d4c144e0b671570830f25fab0d33052e4df56180208890fd087e14126933d586008216c3fb60a4104448be54126939d590ea85d4a53ab08c9115885c9243ab0a3b049d88b0418b60d5b06398259c797132d5856483a1c130e0d5b046d824ec1c4e36f8946ac2b243f520e6917ac4fd561592295506ad8bb9410d21f9d0464838ec16760e5b046d8269c1cce38f894aac24ec1b4e0c670464884541ca53655856483a1c144e0af50f74830f244ab1fd50f774f1561846179115a84d15615922ac51db28356c1192086917724fe5613c63b7897cac300411921f4913328e3947b2a17a10fc24f65618021fa105c44d65615920cdd0656838f4104e0a27062d8356c1a8e093b0496823a43e9132958bb1836cc7a620a1a964ac2e741c653495860082b24190e0a8707438316c1cb60d5b042d85cec134e093b0633823243e920e531a728290416120ca904788845619e209129f0ac7d641a492e1584648a8543e9126159a1c823c419512a1585648d994750122159e8285ffa782b0d5b074382d9c63a12415842e832b465c128158b848222464c92015866c829027fcb0c01056487f043ee2341118dc4af961802) (ReplayFast.packedGroup 6 0x173b06268316c12da2f78952dc300415920ca90b9d87cec18b60e5b05ed820ec1be21f0105c44fe6e100a1f5497cdc30d419ba0af5061e88e942ea5339b8bc88f4d247370ac90fe482aa46de6097306b987cd4156a0db505da8f92c763608bf124d824ec1ab60e8706568a35473aa0af4924dc3004159208c90fa487dc410d20cf1065689d2475653b1b90a5832b458560d3f15358b5ac18be174f0b9f82b241a7a0b3d05a9835bc1c3e0b970fa987c6c193616f305f982aac1be608ab0bf58afac1dc63bab046487dc43f52224d06f18cdaa57d720c112758b7ac2f623eaa96f5c20043f8a0825056282e64194a2df9073d82dec18b6175b0b9d834ec11921f491c72838841cb217009275c2b247cc626d3139587dc410d21fa911fe8beb412a62afd11364cdae3f7a1ffd065e4f5ae11160e3096b5c20041a020b010b7b8dd04166e1f1b064d85bcc17e60aab0bf58c9aa54d708f11f554c9ae15920d3d059e8a1e474f20ee305be832f43ffa1fbd1dd5823243ee21fa911264eeae14760e3b049d82cec18b60e5b06ad8236c12ce0ce705138399c5d553eab9f7a823225d570b3d0ba98e2b41ca61fbd1aa58c6846b3a377904194d2ae19920b530fa98226c1d3609f3060585d2c1c9627849395c5d4c11920a3b049d82cec18b60d5b046d8276c1c8e0d4705638289c1cce38b9057a8f0ac10ba0833154e8322477593c2b98168bb9258570c01056485d4c124e0d27059385c9c59fa0c5b072d8356c11b60a3b067d8321c104e1fa704fd87c1c2f4e08fb0fad823243e9217b10fb8823c410d21fa90bd482904187a2ee5057a822242f420c73148283b8c12661fcd1bea835e4140a0b990b9f835bc1c3e0d3f1ac24d52e15921753073485d546fa20c3c90a5ca35444193e4b856487ffc2efe08ff04ab82ddc139e089f0faf82bfc66621f1b044d8326c2de609f305f98272c15960dab06f985fac7816176f18da87dc43f5237f5057a824fc721621f505f8897cc180217530fff8f9b41a860e210fd08322411120a7906f7839ec16f60c5b0bad85c1c174e0a6704a98344c3f6617a5049a87e4c1c0a1ffd0fec4e42e180209270b938316c11b60a3b073d87d6c3e920a410fd08350c14f13c0b84788395411920a3b071d824ec16760c5b072d8356c11b60bfb04938259c180e0e8707338fcd415e935f38ff1820ca4be70d3d1436890947cb20bd905dc83164197936f3856485d4c40e61fa9073485d5418d208c9051d838ec12760d3b059d8316c1cb60d5b0bad8236c10b6092704b38336c144e0c470733820cc48e6217306568a35242e70c01059e884cc44ca08930fde8290c1aa609fd06fe83934144228c49239c7ffc127e08dd061e4c1ce57f20b3c9039cdc0c7c662133045f82b24536608690464828ec12760c5b06ad8259c1d0e22b294d9c32b465aa093d057a8209c18b609671e594eace148232e1043088cca45670af51e59c300415923133046487d243ee2086906788d4cc739a0861059e832b465c20d5b191a48cce1ab6178704238e8d26a6717531d40820d41ab624349899c32b473a921338fff82bfa7c671fff167e8f98c59260c89136982bd46fa6177f047f8255c16ee09cf044f87d7c3ffe0d45131a8bb4a6fa739d30fb88232412760d5b05138d54c2ea6281318a94974e3f6608329ce9c5d4c7486342304198217464452ed38fff8f34c127d26d387438c90c1ab61f71049d8232279a71fff13a983904157e0c230fb18286c2de61f8b17cc8f3447aa527538ba98e90c4246083315318d08a7aa70c230bc88864a6aa70cad1b9c4954e16a61f5317c8896e262a717531f498234c146a3a43072087dc41192093b06ad89d9473aa2ee50b9683a741c3e0d3f0b9f832bc128a3ead0ba78317c100223a1061f87edc2f222df11e688e9441846092110c9ccdc41c613e938ba987ffc106634230fb88232412760d5b05138b70a592717530fa4828ec1c76093b069d8316c1cb60d5b0bad87dec3df617070ba382b1c174e0cdb075d82bec198e0ce707438289c16f60c47057a8804c702630130ba98234c18e62ee506f687e74135938138ba98a04e3f6630139816820ca40271fff049f8cf8c3e1a0bed06d6826b257c73cd107184cf8e2ea61fb304198a98c3ee2356304d68ad8c12d217330f8683004167a09ed17b187ef417260d030f818320c126a0e4d04a683084105a0a0506bc87e125ec70b3d06868288419fa0e4c95b1c30042f823d110bdc829942f253563859e831746b86090d0fde82a3458453e6384b38a29418b60c89051d87d2254c70c01059e8dc8c3e920a3b071d834ec18b60e5b0bad8216c15b617070ba382b1c174e0cc70623829041d1a26a304f6826b419e20c5d1ae187ef417260c8311a6824d24d470b3d1451824d417260a650fde82984105a0c4d047e8253251470b3d0bea833442f260c8305304dc8e18020c8905448290410b60a5b062d8396c1cf61f070bd3824d4728617929091c300411ce0ce7062d8396c10b60e3b10c04c88e18020c890b76882b258470d0307264d08e1802175318e187d241476093b062d8356c10b6096705138290410661fff1ce18b70e605a093e9ae1cbc441c260b6c9ce1c3a341b5a31fc98e1c300415920b3d0ba987ffc19120a8905208a29410b60a5b04198316c1cb60a3b073d8209c11ce1f070464824d410d22db1049f8e50c3f7a0943073c87bf41bfa08b29ca1c38e46b0129439f218bc4412860e4c9f21c2cf43f7a0b0d062183932748717530fd98b10a64870c010643896041d0d2c43860085d4c47061f49051d824ec18b60d5b042d82b1c1d0e0a41057a831cc7f212383860082b243ffe0c8905208216c7b8a0c5b1141828ec104e0aed0464821a4187a1f0d049f48a0e1802175318fe8316c14760c870fa482bd419120c731601829026e070c01059e85d4c713a27ad134e8ddf459fa23fd1ffe8234c19260953072987df43f7a3495058182bd418e62c030520832246a892c03852d82d6c7b8a0e5b0bad83b1c118e3db09ffec2cf444da))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33f784198d7dc616a1fbc96fbc222c468d35f78ba987dcc16e6083294fbc2074147d31f7971c82e2a43ef087f17dc8ccda5def17e5170a4dbde102a3906937bc278c3ea53af7923d87ef255ef0ac904ad8c9441ab60cdd045d898dc482a0ca8947bc9ddc79a21f8b0b7985dac7a6e0e5e93bbcb5dc1cbd3b7786ad8256c666d33778564822ec5f2d3d779d638c8da5aef24b710bb8ccc43e3616f30bb58f4da42ef17451fdb87cbc116a0c230bc88f4dc3ed608eb04f98302c19160e1b0715838c416c608850bfc4fede199217450f978308c2f223d370bb587dac2de609f30fc5824ac3e360c8b0fd58386c1c620b6304a882a14190a0885191c85f22456f092305b14f2de2ea60a2705b38c0e2496f30b7062f8a2de163a1fde985bc317c416f0cad111b8ccdc746e273786ad8ecde108e2b37980b8c6e2666f2d37060048cde11261fbc9e9bc308c5af52d3785f0830441481253786ad898da726f16f3040d4a4de1846179106988a14419992e3786ac8295447ad26379a5885d4a746f0a271ba8890da646f081d06af488de12b6325106ad82374486f328715f04e0de163228379e648beea606f0b51065182f327faf08010664824c41a62099105c88ae6267af3371069848f5e187217d5057a8321c1d0e0c5b06ad8249c1af633c09f6bc2da42ea12ed78fc78382412923d45156bcb0441b1532d794c88286a45af0ab515e88ccc259af275906034d35e55622c00926bc30045d0e0b3c946bc2d7413d930d7856485d4c112a0c95057a4dd5e12922b5706a44ed5e187225fa95abc20041992087105388c6425aaf095b15588216c3eb60c5b046d87e9c2e4e3056972bc7e9c2e4e2a96932bc8bd41b862a44952bc7c7443693257952287f0c16a60df31ab68911417e60d2313224c15e1a3a20c11b634fe5e4e020af297cbca0d4195137978400833243ffe0e010480824441a220b110b8882f243dce1fe70f8b83a5c14ae09570bab82b5c1a8a2c96954bc83047d8d32978bae828d419260a72964bcfd9c5dce291705cb8a25e163a0dd6984bc30041592362d1f038dfd4798e21b511cd8356c3e920ca905e38289c161239179c3282902522f0b9706eb833cc1c2a37e718628f5ec1bcd3a178bba823d45802096705b38316c1ab61f8718dc832b4602f0b3d1abd8250c17fa0d4c9bf3c222c131616f30605837ac3e360b1b17508285c2e8a200d06568c79e1ab62be11ca38ca1a5dcf0e611c7382d4c6ac2088b19b885bcc3e361f971a73c7f0c580e1f529c73cccc43e3616f304458d5827ecf0de9058c833d416ea1f751ee08379c2e7608bb055d838c418b60d5b046d8222c1516098b073d87e9c164e1f670b7982fcc18160deb0f8d85e2c16363331175085d8c142e0dd710608869c1cc233a7058e82e5a674f25c104a98eb1c54760c57058b820741dca0e0904a44869e1a7a0b3d1953832f410fa1fbd1ca182e5a654f0b53069187d4c10aa22bb04118d2e2714f16f30f8d8ccc2614f088b05458262c2de60bf30605837ac1b960b1b16cc48c9e1a7a0cbd141387d8c2ec608230664834f416a60cbd06918240c1b7209cb06e585bcc17e61f1b043587d4c162a17150fda4a09e10020a1b048d85bcc17e60af306e5836e417720bd9120448f1e2f861f991ff04b71e3ec617630be18ec82738f0e3d046e83374650e0ca89f63c254c5d8f3ac706a94db1e12a634c706a94eb1e167a1753064983a4c58753cc784ad89ae4401934c7859e85d4c102617e31863c7ef4112608329fa3c2cf4164e0c6704a98354c1d2630c099a3c282479212347860c8db027a8f31491ddc8ba0440192547860c8ce62728f2e991f588eaea628f17531bfa82bd42eaa083304b38d81c16cd2a4784c987d92648f3bdb053c4891e1b66344716c88366a688f08010664836cc1736179b0fcd827cc17e60c0b0f798212c3e560bab0fa585f243fe217690bd2831246bf608a10662829c42e012e87851c838e47bb526878fd6835245d7216ea9943c8ae42ea5228785e283312790f1fa707338316c11b6085b0b9d82cec45c920878fad8ef443f792f078fc58dfec2de60bc3195c4ac1e2ea608bb055d8356c11b62ce10fb38d7ca720f320704644a41e2f2231349883c33cc3fbd21078589821fa7c0f173b045d8d81e18b60d5b073d87e9c780d3207930a82b22440f0d7b1e03c2c9c79692c0784c589b2418160d23058d85d8a600f095d04a885da27ff721b515bd87d226ff70d3d0fc58312c2de60bf3050d85fac69092dfb860c831226bf70ed506d2497ee2faa0d649cfdc5d4c144e0b67041985e745b612efb856485d4c11760a2705b3832a47da20c3c9e7dc217419512cfb856488c041ab608bb121882cf414760b3b062d8236c124e0e6715a24adee159217091a088fd127af70cad1bdd4b5ee2f220ccc9abdc3004167a095b06bd8211c164e1fbd136c8310c129a098d05418290418420c789e3dc28446f752c7b865482c241481247b84c68290270f72ebb046487d2419e2355a9fddcd4ec1aa52fbb975d8deee15922259174c8eaec11921f4906ad822ec144e32e1071e8a6ee10d20ae90654486ee3f7a0d0d05204baee18020de104088290275770b2706338dcea6577353b04a648aee104617f89e5dc7ef41a1a28c49a5dc34f41bb20eb9065e8378c104920bb9c488ec227e77170105ec832f26e770b3d1a9d8b29456770d5304a683534110609fd0fde4d4ee43120b3c929dc27542ed1393b840082d8411c21700909dc20043fd63b89060582d8411c22788951dc2cf42ea6099305498b0ee3f7a0be30419490ee19920e1f0fdb82e5c2f91203b86b785bbc12e220f89bedc30644e2209489dedc3004167a0d39049c8f76e402a1fbc96edc2cf43eb208d91ea687ef253b721db06f28363a43b70d3d06c182e0c1b1e0bf70fcf827fc1a5e0dd7043f8306419c20cbd040e8ee2251b708ad061f4c36e15920c350bea832a42e760c5b051d8232454b61f4891adc7dac1d993d5b869082c842f49355b860082b242de23a050520832a410c2) (ReplayFast.packedGroup 6 0x5e4187438289c65c26641071e55906b4027100b320c2b242ea6243715f0831cc59714a41999b8fc3c5d320d4306a6825341ab60a2705b38cb841c7a30310fd38316c124e7800b420c7f8c64e14841999b8ecdae0833cd11feb541061802095b06bd8211c164e301705208bffc51be0c78b3c0cfc3c1ab67d80bdc0c33242f920a911560830c43e5a1750b1c0c356c525d4381872c82092fb030ac9045d8289c738d4d81931b8337479f5558185a987e543f222d5ebcc0c200419920ca10b8087d047dae0c30b0c0dd804f1020c3ebf40c2d4ced021fa318ec9dc02ed030801069e82d4c12c64281158085e943ea609030fec83acce6014281866482d4c1a6a0ad5076a94c042f91548185a98ff5c69ce3370bc40cccdc63ce3b36b440c362c2f1616f305f987e2c15163fd6bf80c304cbe031fe318635bc061aaa4f018568832a2ee030cc905a987ed456020b950fa985f2412ba2246b980c3a8411d95301964a87d4ac6030a1b058d85bcc1816098b1827534063e5a0b511888824c2ca030c01059e82fd42fea0c4d052f524062e8a08aeb880c5d14155e08ad061185e4467ad5e019acf87c6adc030d4d3c0082532ec031f5b10f48c522cc030da30bc25180679d21fb8bd00cedfc48f15a01988888862d403174513df52806142a0e1506c7548063f8617951fca508061a9a094d3a008308417fa3af6ba00c3004d0020879063082902f0030c011bff82cf2d0030b3d17ff83534129a0879068682a0c3f792fff9c1a82cf26fff088d1e5d49ffe18020b3d19af8d4ec111a0c8d10dd835326bff0e931f07497fe727626889cffc3ab45dbd29ff842d8256c3eb60c5b06ad8236c3f4e0b670b93883041aa62a3b04a94b3fe12922ad706d2493fe1bf2265f04ac4a3fe18020b3d046c87d6467dd2f7f856487d2447363d5e9dbfc5eac10d616f305f982bcc3f16178b1bab495fe16721fbc9cbfc256c52ff0d7b05938e1fa42ff0b3d0ba98254c1aa60b33151d820cc78fe2336913fc370411493c7f859e82af41bfa0cb90fdc4e1fe14f224d7073c4c1fe12b60d7b05938fb9477b62df893dfc5f544a613bbf845b85cdc727e0d5b074382d9c417e3ebf07218236447be2cd7073c4fafe167a1fbd04938349c18b60e5b04038241c717e1765057a8255464e138bf8ba9821d4106a35cc905fc5d4c1a720993042187d941c0e0c5b073d87e9c3f720a530ff18389463a1393f859e8281c1a0e0b2711ef8ef7a5c7f0c0106d082e8411c93a3f8fb28359410a60c53043a87ee459ae0b24921fc36841481383f848a82d22507f1fa1065c4c0fe18160b2317044ff7e3e4217a497efccb5c1ac537df85898d6424fbf0e151f724ef7e3f7a0d3915234cf7e1a721fbc91efc236418261f2496efc23741b460d2c92efc242c1a1616f304f98362c10962a9e976fc23141c2a3d47106082c9c2e4e0d5b046d8da043eb63bb8926fc350c1c2a0952946fc3184129930df849387ef241bf0a1b048d85bcc17e61f8b0bc58aa7a56bf1f0d05164cd7e163a32ba91afc38545fe93d5f8674832a25abf0ba90fda82e745421395f8519821b252bf095b06bd82c9c5bf220c1126b829e24cbf08010bfc87d041bf1325f8579837cc2de60bf306c58312c553d385f850e88f0250bf0801066485ed466621f1b064d83a6c2de60bf306058362c1be60e4b13484d67e19360e9b0b7982fcc18160d8b06f98392c6ead369f86bc82e124d3f2e5104c24ea7e3ffe0abe954fcb2444175329f850882f9a453f17c904f985d041b3a235a924fc2b242ea608bb05138f704193a0a9d0fee4dc7e12460844938fc5bcc15e62710958fc33d416ea2a1f0fee4f47e16320a150fa44d47e159208bb06fd89994108a36390bc2823a4187238e4930fc37ac3e363f04950fc9cdc144d321f860082cf43f0e0c4705238316c2eb608db042d8249c1a76177b052087d243f423835053c4cfbe410e0a4091f7c286c163616f3060587e2c13163cd118274c7be19e60cbf1d174fbbe1a7a3b210442825f470f13aef8400833241c620e9106c885c042f920d21129d4e3be19920dd104a8829442f9229af0fca835c417513b6f9f5787d8a56df0d2b0595827cc1816096b057582d344789396f91d08f34252df085b04ad8b55c18b60d5b051d8371c3f4e08c906a9823c43fc60a5d19bb4d1be1a7a088b05458262c622216f305f98302c1cd60ceb0f8d8306c16360b4d181b8ccc416c60a030be185e0a535f08010b808bd2415c13eaf959782d4a5d5f0c0104288d6545f9d3aaf8400828c41d2217010bec8e0944ec2220104d0826942e460d090f894fcbe12be372e9797ca0bc5a5d372f9517829dc119e3d2e9597ca0bc7321332f8fc2831d414893d2f842b8e53a5a5f0b5304458cdc42de63b509497c2cf4164e0c6716528d4ec13262e8906a94e8be645e2a2f858c85c3a645f0a77042b8257c685d2c2f86a182132685f0dbf04df8b53a705f0cf905b14a0be1a7a17630fb18348c46112fcf916c82904191a094d071688b443f0d23cf864d83a6c17e60c0b06f98392c629d29cf848a8a0da639f088b1c538c29a7d9f28cf199887c6c19360e9b0b7982fcc1816088b06f98392c499f0d3118a7824c2519f30a70698824c44e9e3d0911e388c9a4e9f17eb0ff582fcc18160c4b04058c53a5a9f0d1f0467832b4729f170f048a8f1ea629f08010664836441d222b989b27c28442e8a2ff49d27c2004199217eb0ff582fcc18160c4b040585f24509f2ac10b804c13e1a62093106c883a445f31378f84008c43c1a793b8f860082cf412760a7b06bd82c9c18ce2207156287d243f7a0d530ba2837f418f21fa104b2832e2551f1fff057f88a3e58720d8e9e47c5dd4591f08f516008259c16ce0c5b06ad87e1c566d3f0f84238eaea5e1f080105a987d4c3e3616f304458b7dc1a6209310b8085be415f20c511fec4c43e3dea09f5147b4f83e10b6095b0fad8959418b60d5b046d87e9c16ce172717634d03e10020cc906f585fac2de60bf304458b7dc18960d31049888e242e01)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3d0f8087f0418f20c83065c579c618020b3d06f882904124a0c1312bf831e2f4e30c01056482cf481626fb10fe482c24d8220a41062d8256c3eb62ea505ed839ec3f4e0d5b046d8354c16ce17271a63837c4124a0c13145a831e2df630c01056487ffcb5620a410710822241bde0cd52ad89b04419520c5b045d828ec17760e7b0fd38356cac6155b1840087ffc155208f10bb78365415ca25a9110c8a6bc12820e3104a889f043f160e4b0b798302c2f560e9b175456ac618020ac9059e8216c12b629ff062d8356c739a0bbb073d87e1c3f4e08bb043087e841aa60ca90726831e411e209fd056c502c63ffe0e410b7882bc43ee2176f06ca96cc454b629ff349856cc610021fff06b485c241bde0ae5066a998c49fa20ca305a88a6bc2e420b211c52824acce422b6eb498c2b2419522a5b0b9d822ec62020c5b06ad828ec17761fa72b18c2c9cf4416631840087ffc1ad2170906f7833549fa229af059082484c8621fb519988218c113627511c52590c63ffe17ab063585bcc3fe60af30fc582d2c125609eb07458ebbc44020d5ca7e8c886411160e8b0b7987fcc3f161f1b063589f0466623650a9e8c300415920b3d0ba98f31c6fea21b51b168f81c1ab61f4904648dbdc11f616fb05838221c92a20b792a688a4947cda24df06a985bc43ee20bc10fe0820847fca38850726833a418b6088311af8249c3f7a0b33057e8fe6aa9a30c01056485d4c161208890fd0832a414f21fa905bd82bd42eb60935053387ecc49bd77518fff826bcae22174506ad886d46c5a3e0705838251c168e17c70fa482324be8236f7126f8354cbe225e50a2a8c30041a9a094d04108831292a30c0105238c87c11b61fc10bbd839e2bca317530fa69e9442de21f71186d93e446c9d7a51860082cf41482321f0bd0821843f4251110726829e413fa24c5073d5d1462ea657912b8885d141ab6239b10da8d8b47c0e0b0717bf97d046dee364f06a993e46166617790faa55e463ffe09af258888e8462223cd13748820043ffe09cd055f9c644ecc20a1b070d85bcc13e60e6b0fb585d347aa63d3705288e912e3230ab5199887c6c2de60c2b050d90c82dd2308011360824c44f820a51142751a46a4c26a611f2c56a4611ea35f704b38359c16ce1f67062d8396c1ab608db051d839ec18f6095b059382aec3e9208c9177b83004ae223ee51bc08a0fafe230d5b2b8857c46159217530bd982ba413b957118ba28a57ace230db50bda8fb3af6233cd113bb56c46c6222cfd106052c463ffe08ff13d0826bac6233e63167e8f21c7d8d5d118f788284c53a94d11851d82cec18b608db04938259c1cce36c6b488c2b2411760a27270854446167a1f03044182cb2fc230b57066b8de5adc230e1f39305384651a20c3cbb08c3534129a0a79073c8318418420a40b508c2b2418ce0e671a828356c11b60a27059d8dbe2d8230c0105648216c2e762c7ab208c33cc117d44119b048b71af0230ac9045d83a1c178e0a2717cd832a2c02366011f1c500461b463296bff0def84e7c20bfeb7f0c286c163616f3060587e2c13162be2bdf0daf84e7c209feb5f0d57843f3e73e1867994f86195a7de0b1f0cc95c7cb271a0bef0df60455ee0d5b042382c9c4ffd55e1855c8e85cc6c20b4504568c95ca2c26b61105b85d1499c20bf7049b8350c622236090bc88b71c143616f307359b384618a0b510ba6832b4520e2e992e70c20341a996ce19ebd85f5a99c30cc904e69c68479a227113e508abdcc1c2752121a09c484181d60e184008332410de3609061185e447aa62dc70528825441c36229f1d285ad861c2a4a0105fb98582a6c35ec138d058d86177e0c77070a882dc1c8a17450557915842e5a6780a2b0ddc844f42311113888951a92c30e1505f285fbaa2c35aa105a9585864e2271a0a0b0c35ec164e31b917ff8c91a9cc33e5938205d9863ec6234105e187f0c4aa57a61975085d42b4c333052f205a986d9820d3ca530ce5bcfd817261b8d0884d2a4c35ba13d909930410020d3d2680824c41ca20d511d2795e842de60a1b0bb18fc141646089b074d832f413e60c0b132b87c2c1c9649a0abd0c200415e6170b0fc592682b743080106b985ed4666222f5268087c6c11360e9b0b79827cc1816088b0f858392c12620e5106a892686f7021700b8d0cc95ccd4217b5199887c6c1d3616f306058222c1c963fd6b350c2d4ced823cd12d50c7e2c1c962f070b798302c14360e9b1efc5f28610020cad13f88308c2f22311111d087d8c79a20a1b070d838c42de609f30490839ac3ed629af0ba685d04199977219d1782efaae43092114d759c862f223a70a390c308c17f17b2184458262c2de60c0b058d9fd02a6437601135c58c86f44208c8a190c308c2f223d530bfc822141ac5752186648beec612e1745065788e8479a27c213890cf54ca2431f95196c5848615e60df304058a9142de60bf306058286c19361feb1f575e88641820d5304a991f04771e0c1304498ac1c6ded7c2184009db0464ae30970ba28f54c67360caf0490822142e020b411e2a5c08665c20e3d3010d36041591402186db8baec3f6d5fc1862a89442df830bd504ae85da2ef830bf50bfa99f06585e0a5ea3e0c3004167a22070fa288304771e0953055e8320c18f21fc1056c5b7061c2a0bfea6e0c2d4c404a79c0aae0c2d4c560277013ce0c2c4c3ea559c1869e82d4c2e861f43064782d145fbe2710bf60c2d447aa55ec193888c95c42694ec19ead82002ed830b53192b90b042de6088b050d8ff5c3ec60e4b178387f0c5d2142c18fc587c6ca9015cc1865687d3ad983080b12228995c607d54c19aff8ba92c9833cd10fc58312c1c9616f305f98302c143617eb074d8b612fe83261f0bb157d063f4e0a67062d85d6c124e0b7b1c3f51d061ab67b4185938319c7f756b41b1a08387a96830c0104e0889faa6830d33131b58d0679924a40a1a0c20042e1e08ad30a085d14ac820c0f19cd85e447aa60c2305288221456a20b411d2858506bc82414186ad8256c9081) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac90758823243fad44d9862f834fc2e7e6e10b46cc9ae4b62148d98487830644eed50d98fdb9b842c1b31745061c89efc3df609fb062d8396c1cf60d2717ff829e2f6b308d919ef829e2d6b30d5b124f9f602e6b31f990bcc8fceac6b33b77124f50d6610020c191bed8cd1c1a914d59851c8a3faeab3333729f0555662de609f306c587bcc6fb55959b8ac8f702d2b30d432a608ccdae2b3173b045d82aec18b60d5b046d87e9c164e1f671f63559661ab6665984ad905828cb32ab13d2cc216c3eb60c5b046d8b95ae4b316e720088f2dac4b3080104508b6a2f8b30ea304728a3fccb320e06ba2cc7ef418264b40b22cc5f541872505906ad822ec7b822e37202c54166164e6799183f501662ea608fb06fd83a1c16ce0d79300882bd2cf330c01059e83b6c1af60d070fdc8370411b20e110fde8264c5c7d5d99b1808edbc5e5e093111e7834c2cb330c5b22ccc39ec3f7179998fdc88384493d699997c0839ea93330ac90ba98927cdd325e40a0ccdf7a4c7d23d09364c5ba66193a093ca74cdf3a499322711057985bcc11160a1b28145aa66195e0d4d061185e449932080d07668fe5c4e216c99bd8c932661a7a7ce9061185e44c6020b6306988200c11160c8b065e85bcc13e6097d2b4482f2c1cd61f1b0fb58fdc454d20978bd8cc9c4415e60df30b7982fcc11160c2b040d8286c2f960d3d061185e44a0526568b28cc2cf42ea60ce305718374cbf927ce93ff49cfa4c432271105798202cc24216f306058222c14361feb0bff900642e8a1faf2814836fac43317ff06798f41418ce0a6706ad85d6c144e249f0623824f41d3a0dbf31f4883243e7e09832e7050066b3d21f3ebff4c7cd4156a0db51998896a419360e9b05f98302c1be60e4b13888933ae7d317ff058e87cfac7d3325713889db02fbd30deb0bf587fac2de60bf306058222c1896080b2174567a618020cf307298350c3f4e0a67062d85d6c10b60b7b06239d842edd31f35055a836d4666225a9064d83a6c17e60c0b06f98392c85d327111feb5f3a618560a2b0b79827cc15e60c8b3274c9c44609d44e98bff97f24e1d158e984459eaa492d148e98456836fae1d30cf335088394ac1d30cad2f20503a615920cad1aca8d7e419514f69b83499da4aed331ef05df59da61a7a0c230bc8925a411160c8b05458262c2de609f305f98302c17960a2b060d82c6ccad3097905b191c841006097d0bc1525a610020e31069882484535e0b410ba0909a42de60c2b0bb58286c8e423d3705b1825e41b9a082b0ba68302c16d5426985e5839ac12f247210515838ac13e60c0b070d823ac16c63d3706e685d32e0d31753065782cfc1c7e0a5f0bcb87cfc117e397f06798356c7c0e2a571bfa8d8b4c6225e41047d837ec144e0b671e8f82324be820d7904a98354c9d5208330599834cc15ea3655061e8399471ca0a39066887f343f094ea98ba9828d41766351eb354c308c2f227aa984008222c18560a1b110c838c416c60a5104428a6bc16824720a654de2a41bfe17ff05eb820fc815178a986799bf22b15308bf06ff85ffc17ae083f05bf902a6195a7f29964798502be53093518a35bca61002092114d783904195a2eaea394c23d42e8a41290fc58312c149616f305f987fcc11160c2b050d85fac3f967829069e83abc12f2086f065787c74745e0c230bc8958a28253422905d7924041c2e0eaf0fd7968a2ac530b6323908200c12fa0cbcad14c32bc2e3a53e104375c8a619364dc931a487ed284536fc90f8d8326c2de60bf30445830ac143617eb3c14d40a496920e3f05bf8227463dd5029861185e4416c63eef071857f26195a1f3eb7e4c332416a64dc9296498d243f6a17ab0fd5831ac2de609f30ff9837ac14560d1b23a4832fcd5914dc9866482d4c1a6a09d506ea85f243ea60d9104119bb241c621705054285fe446a20b62b764c322c131609f30605828ac163622bb0f8282d8ad5930cc905a992324a593088b04c5896a42de60c0b042a87e5412560b1b0fa985f24114609511c1782612919363490fda85eac3f560c6b0b79827cc3fe60deb05158346c96924749861185e4416c656891d9052d26177e1f1d1d17830fac6930cc905a9821543f2a1f530be48228c12a20e31047c87be456f22b9105b152526113a2a8eb8a4c2b2414320919065450526167a3943133c839e2dc930d3d0fff82454127e5a91055c8350cc62217bf3a2894c242f6a1735065a826d479a21f8b04258312c2de609f305f98222c18560aab050d8342c1a560dab0b8d837cc115617eb3e4485ec4b31209af0ba2886d46c5a3e070fa497d04640e0bf1126f8354c2ede0d13077194a243f8a0cbd1e3c8380c2f4959898fff9ea242ede0cc53b44821f4ad122cfb0fe882f44755e0deebb44c7ffcd5115689869e831f412fa1ff8bd44c7ffca5126a899d9092a2616c60c23055f54a261a7a097d053e82092f91308010fff8232414760e3b059d886d444ca0c5b072d8236c2e8a0d1305fd8249c12ce0c070733826bc1aa60ee3151d837bc138a5bf10bb79cc247db21700b984c5dc487015309860082b242ea61fff3ba883814a7a20c75073a87d14c1e208c9051d838ec1a760b3b26888899418b60e5b0bad8236c1a26085b0b9d826ec17f6092704b38301c170e0ce706238399c1aa60ee3151d837bc138a0cd538f8832a41ad273f1360882904b7e2176f06ca82b94fbe225a90748838c410a209e906468c0c42f662943041956fc6167a175311ef97c02e7e31fff07209f7c47c2a176ebef8c365415ca25a927e88a6bc9d820a5106d5838c413e60d91042589f02e3e31fff05549cbc42ede0d95057290bc42fb20d090bd2826ac1b5616f304f985eac11362ea8b978c2cf447be2337101650bc610020d950572896a4443229af05a085dc412820825071882aac12a216f30fc589f02c1e30c010fff9e9c43e920a3b071d834ec16764d1111328316c1cb6175b046d8216c10f6092704b385f6c16f60e6706a98a8ec1bde0cd524b882904bce20e212ad8525c61802) (ReplayFast.packedGroup 6 0xa6733bc8254aa7cb292f06ad8289c65e25d99264c884d41a3e0a7724cc5979665e25d99264c8215ab3cb0b3d0fd38299c18b6175b049382decf6b20e78af72c34f416a617530fff9a5943efe177706e78327c11be0c7f057f837bc60fe0d5b05b39f3a4834a44112eb29039410660cb30fa98208c16c608033b5c95a242f220abea072c2d4c3ffe0c330fa98228c951177658fd38299c18b6175b049382dec5bb62df8a5b2c2d4c19660a930fa9829cc104622b6aeb2c7c6c19360e9b0b7982fcc1816088b06f98392c89f16965a352838fc167e08770fa78297c123e08bf0b77835bc60fe0cf306ad822ec1d0e0a2705b382b9c2dce3dc1056482d4c2ea67ce9335290694882253a5057a87f54106a0ca9041982aa410ba0c331cb8828f413860e5d05b18228c5f221f532b4487c6c479e16f31a558222c3f122218a9d2c2b2416a61753043a8395412aa0ca90419835a415ba0cb30549828f414e60e9d049197a9473220b62a0d2c286c4e3e6300af52c33241d363e310605836446b7166a5ae5c990e28d4b77c5057987bcc1be6080b13d085bcc13e60bf306058260c1116094b06158286c2e960c4b064d87face14a4749053b5c296c14a474904df5829619920ac905a985d4cb04a6a2505bf87dbc165e085f0bf7999641ab608bb074382d9c7b822c0120548307410fe2219042487e24824a0e5504aa832a410660d69065985f24f60a1f52a092c332415920b53057a9c5e43faa0c33065487d4c15525a25980385f22d44b0cf3058e93094129e297106bd8356c144e5cc124cc53096af8a0975068c838648e92213525e25609618020b3d05fa85fd4143e083f067982c741c9a084727e2c356cb78977c593889cf12af8b200d1bfa8356c61ae5bc58513832b493314bc586a196b12e78b32f1110c9f3a4bb326301264c8222c19160a8b04c185bcc13e60bf3048587e2c1696092b0f8d8366c1a96099b0bc599d1419ea0975068c83864426a0a772d62c26fc18020d1f26629a3141d9e0a8104c082cbc5132178ea662c3004167a0bf50bfa85d7c149a32491ee05a316e18a0cbf1ee05c3162e7608bb062d8356c3f0e1fa7059395d1482f217eeaba2c2c746e756745859e8ea7ca68a0bbd0bde8275c1bee6518a9a2c26fc10ae0d1f065f9651419e62c01041f82cbc2fee17ef2b2c82d9ab28b0c0105649b91410820c410758826c41b623bbf0bfb5b91610020cc90564834f416a66b850be482aa41b2256891d909dae416c60c0307018208c195a0d85074287d4c10a20a510fbc836cc2e020e5d0fd882ea449da0e9d0bd6828f41492082705f88316c2e7609bb06548895413d16b858400834f416a60d6904a89da143ea6082305b18ec84195a097d053e95a241bf20e33074882c141d3a1701071085fc42ed209a1072e85c3451117685869e8228c44020b630701831f419796a85856498364187208e9053c8239449a20e7aae42c8cd486096c858bd5821ac2de60bf3057985e2cc6097885866482d4c13aa0dd52d8298c141b160b8b0b79827cc3f161f1b06a585f243ea60c713d82c3644bf815b05992f95be42ec2730584b0831c46d416305938890d62860b6e05248285bcc2f565e051388837cc17e60c4b064d8ccc49b921fb4a482c2bcc3f161f1b227c8ccc49b9225a8af02c222c44316e058fff826bcae220d5b045d823ec1bf60b670fff85de4f9d27fe906bc97014c3f20deeae02c332416a66ff90b7982bcc3f160bcb0f8d89c4412f2304f12d4940161daa0ad50fa985f241b2222bab7fcc2d4c111617ab040d8286c3f6a0ed5056a9b7e416c608230fa98326c17e60df313888bc3adbf30d3d04918200c108a1783042895a2412620d910748825846d4151f9919a9e3e2c3f30ac90ba9830e4c1b26601056889de4106556f985a982bcc1be6325f0b7982fcc2ec2096104188252c193636a12fe087d4ad9f317ab138f8edfae9f30e09066a8c2441c9144f993889ba42f1f30c193ff4984844e22340f2ecc543e6798e4659346c503e6115a0c1931f457de6115a63e0b7bcc2cf46a7635f7159d8ba92cef3368906a951de615921f6906c456de61cc67fe8b5bcc350c10bd4b798f9691a42e6f3081d109d54de6107a0cf50fee50de614220e0ebebcc316c10b63336b6bcc362c770a178ababcc2d7456bd55798456829dacaf336d91bc7515e65802797985b38356c82f16979bf08822b43f2d71798ba98f05482f1617985288ade282f3095b199b90582bcf317d5061c901629cf30cb51e6887e2c149616f30ff9830ac3f963f78a53cc2d4419466fe105b1589e6f62232591e9b5f1e63f6e7878ae3cc209c144e0c5b06ad8249c12ce447986338aa5af0f3403906ad8289c194e0b670b739d8e43f4e086705338316c1cb6175b042d821ec158e09270f9382dec99720983043b8247cd1b20e1f3d5c82e5c18be173f069f82c3c168a0c19061f99ce4fbd276e905ae830f4bd724e99065757ae62ea6781120088fb42ed730d3d065e85e0c726e0deabd5cc3914172e0c5f0b9f834fc161e27f1060c9ffa4b9732135365cdf7a49d314cb9bf088247c10ee0d450b9f820041a7a7f390f7a827d43fde0cdf346c92362fe735739346c967041c3e6439058755ce61a7e6e10b39cc3004167a17530bd18e7ec16ba725904698324c187a69110fce838d414e60c2d0be682a8c6ba21eed0fde826241d120a6d06368290419720cd90fdc85ff43e8a0e22bb1cc5d4c10ee091f05cb8317c2e7e0d3f070f9e964d1b20b0f221c820cc2ea60b45321c8260cc0720d52b21cd7b04a1b1443986498254c1306213505a294d82e0730ac92f94832a2c0730d3316d8500e612b60a7b06bd87d1c138e0b27063383514167a7ad904c18fd1c12a60d5307498364c3f7a0dfd062f93762dbb309711343537662e7e0d3f043b826b4123e0b97070f97b64d1b20b0f060c884d483b376e93f6cdf7a499315ed9873083004ae220c79065c831843f4228d6bd6cdf84489b20e61048f8317c2e7e0d3f070f821dcb6225ec10587533661802))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b0fad8ba9418b608db04c982a4c3f4e17270fde8c2d410654c2db816940b42dea0a9704db82d3c3fde0cdf06a2995e2e05b1f192bba540b61a8a602d860082cf4e5ea49cd05fa85fd41d2e0db7076f9cf342e5a5e4106ad8211ccf8173cdaae68297c12be0cad2f208356c108e71a1073099402ab9b09831b38979041ab6084704268297a939b0c01059e91b341d3209992e6087d3c1a864600a766c22b4a2e976cd8549820d416c966cd861a8b2128d9b7b4d0b96822b4c3016acd8400834f43e6a0ab507318ccc44b521f1b044d8326c2de609f305f98362c13961f0b06f985fac1b720bb937a69e6045bf60cc11d445bd3610020cc90458832c45bf5674db9bc8f4228e9b221104a45ed3673fe20b72d265ad361bca0ce118e78b7ec12620d8b0bc585bcc17e6170b06f587c6c12363d0930da9e982b29b1789077282794d099714d860c9dba4e2a9614d85a893554fc9b1f35055a896a42f220e30bb26c308c2f224e78b326c20748b19464d840e90d62f49b0ce11f6756936172e1fb7069f926342f120c19055c941341b6a0b35045a83b9413ca16ef06b79a134c46a0caeb426c3814bdca0e61362a541369f1a200d06ad97904426a76e920cc53e361cc24d8cbbc6c34c4126226c104c882e4414a236a0b5c6c328c16a2346f049854e362f160bf30545824c41aa20e512bd053636187e598d051f8a7dc8b1b325f344098c12b31b7c792e3c8e17a931b0b0f287c828fc1b5a08010564834f415723cc706ad822ec110e0e8705e38289c16ce5e413dfa839844d7209e137088216c14b61f5b14ff8260c18b60e5b046d85bbcabea0a3b0fd3820ec2f4e172707028254c1aa60d13077199fd41ade0ae5061f9e044139a1fc905548d52c17120af51c1f82354146a17b1177d87e4c1cba1ffd3b5c82f0c12fa0c0d3a0687e2c10960c4b052585bcc13e60bf30ff98222c1556176b0565836ac1be60d6b041285d34196a0ccd049882644c4b23fdf0b805d03679a2243b048493fd42de6088b1feb834c412621ef304c88314413e6211906d585e929feb0b4b0665826ac8d6967f5859e9fc042ea57bf586008d8b4436a1f4904649e8d496ea3917279a85d4abbeb0b2706338fb1c53ed75f586da8a17aabeb1753135c8278410b60a5b0fad8a7fc18b60e5b046d839ec3f4e0c7b0b938254c1aa6217f057a87ecc126a083306998d95295eb0d9d0be45cbd619920b530b8a87c541c9e081f070f94f84e9eb0e61227a9a564163d44f5999b8284453fe2ea50507823bc1a260c19070483b94103a2cfeb7bac2cbc107e20b7045f55dd61a9e20b70ba751dd6416e173ebdbac332416a650050fda52dd6161e0b3d0ba9975d419c60ae32274575d69aea5cc12d30535d618020b3d373a82fd42fea0a5f041f8350c1c9a6a750423545d6bef23d0906f585facecea1feab73ad49d4815208bebb3ac5bcc17e60c0b04458312c10164e60b53ac356cc1d14a7585f99c9d618963cd0a93adf1d41b5a7f113c085f1d618020ac90fe488e6c4296098331889aed4e76a5711339a8f81c54ae613517d68356c11921f49177d823ec1bf638e50fe6820b43f423af519975aed619e24d1104645ced615920e550baa87ea411920a3b071d824ec16760c5b072d8356c11b6096704d38289c1cce354b1839586d61b1638a736bc5fad61c965161060583a6c666176b59a98839e2ad6b0ee504f2831ba8d6b17a5312c85da2b56b4735281a8395412aa0d5b045d823ec1bf60b670654835e4106627bf0bc282a4c11a208e93e2c5a2d63ffe6e4904475c2d61a260a52a85ac2b243f920e5506c4994d2be6b095b1ddc95c429e6b2be505848234ce07167358bea914d28e6b0c01057a88f5c190e0e87062d8356c10b60bfb070395c44a06a0ec506e0890fc76ad653587628ed5a8a6b1f1d309a8a7fc12a626b905498c51c7ff561358fd38316c10b626b92fa05b8d618025035061c83b141aca0da11ad85e8d618023ffb04448bce2946b0cc9069889b047b116235b22c830e42faa2e3710608a1c480b17435877287e3aa86b0b27223c590d612e26034a21ac254c1aa62a9706898a8ec5dae0ccea81ac30e4a0b1603586a48c7dc2f897fd5845d823ec1bf60e871b688da7aafab417906ad822ec1d0e0a2705b38f7041a5e6dd53eea58f5616c609230bc25f75617fe09ff2cea5b7562f6a0bf70fef8375c17fe09ff3ff49f552b3ab0ac90ba99ad54132a0a55072a825541952083306b482b7419665b550702834f416a609d1069782fdc3fbe0dd73eaa83064f9d241a522089ed54426a4999051e87fb4183a0e9d2f5287d4c10460b6304019dae412fa5689188c836441d221f051b5082584a2a97b55bef491d22b6ab5e7904375ad5615ea17d50437834bc3fbe79552aaa5f5561b1e171d0508902a29aab17910611929e2aaab0d8f0b8e82844b1517955860c82fdc1bae0bbf38aadb2e481f151559df88cbc411160c8b0545821fc2de609f305f982bcc12161f8b05a5824ac3e360d9b06a58266c2f166305045a9b912d8ab17530fff9015419e61f7305b985ddc1b9e0c9f063f837bc127e7979041950156159217530fff98c542eee0dcf064f831fc1bde176f049f9759482f2333706a182f841ab6085b052d87d6c53fe08bb05a382a9c16ce16e7062d8396c11b6178d0fc6824743f4e083b048385c9c952a0875072a825541952083320d283b7496c94a9585a985d4c2f4641a5110c8cbc4bb32088b0b79824ac1b3677150469830cc3fc61f5305298228ced0a0d1304c9821441b660ba3072e834b2ee2b0b3d0ba99c5e410660a7523bc82a4c14a608e506098cf7ac62b45150b9b85e3c16de0a6f0637835bc163a651594ff8ccda8a2b1753220a8213c116e09ef067785bbc163a333706a182f8410b60a5b04ad87d6c5d4a0c5b072d8356c11b60e7b064387e9c18f608bb05b385c9c1aa63dc110bf87f8c4ba60af4a20ad205465e25d99264c830fa902b0c01059e85d4c163a53e5074c82664129e0ecf06a187ee41cf60b7b062d85d6c12ce) (ReplayFast.packedGroup 6 0x6f750ba2821bcfc9a38ef04a892bd2e2070b3d0ba99200c137a0cc305619580c7a123e5926fe5580e1c2a7c032e018260cb6f20b3f1d1782a3c7fae0b1905089a00af80708ad04df5700effd20a8f058c82cfc1a860a8f1d1782844e3426803b7949f93290070b3d0ba990ff4177a0ce305719cff4131e0b19048a888543f4e0c5b042d89ae491d2667d38745cff691d27fe8a9fecf4244bfe55fca1fed3df4c9fa65fd1c9d937f6177274fd06dc557f6d95a6710b2fedbbf4fdfa7d8106ad8211c18020b3d070a930b4ef827c3cbf7ec5cb4195a6438b77ec3004167a0b750fba8f7042e760c5b0fc3973f417ea17f5052f8b0bc4e22172d3930573f6fb7a172d29be990e2e9fb080139ac834f2c9fb0ab9070a9c3f43eea0b1931be8f702e1fb4c2d37be9f6f49202095f045690c82defb172d333e53df613060e631e8491df2cefb0cad3ede51df61c2a5d7d261697bb416325b7931be54df6a6da3e06b1bec2c3c1a1e5aad1f03575f618020b3d0fba999f4fb7a0bf50bfa87fd414be084d0fc38211c12be7e4d062d8356c10a2173b06a38cb84c0420a2cb33ed9bb44269467d860082cf43ffe0e9904cc8305c1c6e094f07678373c105e092f2a3e531f63f7269992f76551f6d0fa0b2f067983854b982707cb43ec2cbc163a1f4eb83ec2cbc168a1f4f06a18233c115a4bbd0fba85d1453d20b8f073082844101e0c1939de52ef6f332602cb9deccbc4ffd25d99365c8233afb7b0c010564994f41222089106488279c102e089704cb87d5c105278bd06f4829d43eea0b1905f3942f42f2e72bd29b69827413ca0ee506fd8345cc7021716b95ecfc3c1ab60dfb042b9f7a4edd240f9274c9069418460e171b8f82d8af17b1797112c8ba641a8660bd285ec22b410ad60bda46e9ccf4f67a536d04f283b941a2e17170ff1894dc525d7b3d8ba98eaec1ab6534119705ccf62ea60be705088232475760d4d06ad835b4178e2fd51970594f6ffba4c2d349e9ad04e279693dbb009d564172d713da11e988f4c6820b0f29909d804d422563d203688302ac7b3ce9251e8356c144e0b6714a48cb82947b093b0fdd82c9cc641623d860c9f0f2847b63410ba75f0f6d87a6341062f5b0f6c68227f10fdb834fc51b6551ca21ed9fd41b2a0d6eac1ec2bcc1be616f305f98222c2f560c4b39145ff761bd21f75058c8f704493e0abb06ad8236c164e0c670fb3897048a5a20c12a1a83b8c1cc26dad04a98344c547667f5070f82e5c2e9e0b0f05a995ad418be5df50b77835bc147e1fb7069f9b2141c125e013afa8837c40760d8b05c585e2c2de609f305f987e2c199609ab0f758266c1516304f3c6e9b5b4fd0178dd86318298c85027700a46ec300415925f9d0f9883ac41b620929067b8320410ee0e1506a19ed041aa60d5b0fd38219c14ce0e6704a382d1c18b60e5b0bad8236c10b609270bdd8301c16f60c47059d94574edda58eca8aec2cf418327c5d04ba87dd42e4a173704f2829dce29a1f4d069b909741cc20d4d073c9052417fa0ad8a12edd5e4b0b97c5d997083a74e8ba0a76a62ed55b41291745dbef49dba481f2685d073093262b0bb606d073b5a176167a0d4d04a690174913a27dea02ec5d149d326a98afcedde7413ce6e1d0fdb5de7618020ac9358e87d5c11020e810414828a42f2e5d9d3ece837948bd97d9da7668fcbabb3b0b3d070a8350cf6820d5306ad87e9c10ce0a6707338289c18b60e5b0bad8236c3fb617db060382e1c16f60c47059d95c7417ce0b190508823243e9232e1071e83534129a096d06f882bb4171259e5073a82c3417fa0c79063282c92913b0e79054182ff43f79609d873094db41b6a0ee50b8b9a804cbca0e16ab8ec306410ae7de93b749b26481f16b1db98e9b8741a7d731db70e838544b825eed1ee089fc4ec02591d060c95476834a7fe922089b2e4187d591d858789ae4d4220d5310608390c164e2d4106ad9c082dc3b561d05ba91d04493d561da9f083854e559461d8587824541632498d2a0e9c876dc220ab913f888e8479a2213525309f2841b6a66ecaa0ec260c1aa625c10fd38399c4fe20c5b046d8216c167626b91b7b823243e920d6f06ca94fb4d7da16ef05729cfb442696bed86008a054159173edb37691ca2a7db17b531f6cf3443f160c4b0b7982fcc18560a1b0bf591d24426945ed860c9e932f3db0801066493b3411620cb1050083b242fae0c1935a657bb67b824c2cb776d25a4ced27b20bb76c28443fae3336b376c7cd4156a333112d487c6c19360a9b074d85bcc17e61ff30605830ac2ed60df30fe5835ac1c9660ed1feb563b618020ac90758826c42e921fd6b076dfdb412f22398bfb6c2004c29a7e4d0ba68374414a20c23066685c04158222d6b5b6d3da492d22c07169754db61cc2496d040b8265c8ada329eb6b6c3354ab822b011448555b63e5a6b8d2096515b610ae0c19045690764e341496d8ba987ffcecda0cf30fb982dcc193e08331dbb82d9aecdb52ad2356936b4f55a0c1f065682cf4d6f23337042d87d6c5d4a0c19062d8236c3f0e1fa70b938354ce0da0e930fde827f43e1a2c2eb836c5c7c1a3e606d84569993280db092705938316c1ab60827045d9c082af5b3dc1124f82aec1ab608db05938b294f6821f6733fa83b8c7aee6dd907375b6b6c6b272aca6d6c20041a7a0c99054c8293c18320d43199b9a56410b6095b0fad8333c18b60d5b046d820743f4e0b670b93910d28d5b43793d56d2ab4b55b3dc11dbb822ea955b0cad3956cf324666d52ad8fff8273c193e1f5f2656572b61422088eb656d2de4d5994cad8fff82844666e695904478a7fc2f7e0c1906f783824103a0949192f8362c2f1616f305f987e2c15160abf04568ff5af65b095b1558998b2d65b0c0104e0837041a49532d856485d4c15ea0e55052a8255419520d79041982b4469f1452d855d8f81c11b61f671afb524b6167a175304938259c67ed412d86c585bcca7195e2d85ba96562dc5b09151c1b538b62de6172abb16dbdd48eea4c2cb316c2cf42ea6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76b386f4833d416ea1f75058c8f704161e08bb321c8356c130656632f1688034147e0e613036884d2a9670ce504da82cd4116a09d12e99833d414ea1f75058c838647b820b0f0f9d822ecc87209e507728396c1ab609832b319a1342dde09070bfd88034dc6a0caeae99d2f4cec5a0c7513f8914ccc872721ca299c260cb9720b0f2b3191874426a4d5533548308c2de60e6b06f585d34f0860e612d198a5bc53fe372cad19d48cc1ab60d7b0633928f2a46708bb05b385b9cf0660927062d828ec11921f491b7b9afb46e597833859e85d4cefa616ef0572835bc3fc60c1333fa820cc3f7a08dd1e085df4e5476095307338236c167608c935f687d2297a70cf32b315cf4e9d9a2134a9e9c2ae4acc60e1526695f74e15725dd3aa699c94adba74a0126695374e15921fff050f85d7c11be0a5f21698343c16320a11050a832b4ca021f8704238311c18b60d5b0bad85cec12ce0a271970834ec58020e3d1e8f8a6ec119142d38bc482ae4e4a66d5304af5334ee28674d386799f6f2a9a7715328695934e167a0e7b0fd3831e41aa624df06fe9a102a1a70c192fa9829fcdaa60cbeafa9dd54cfaa66b5333a983afaaea70b753da959d4e115a7fe31c045ed4e3eea414138715ad4eacc60cf3070a994f4c6a7172d38a6884d2faa70e9f068f9b54e115a714ca6a9c22b4e2a9755387399654c1d3e0d1f04569dba2b2a7528304ff83854cef9715385cf825fcdb8276530fba823d417fe0cad31a05d94ef4a63dc13b16833cc17fd7a53845d8356c12b60b273b215c94e9e260ce5075a826d413ca0ee535499214c173e097f0bd782ffc2e8a0cf333499d8b290a717533bc987f4ce5c60b7f05b7827bc19e64fc514975de4e97260e9f06d7827fc2e8a0cf3334991b3297270ac90ba99da4c192a0a95074a838a42e5e085f0537833bcd6f2174506798a4bc18720d5b06fd85e14fd260be129b15fa4e576209a3062d8a3fc8b317693ab31833cccef966938fba8f70411763b771f035aa4e18020a1f0baf82f7c1b0249010457825bc15de083f0bea830e419e60d432f76980b498fa173b045d8386418b60d5b1ad887e9c144a0d52a789c3004167a791305fa85fd4143e175f05ef92404168a6d133e8983854107d7d13841f833ccc0596d139ee085cec18b61f87041f832b4585d7913be0982e7c12fe17af0ba29b84c8fc66a1307399b704ec596e13999b8256c1ab608bb05b38f704f4272c012d09c32b455ed6a13a3f19ff8413066dc13b168d35c72fd7c13869e82d4ca1c652e336f185d0c3e860a7f06d785d14168a0c1931f183afc115a0b633ff1c286c163616f3060582bcc3f16098b217451f8e16ea3dc1045d8356c12b60b2717ff8a5fac7c70e7304ff838547c0e5eecb6f1c2b242ea65ee3064e82a741d5e72e33f7182dfc19e60d43070a830f475c2397ebf71c32b4563d5ee3ad71833d416ea1f751ee0822ec1ab6200d38a156b8e95c653e12b3152b8e19e64642b971c5d141d5d52e3999b8216c12b60c5b06ad8209c16ce0cad38719e38c58027d80bc71c2b242ea60c9d054e94de2e1c70cf5124f5438e159217530454832541d2a0e9f0b9785d1496c60e6105a28217c1c2a496d042f52d8e168a0c1929b1c347c115a76e93ef4903e410be0cf3070a880341ab60dfb061185e44834a4c9905b189c4412460af3042285bcc10a23d6aa731de98c3fda56638bff820fc1bfe7142bd31dee8c1bd20b750fba8f70411760cbb06ad85d6c12b60b2737d1833542ffe083f06ff822fce2860c1d199b821fc63726c8516ed87ed41b2a1f6eb7d1c5ffc107e0dff045f821bc666e297ebdd1d008c8786176d0704830648a4662a333a69b2143f6a55a304d5955641b5555a3b4619668c1b163e9127515668e12920e490bb089c4412c217f31b5487fcc6c8a0cab114353a8e16a60d8b0bc585bcc17e6172b0435833143f6a0da510838d642c5470ed5056a9528c1b1616f304d587c6cb14554a38400825241c920d4139825628e1a7a1fff06c582e2c2f1616f304f982fcc15e61f8b0b9587bac13d60deb04cd82a2c198a3d091388981b4af424c5d06ae9548c180676b9063e829f48501552384009cc047a89452384008332416a6097107248362c1716178b0b79827cc17e61f8b05a58332c13560deb0f8d8352c1d560a6b0b758266c10d63d0926e09408c1a6a0ed5056a9630c3ea617c9290082e7413c65fc10436823041c19502386649430c16a54023866a83064af8643c327e1c25c41b2a74f8abe1d570c8786176d07049cb0c4e220af30b798362cc7873769318250f0e2ffe083f06ff822fc10fe0c1d23215570e3e36089b064d85bcc13e60bf306c5836ac1be608ab066285ffc107e0dff045f9190c183a7ac30704821faf587080107248d9141ce22f88b961cee2412920d8b05c585e2c2de609f305f985cac135616eb04359dd0c3f6958c384b894a22d1870d3d070185c4c2f4950c38fda8ac0451f20b950fa998964df8217c8bba1c34f416a6304906628d8641c0633610738832f4420e0a0d053e8e57c3ea55d438672827941dca1f6f0bf7915e4afa9454399989d7d419360bf306f989c42e28746430fba8f70411760d5b04ad82c9c117e7643999b8bffc195a5182a321c22fc168a52832fc183394136a0bbf151a9410c195a2c8f3621cabdcfb020d5b042382c9c5ffe6e00bc21c34f4c602293705b1839f476415043873082844e3427ed906c757e0e97060e61199b87d6c11b6172717ff82efc115a638338d052e0effc22a3504c198e0ecb060e610656887dc14220d8f05df83064cc9965839d0b82efc83060cad3ec08356c12b65183860095c0c167941838ba2821bce29a0d8f2394832d479a21f8b062585bcc17e60c2b050d85fac8e915283873987cd4156a0db50bda8ccc44b521f1b064d83a6c2de60bf306058252c13960c2b050d837cc2fd60e4b3881837fc2ffe2a353d8155c0e1af60847059390802f6077fe906c782c64ba064a0137ba85d1410de432105df5740e19923d0905df928047fae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x801066494e6c11620cb105588279cec5a29cf0ff2830542fae1f37059b8312469760ea4a9cddc26c9005639b84cb94f843fbd7d9b8400834f416ea0b192b4d9c66c3dea0df504cb87f7c121e0ce12bd65c66eed363f0f06ad9c38c122209e705f38e4eca7f9769b85eb9cc6aad3774d305eb9ed4a8d370c01056487cc413620bb10f73828dc176e17f72ab582dd416323f0f0feb8356c4e220b672575919341ced689b8fba835d4a135709ba7668215aa1370ab92d8d9bc6c146e7dbd06975bc6e8e361f310f739acacaaf27fe8a38ddf6f417ae4b1aad8dc2edcfb7a1fdea58ddf6f4e6372a3506eb82fdcf605431b8fff8255c1aae0b770bbb8273c3ebe0aff06a183854753e0ab929359142c1ab608bb330d85d14135e08ad061185e44e29a6572b30dc7ffc436a61eb0447822b4ffd14a1bac358351418020ac90fff9e06c1702172906ab9d06ec8360e1505eb5906e157274d305eb5e06e3ffe5c6b3b7582ddc2eee09cf064f87d7c1572526b06ad822ec11f60dfb05b39bbac426635f71d4f8350c436a362d30f58223c13a208ad060c9d52c3ffe08ad38a68306481f24ccb046a97c2cfb160d950bb7587aee29208c90fa4925448aa16eeb8fff8385415fd76eb8564969ac3e620d29051b82edcb9d60a76a575d0c2c3e1a353b146b8349c1cb60ec6ae75d35ac1bd20cf5053a82dd4163217190feb903e4115a4ecd3ef485fdc1306200d06ad823ec1bf60b673db590c2c1cee7b1933265edae166a08b5077296534116e0d370bbc8308c834a0c3906bc98f529ad717f70679955ae1c2a0b3d1f878ba641ab60a2705b38cb841c7a0d431818825341a9a3ce90fd3829e41cf20c5b054182ff461bd5a6bb13595d4cfe5217753621549ae12b675aab135c32dc149e0c1f2f05571ae3ffe1ee70f8b8255caea63c8f2235dd8b41c2a0dd6ac35c39143eea08f5063a839d41aea1fff055c85d14f75663ab0f988279c196e6c4305bb5eeae3ffe09110f7387c5c12ae693d06eb58eae3ffe65ab040b828dc149e6c4304e75d6ae108e0b272905596ae10020d3d0fff9baac3dea09f504cb82edc183e1f5f072f822b4c4f16eabbd55834dc14ee08ad3455830649aa57aaba5558215cbc163a9ea555c22b4d1566cab0bc483064ee165b2b3ee95b2ae159217530fff82a54192e0c9f061482b4cafe568ab856485d4c3ffe6b2b3b9582a54192e0c9f061482b4ccfe5772b8fff9ecac1aae68b5057f5ecaedba65b2bbede82f5ad6570ac90fff834a42eee4cd9112c85fdafa571fff0b969d4ac195a1776ba95d50ac168a1fff3f15832b4113d592b845d832ec92570d5b0bad82c9c63722fff16ed5f8ae3ffe4e2b0656823fa9c571fff3315832b4139d662bba158375c3ffe722b065687d7a945709793dba5c8ae3ffe422b065685dfa84571fff3615832b416ed6c2b8fff9782c15fd742b8fff910aaa8571fff3815910ae195a0d56bc15c308c2f224d55273c9bbb2e0570ac90ba987ffcc7960d15044a83254152a1f17065b8293c183e0c9f074f82e7c18520ad305a295fcac7970cad0fff85dfc11fe095705bb8273c113e1f5f070a82ab4168a658b06f4833d414ea1f7527659ffa4111e452d38a453b2e3ffe66cb276682afacd971fff06a1914b46c5a200d38a48356c111e08fb06fd82d9cea964d4b055f5332e18021fff04d797d041aa609532da585dbcff160927062d839ec1cf20a79061c828e41bde0a4105ac835e4f9d20d952e0256d2e2ea667f50ff18249c10660c5b0449839ec1cf24d59053c5352eec9640f8baa5c7ffc166a08b5077282794b29a0def0bb7826bc187259e532698354c12a60c5b04938a8eaec970c010fff9c534135e5f4106a98254c8f160a41362585dbccfea1f593b5a8249ad8971fff2445834d4ff160927062d839ec1cf20a7905ac830e41af20def3e7497012ff171fff151d8fb1c1bde17bf2bc5c3824103a4522a3c5c2cf419a20a39053c831141cf60da30f818316c92597d8b92d487ed42f5616f3057987e2c85d1658b8fff9a2d418326f0b3ff48ea7c9d9a40f904c1914b4cd1635f705b38356c52be714d04d759a2e3ffe37f510068356c11f60dfb05b39322ce6160af5046a97c2c9116176ea645c7ffc166a08b504f2965342ede09af2f8594cb291170d9512d487ed42f5616f30579993a2be177b0b0ba95bc2e3ffe0abf3b85c7ffcedd2174526a9826baf617776506a98254c3fc625d2b985c265410ea5c853c7c50c2e3e1a094d0fc38311c18b6175b04938299c7d8d450b842d8256c3eb60c5b06ad8236c3f0e1fa705b385c9cdef15e0ba205838fc98160cad3c718209c144e0c5b06ad8216c124e08472905cbffca3060d4d06ba941041a1a357aa605c32fc9d9a0a112ee987c3a88170ac90ba9905cc112a0c95054a830a415a6091f2bf9822b41a3d6ff386e38209c14ba093cabf9c2ae4cfe7085f067983854e3e609b506da822d49be65f5318f7927cc184617912eb9537ce2e5e17453cf982c64e4a60e0ebcf9c8d7c6c9e725321bc527cebea64e72b8f9dfecca6da0e0f068f82c646c9e172f0bc88308ccae60cad1f878356c178e0a27049e83a7414ba5d11053783654bae66f7328799e3cc8ee60df3253a960f2f1e70d3d132c839f4764223ef05b1543ce2e6a66a90b7987e2c3e364dc8b7b9c37ac2fd616f305f99c9d4f5514773a9b98f344b6e71f8b0b79830ac14364748a9b9c7ed4c8e61fab133891d22bae77eb5192b99a8488223cd13239595ce10021f35055a85ed445ae25a93bc682d04ae420e30a0b9d4a0ca7a6172d065697eca9ce70d3d26aa8308ccd5217910b7982bcc1cd60deb0ba69e10cc8e60b6323a48ec841c560e7d0605823ac7a6d647384008386c163609f30605828ac13161ff9071882d046f097fb3aa6993c4abf6773d32a599daccc82208bf070a940b44fe26353058791874e43a0983375991ca4b07a0e61135c8ce6410b6095b0fad8a7fc18b60d5b046d85bbc3f4e0b670b938335412a6443d12d45bace196a63eca759c260c9cc5) (ReplayFast.packedGroup 6 0xd970bdb85f7cf18d43a786bf9031afb4f1fff32d385bd41b2e17b732a38237acb4f1fff2b93833fc2eee1f5f063f82bfcb6f20e153edd87fb4123a17bf33a69b214c50e5ca7138882bcc2de60d8b315383354f60e63c2b153d171c1a7a0e032fe35729e64be2a9f06c585e2c2de60bf305a587c6c15166e912453c332416a678850fda87e5410aa17c90fa982024600d7727866a8e9a2ae4f7b2705db9b54c14ed7b27859e85d4cfa4e0ce305718274c13ae68470bff5f49e9a4e0e5705af9a61a9a4f69273c939149ca58e7a26a293df31c17ad792784cb8307c8c4d69278f9a82ad41cc6333112d49ffa41d361fdf060582c741c966bdb0730928d28c4f42c73d13c34f4c6f65e0b055c93acc3fda0c1d043f98a1cd90a45c707019dae418fa0a7d2fe3882ecef8e178b04828341417e61fb50545823e418615fc784b089c4455520838bbe3c332441760d8b05c585e2c2de609f305f98332c1256099b0545820e414a261790498830c418c63f61134f5171efd8e27110f79827cc1a56583d063185f44a90e0d84bf63c332441760d8b0bc585bcc17e6092b05458886418c6788506c2944843f6952c7860f98dec10bd42c78fef9f31e1c2a5cc7858e9f6ead98f1f7f04df9d31e115a44faaa63c5c74d7b674fb175d5e31e9ba6171d06875a31e3ffe0abf045695eeaa18f08f52f038b002818f1fff06bb9b5ec18fd6f47b1bd8217cfd0d77478fff972b2ae8f0b1d069759d1e19ca0de53a695ed1e3eea592b1ee05ad1e11ea79791afb5cd1e2faa532ca9a3c2cf419e60b1d26a382ef4c08e2214a6a3dd61cc6f57547850887f5aaa8f0ab934a35951e2fbe4d86a2a3c7ffca30e091504475a51e3ffe4a470f98830dc196e0db704bb82ddc11ee1ef70fdb82fdc1c2a0b1d3a699691e18ee172d257d5291e167a17530fff919f4b20e7f8705de8338c15c60ed304e9837dc19fe17ff06a19a11e1c2a0cf3058e8294cc08f6bdb3ebc87e9aff0f0b3d0ba987ffc870e09bd05e982bdc3efe0dff067982c74f8066387207c826fac70f757b1d1750e1e3ffe4b072ac38237c9b0f083f3ac3c2c749ba55587ab4392804d30e5e87042f9461ad30f1fff063f98dec16fd51878fff97a1c15fe7e8791479598abd0f1fff3edd90eec163a088eab43d03e4e90e0bbea343c2b242ea62bb90419835e42eaa66cd065458a1e3f160c4b0b7982fcc1b160df331825d21ed60e51f8aa43c27541baa5b04a243cccdce10e0b5b076285d6c3ff5708785f08ccdc14b60e5b041d8241c8ef20d64a783d9c1c1a6a0dd5260359c1e199245070fda5ec1e1c120cd528035ac1e163a7fb2a583c300415921fff062082ca42eee17f7058e9af6c14221fd7207c829da8a0f30f928035e41e9ba65e0aac83c7ffc127e0a5f059f838fc10ee1f3f2d035f81e11ae45faaf03c2d9c92561766a703c297c167e0e3f0fa782e5c168a5a07a20587fb41c3e0d450fdb834fc172e65fb22a1903e4187d4c0785a98362c171616f304f987e2c2e561f1b075589bdc4af1500785a98279412e26cf90fda839242f2a0b9506c585bcc3e361f53066487e2c16965a24b9fdc22ec144e3dc1051e50fee1802095b05938c1fc148220c1049c99e62cbf73cb1045f517ee18020ac90fff85e043f0209110b948279c112e0d570fab83b5c13ae46fb2b7dc5e5c163a0bd6a37dc2d14d5f6172d3a0d5abee89f60856a57ddaf6cb9f6178905fb9e7b4f9f70cad3e6d573ee2fae0b1920109d3ee12b60d5b05b39e84a89f70ac93d3d9fdec16520af7043b903e43fae171d323d5fdee2ea65e7b3dbd82f4c11ae0b3f058e903e4eaf57b7ba5bd85e5c81f2697aa5bdd0dec1afe0e3f31bdc2c74bc15437baebd9c6ecf5755d7ba07c8f2c2daf71f0f0b8e9782aeaf75cbb323d82a3c163271bb2cbdc32b48375697b856487ca411ae09d705f385c74e3765adaaf3dc2f5c1bfe0b7f0bff8217c82e640f911475e9ee1b6a17b53e3d85fdc17ae4fbb0ff69150c451d7c7b8564911ec16520af7043b82c74c8f771bb35ed511ee90f6179727dd9dba47961487b856482c749f761f29046b8275cd7b60e1529b653eeeb97642bb294155eee3ffe0b7706e78237c15fe65bb0bda9dba43ffe5dbb044750eee113a7dbba9b69af6abb771fff38d0824fc1cc2089d355d596ee3ffe2765207c8223c113a6abb38ddc3984e34151bbaf9a8356cffa941bb859e85d4cf57608c3066182b0c1d860cd32a5d82cfaf5775e0b35ed87cfad5771fff0fbf833fc18fe5adb049f50aee1cfe0d7f2f05572ee3ffe0c9f04cf85e7cc4d554bba766822b4b1760e152b31562eec1760a8f060c903e4a1777de9364c582ee2f124a3b399d832d479a21f8b06259fad42de60bf306158286c2fd647493b265ccee1bfe0cf306a19f8ec184617912c749e0ac2de60af30fc5839ac1bd61f1b0ba6944ec1c0a6b6ca89dc2ebcafb6403b26545f8ee6bf23595207488b642e7608bb062d8356c14761f871c3d9bfca947708f50ba29f00c175e5769061185e449aaa6f7306ff8350c8fb658e90b7982bcc3f160e6b0ba695f6c8452403bbc21822d4de52647307188edc48e9157dbad009bca47aa547db865a8f344b6e65d72b5edc2cf42ea61fff2d6d8238c19c60ae306e982b5c13ae1ef706fb828bc1b3e0ddf0b7f833fc168a0cad276d833d416ea249f06ad8319c44294edb8bff83854e1d2098f060c923a4ca315adb8fff9f4acb9b60d15044b82adca1b6089ebe6dc3854e9a55cdb8fff9136c1dae09f705cf9436c11fd44db8fff9036c3eae0cf7074f85dfca1b73c8f35ac949aa81b71fff250d839cc3e6a0ab506da82ed42f6a333112d487c6c11360c9b074d85bcc13e60bf306058362c129609cb061582aac14360dab06f985fac1c967e5b0f8b8325c1d6e626b064f5f96e10020d3d218d9a26c8d36625b044c83264102e0d2f371687fdcc8b60ce104dc5896efb36445b3a2d9516c3fbe0e152d8d5d16e1222446aaa2dd216cc8b70e153ede5116ec7363d0934bc9416c90b70bd705fb9598aa0b7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7fe935ed83984fdb20a76af27d693c14ae0977056782d7c2ebe0a7f04bf9479ab49f7c4f0bf3820dc149e0d4f05e7830bcca2d7c4f869e9413c117a0cd70b7b82f7c2e7e0bff058e9af6c15720a112ee983a3aa09f08013f47824043e2e0e9705ab9bc5c172e598f06eb833cc163a6bdb0730838541422333734ac8379c53fe0c571ab083064162e081d054583b941c12474cacc7c5cb41cc60dd7067982c7494360e1536d65fa3e1a7a628f0f9e87ddc1d3e0edf35478323c163254c7069f5aa3e2f120d3f04ff82c74fba5628fb647832dc143e52c7048f5b23ef11e0db70fdb82ae417ee0b1d3e7d5e23e911e16f526c38297a911f649704c19795c18be440b0ff69f95c2f12570f070a822faae1f0ab937fb837a414ea09750fba85c647b820e191ea887cec11765b79072d8356c120e17fb0593822fc143a0a3f3a07834d4166a628736429183c19aa16ef31538c1fce2ae20bb2783835ba8c1f0caf1cbf9b8d41cc216ef105d8362c171616f304f982f2c3e360a2b25155d03ee01e16ef07728382485ee452338fb981b4187d700f983f9c55cdc6a0d6f065782794f5ad6ff7bbfb85ed4b6f177f7845f833cc143a0a3f206b991dc2dde0e09397b913dc11aa0c192c7b82d4c1b8a6af7286b9c7dc417666f706c582c4c2de61f1b1ac85c7de4e2209610f7985fcc13e61ff30565836ac19562da91fc459bde41762cff06c5938b419896af7b1439b214d9ed72f793f883354183242f7b1439b214f60e6cf79bb498c144e220d8b3c6b8b06289ef0c19347b963dee9ce0d6eb47bc37141992628736429b5dc4e220961057987bcc2fe616f304f987fcc1b160acb06d5832ac1c920cc5063885f2415aa249931e18b6a2daef20bb06c582e2c2de609f305a58332c1796172b04d587c6c14560cc53b93832bc12f25c7706ad8256c2ff60a072b888271494ee6a77869a9edd294ef0c010fda8c124132a2da935968a762b8ef08bb047d837ec1d0e0b672996591de167a1753065297b5ce16e0c193b5b83714db6e307f3bb28356c1d0e0b67057a8255410660a9305298304c184a0e25073c839ec18b60e0704938cf7ced996db793f898a1cd90a62a7192f8977c41767d3706c585e2c3f6a16f305f987e5416961f1b05459229c77e176b786b7825c4916e4ab713f898a1cd90a62a6a55bd8a1cd90a62a71388832bc15e60c390b79829e41b160e7b07248316c17e20bfb0703994d2916f325f241b5c2de1cc2325f12ef920dc1ade7d37060c882ec1b16178b321b85bcc17e61f8b05a587c6c1516086b0fda9229cc6917d37866482d4c1a6a1735105d8362c1716178b0b79827cc17e61f8b0f8d8352c11960a2b04cd821acc86e0dd504ea87d4c2f920c712fe0820041a7a08232ac08fd842e020a7d05049dae449fe0e03050185c1413416437865789fc418722e3728dd99162906f08010664834f416a609713f6b834d42e6a20bb2f008362c171616f304f987e2c2e561eeb06a583aac78f25289321a87f14ed7209e306018280c3ea60bd504d985f2411da1f6d050482eb42e021f4105d45fb5e18327a00af6bc235418ea17d5041a832bc95ae0d6f3d6bc3064c50e6c85338352b5e2ea60dc53e6b95d5c91ae307ebe6bc398464be0c19202a98a1cd90a630506c59e35e2de60b4b0f8d9229a91af0d5b0ff18c2c2a1af0c19364287ed281af09b504f283b941ade6d570b775dd5e51fe1fb8ababc2cf4eeca0a5305328264c10ca0e65053c839ec18b60e07049389f44747d6d57856485d4c13a24957065789fc45c6e0c390bea96ad292af4d53061f5c55e167a505921fd834e4e8b17e579e588aa3abcaf6297220598dec3fda0c1d0b8e9879cdd2e0c1914ed96de484ae0ce527599258284af64570fba85f74c5ce0bdd06ee8eddce7f56457b82b9615c546a5d42ac2bcc8449aa60bbea42bc5d14e68d7057856493acc2fde4d2704378c844187217d520bc8356c117608fb06fd83a1c168e0b67057a9c65c2f1a1f8d05f08ccdc14b60b5b072d85d6c107609070ffd91a1c5bbe50b527805c65e1592468730fc8368c1af26f0106225ba5e1ce61775047a8b00416ce0d5b04ad8306482f2333714bf9431cd6cd629798838a2dcd7b6333704ad8356c11763dc12d095925e10020d3d378b87bd413ea0c5f0fef833cc163a36d9070a99a4c51ed6f17860087ffc9bce7317062087cc43dce0a370bbb9d31c14ed73178fff9785c2fce083705278353c159e09cf0be7828bcca2f174f2ba39af6c1a5e0cf3050887fdc1c2a33372e639ecb4e8695e17859e87ffc8c2e09bd0bab823dcd98d46178fff9a85c12ae68c6b50bd085c14ae09770baf835fca3cd4217866495f9c13920cb706db87bdc17ee0cf32c0b82c743f6d58178fdb9af6c1cc25a47371685f5cce8e6f4d06c585bcc3e3633312aa355f9ee7ce69793df351f9e10be5662bdf3c2cf4f20e0bbd3a63836fae7cf43e7056b8a25c9c0d43e7ac8382c74107e74c705df5379e18020ac905c087ca4102e7e06bcf3c5d4c17a617d30bab823dca50551e7b4c3838fac3cf486731335079e3ffe6bdb0ff691b9c1a2a1f17065b94b1c193d46e78fff9ab9c4d8a0b76b573c7ffcc5ce089f058e87e7ac5cf1fff38738255c3ebe088f22a19939ae9cf7b072bc55539e4c6a684cb273c7ffc157e68c70456942ead1cf1fff3ed3826bae1cf7b471ee091f8c163a0c1d045d8356c82f25b6706eb9ed9c3fbe4542bdb3c7f7cfacd5b6786f39899ad6cf56b53eb38315c142e091727e182c5afacf17ef043f87dbcf60e086ebab3c5d4c3ffe41672d3382f4c2fa61757047b82a7c3efe0b1933335059e2ea61fff076982b5c3dee0d9f3133833facccf171d04df94a0cb2f55a67a9338295c12ee1f1f20635499e92926bdab133d519c2e3a746723d39af6c16be43a6ba33c5bd4e74d546784c787c3c1a1e090f05f387f5cde8d4867a1bc8ca7cea8e4ba733d395e9cee8e73a726a39031cfd0d57a785088243acf4f0a11054751e9e15921f2905f385c74d7b54ba785088263ae74f) (ReplayFast.packedGroup 5 0x9fb0483822ec11f60b670ffd8d7dcffde09af240f98a1c553e0d8b0b7987c6cd83e0af5046a85f54146a0def041983824af1666f706199e702d83f1fff043a971dc2ede0ec52bc5837bc187276cd23435207e3ffe09e5077285dbc90ae0deebff7c7ffc1c0a6fefb47382cd4116a09e507729539a8fdf1fff3477977bc1c0a68e7059a822d413ca0ee5131a97b92bbdf0ac90ba987ffc135e295f06ad822ec11f60e8705b396bbc13ca0ee50bb7837bc5c6e17d506bc82bd41caa09550654820cc15266a84ad77dcbbc15ea09952e425cbbe2ea61fff046a85f54146a0def041983824af1671f70bb799bdceeca1fe3385a5a3be6bee6b4705b39781c1ab656b52b889a39abedf0d4539f49793a9edf1fff0fbf82cfc163a0dfea3b7c2cf480de656f04de836f4168608d7057b82b7c3dfe7daf054782d14167e67a73ab3595bef2de0ecf2d575e5be92de596f85a7838bcf25d496f8600939bc18820bb704fb9f6bc10ee754735ed539be3ffe726f047f87d7c11be1fff355d824fcfb5e7746b937d11bcc0de0b3d33d782ef411c616ff05a287cfcf5767daf25d3511be3eae0ed7283782d142f1261e70bcb541be8f5e0be6b037c377ccf5d406f8fff824443dce1fe704ab85d5c15ae67af85a29793a8f5f1fff3ed78265c176e0b4f05af87d7c15be0ddf39575f6beb95e0ce53c97956bc1c2a17f6aad7c2b24b35e1f290fab9f2bab35f17530fff91abc16860bd30be987dfc168a6f1729418260c1c2a0be5273182fba8d5f52af355796abe168a6cceb557dcabc2dfe7caeb957c2d14fd1d52af8fff85dfc18fe7caf870a954bab95f0d450fff9e4bcb15e68af05a187d5c19ee6e2eac57c39fcd99d68af8fff982bc2eee6f2f0bfb582be3ffe4f2f0fbf837fcde5f0cf32c9753cbe2ea61fff2a97964bc19e61f7305b9833fc1aae0c9f046f820cc16ce0d5b04ad87ffcd5763337049f554be3ffe0aff05eb91f9af25f1fcf233e564be985e172d2abc944bae25f37df337b544be3ffe7c033667958bc3eae6e2f876f85bfcd51e177eab17c300415921fff311787e042e520d5704eb99d1c969d622f8fff9b0bc19fe08df31675b0be9e9e5e4ea617c2cf42ea61fff3967826f4168608c3066182b0c1d860bd30be98235c15ee0ebd066987dfcf3ce6f1704c183064167e73cf06f2942ec137d73cfa2f6832b4dd9e6acf07308ccdc1822085b062d8361c3f0e08270fd3824f41c7a0d5304a997b3c19da084d073682c32bd9f4acf0fdf5bb3e18021f7538718356c12b60d7b04238ccdcec216acfac5d826fa959f664d04df5cb3ed99e0c19226758b3e3ffe093f3edd83b94fa9d6ccf8fff8395c1aee0c7f06bf9793a899f1fff28678365c2f6e08df0bef9413aa19f1fff3ba78275c1bee16ff067f93d3ea68e1f3ebba7c7ffcd29e534f25a79fa3c2efe7dbb049f52d3e3eae7dbb0bcb54d3e1bca0ee532a79f53e3ffe0d57064f9aaec1bde6515049f5953e1592504f0b949f3ec2f2d694f867b821dcde2e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe7f2d575297e3ffe7c5f046f8277c2fbe67aebe2fc7ffc9ede545f047199ebc11fd545f8fff97dbc2efe0cff04ab8327c3ebe1fff055c824fcddd66d9f072285d14de2e09af04c198e7c136a0db50fff82bfc113a088f26a982afac73f1fff057f9151c183265a6b6cfc7ffc15fe1fff048e8350c113a17bf044782744168a0c19378b96de4b63e0a7520f38398417c23337042d8296c18b60e5b073d820ec120e4779214f9bfbc135d429f8fff83814813e0def07729b214c50e2a9f06c582e2c2de609f305e587c6c14560979378f5027e18722d893bab9121ade3f1fff06f783824af166a7705a99c4bca1ad5b1f85a985d4c3ffe47ef07308ccdc10b60a5b04ad82d6c18b60e5b06ad85d6c190e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x60df0f8c8205c146e0c4f04e785f3c145e67aeb06fc33243ffe7b5f0f988372413ce0c3705bb823dc3dee67aebdafc332416a61fff28af834542e2a1f15044b82adc1c9e081f0f8f8227c153e0d9f070f87e7c163a0cf3070a9d3d4d7b5515fa3b787fb4bcbe1fe72cb75797e3ffe765f2b7d8355aecbf1fff2d2f85ddc10ee0b1d0bfb5697e94be) (ReplayFast.packedGroup 0 0x3ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b102 : f 102 = false) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 72, 85, 90, 113, 120, 169, 193, 204, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 204 ||| 2 ^ 207).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h65, h72, h85, h90, h113, h120, h169, h193, h204, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b36 b42 b45 b56 b60 b84 b96 b102 b103


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
