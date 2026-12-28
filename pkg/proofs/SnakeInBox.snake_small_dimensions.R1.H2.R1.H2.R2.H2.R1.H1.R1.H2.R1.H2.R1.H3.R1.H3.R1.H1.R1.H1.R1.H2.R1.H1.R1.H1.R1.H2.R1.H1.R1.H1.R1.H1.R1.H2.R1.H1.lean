import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(35,false,true),(53,true,true),(44,true,false),(31,true,true),(55,true,true),(7,true,true),(7,false,false),(37,true,true),(41,false,true),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,false,false),(53,true,true),(44,true,false),(31,true,true),(55,true,true),(7,true,true),(7,false,false),(37,true,true),(41,false,true),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 83022725570691) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 95118293049477)))) (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938911367) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47832447049751))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48929945346069))) (.fork (leaf 31337759301641) (.fork (leaf 48929945346057) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507017)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1946378251)) (.fork (leaf 2080595987) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))))) (.fork (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88521223397517) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 122606352326811)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 125736550106432867944038544))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 24741763391493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59927477723179))) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 95119232770189) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64324987412501))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995749) (.fork (leaf 134702859460787) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 105015642841255) (.fork (leaf 135802505322663) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 56630687948871)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 1646665))))) (.fork (.fork (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 119311039013001))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 100344237589254090412032012)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 1695823) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 131405666967751) (.fork (leaf 131406606491847) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 123709085573321)))))) (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 134704470319253) (leaf 134705007206597)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (.fork (leaf 65427317923927) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860602721072089448598))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882073)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 119311441764505) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))))) (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 1826911) (leaf 69825364418639)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374))) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (leaf 140202699579599) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 141302345490653) (.fork (leaf 141302345474265) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))))) (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 64328209031205))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 65427854876743) (leaf 65427854876711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))))) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 1957999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (leaf 70926084153425)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980598971))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019261)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985951) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4210959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4210975) (leaf 4227365))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4211019) (leaf 4292939)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (.fork (leaf 4211027) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4276569))) (.fork (leaf 4342105) (.fork (leaf 4211039) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4211047)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4211055) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4489631)) (.fork (leaf 4489633) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4407763))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4407775))) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4489711) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 1794059))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 15771992108) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 15772008494) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 13087703092)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12550848566) (.fork (leaf 117659958689846) (leaf 14698332214))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 14362001467) (leaf 1794107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555)))))) (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16644923512)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 97) (.fork (leaf 469803011) (leaf 1275109379)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 37934023614467) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 108311358775427) (leaf 39033669476355)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 8247209713667) (leaf 41233498071043))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269272494218) (leaf 9346855575561))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840614172431630340) (leaf 117110136348821))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546408279781031942) (leaf 100615985488007)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 18143619751945))) (.fork (leaf 48932092846101) (.fork (leaf 84628054144109948558278664) (leaf 84122774184073))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 2080612379)) (.fork (leaf 3959660571) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 52229017165851))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 88255274414894044227608610) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125905692565637) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 31338833174565) (.fork (leaf 89464347790445215167578120) (leaf 59926403964941))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 61027123585063) (leaf 61027123585039)))))) (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 33538661834789)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 99517816152213) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 100617327796375) (leaf 135802505322647))) (.fork (leaf 35737953558569) (.fork (leaf 35737953542185) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 68723839311917) (.fork (leaf 134200063987519584241811612) (leaf 96114251522628260181950494))) (.fork (leaf 4362575929) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 125908377182341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950))) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 57730333810761))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 59929625468997) (leaf 59928551661581))) (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 61028197523471)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 114912858267791) (leaf 131406606508239)))) (.fork (.fork (leaf 131405666967695) (.fork (leaf 62127843434569) (leaf 121510330785989))) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 103367511432038939215052822))) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653068499) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 66526426767385) (leaf 103972048137830297584173080))) (.fork (leaf 103972048137830297449857048) (.fork (leaf 123709622509781) (leaf 136904298930391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 105181121531399715726983196)) (.fork (leaf 123709890863261) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 123710025212113) (.fork (leaf 123710025179297) (leaf 145080544100153216969867424))) (.fork (leaf 7718363235) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 55531981545509) (leaf 128108474425509)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 65427989127267) (leaf 61029808365607))) (.fork (leaf 131407277777123) (.fork (leaf 131407143526599) (leaf 66528037642313)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 61030211084387)) (.fork (leaf 148707174052606756504830124) (.fork (leaf 62129856700463) (leaf 140203773452463)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 70926084186217))) (.fork (leaf 139104664461493) (.fork (leaf 140204310323415) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 140204310192311) (.fork (leaf 151729341059218685667492022) (leaf 136905775456473))) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 69827243728991))) (.fork (leaf 69827243663423) (.fork (leaf 4227333) (leaf 4243717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4210967)) (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4243741)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4243749) (leaf 4358441))) (.fork (leaf 4276535) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4276563))) (.fork (leaf 4325715) (.fork (leaf 4243805) (leaf 4260191)))))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4211063)) (.fork (leaf 4325753) (.fork (leaf 4260223) (leaf 4473225)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4456863) (leaf 4473253))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473299))) (.fork (leaf 4424149) (.fork (leaf 4440549) (leaf 4473321)))) (.fork (.fork (leaf 4456959) (.fork (leaf 11543085067) (leaf 12080021515))) (.fork (leaf 12214255627) (.fork (leaf 548875) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 14362001419)) (.fork (leaf 548883) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 109961363914776))) (.fork (leaf 10201423896) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 109962706092076)) (.fork (leaf 117659287601196) (.fork (leaf 11543601196) (leaf 100067235512366)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 11677491246) (leaf 109962840309806))) (.fork (leaf 117659421818926) (.fork (leaf 12080078900) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 117659824472116)) (.fork (leaf 12080472116) (.fork (leaf 12214296630) (leaf 12214362166)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 12214689846) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 14362001475) (.fork (leaf 942147) (leaf 117661166649416))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 14362173526) (leaf 16643981419))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x10b020b4005a1fcc0fcd81f306f34179a03cc1dcdc1b980b9a19cd04e600e6c3d981d9a06cc1acde0acc02cd0e6683330133608cc00cd0fa607a6e074c1b4d05a680d3075360d4c054d04a600a6f8793039340c9a1a4c0a4d8093071341898089b8213001343f1a0f8c078d86e302e3407183b1bc1b180b1a098d00c60f46c1d180d1a1a8c0a8dc0518391a0c8d02460446c01183e1a0f0c070df86c302c34061a1d0c0d0d814302434021a1e0c0e0dc0c18341a0a0d01060e06c1818081a080c000de1ff40ff503fa86fd02fd603f41df506fa02fae19f409f500fa87bd03bd606f41af5057a017af873d033d409ea08f400f587dd03dd40ee836eb82dd00dd43aea0d740575825d005d43ce81cebc0ce834ea0a75013a0e3ac18e808ea08740075c3f681f6a07b50dda05dac07683b6a0db405b5fc3368136a01b50f5a075ac0d68356a0ab5015a0e5ae0cb404b5045a802d07cd60f3407350d9a059af019a0e9a834d40a68126b009a0f1a838d018d70d1a051a808d43868186b021a041a800d07f57c1fa80faa1bd505ea01eac3ba81baa05d419d5c13a803aa1ed5076a036ac35a815aa02d41cd5e0cd404d5046a803507d560f5407550daa05aae03541d5506aa81550255601541e55072a032afc34a814aa02550e2a062ac08a810aa00550fca07cae07941b9505ca80e5076560d9405950cca04caf00ca0f4a83a540d28352b054a014a872503257024a044a802543e281e2b038a0d8a82c500c57c3a281a2a0515048a008ac3c281c2a06141a15c1428042a1c15060a020ac1028002a1fe40fe5e07e41be505f280f9077960de405e50cf204f2e01e41ee5077281b906b960ae402e50e720672ff02720472803943ec81ecb03b20db282d9406c83acb83590159412ca01641e6583990199434c814cbc04c838ca0c6502320432c00c83f4a0fa407a5c3748174a03a50ed206d2c0b48334a09a401a5f0f52075281a943548154b01520e528329012970452005287c941e480e4b0d92059280c907497834901494124a01241e258389018943448144b808907094184a04240825800907f141f880f8bf0de205e280f143b881b8b02e20ce28271403883d8b83b101b14358a0ac402c58731033140988118bc01883e8a0f4503a20da2c1688068a1d440d45c0a88128a01450f220722c0c88348a0a440245f0e220622811141088008b0fc207c281e106e1705c201c2876141b080b0b04c200c287a103a1781a106a14150a02841c858321012141108010b87c103c140e0a1b040b0580c1074141a080a0bf8241004143c0a0e040605868102814040a1c040c05c0808100a00050ffc07fcc0ff037f20bf803f9e1df80df902fc867e027e601f81ef9077c037ce1af80af9017c873e033e604f808f9007c0fbcf83de01de436f20b780379875e035e40af012f3805e079e41cf206781a79829e009e438f018f3c08f010f200790fdc07dcc0f7037720bb803b9c3b701b7205b90cdc04dcc03703d720eb806b9f86ae02ae405721cb80cb9812e022e401721f380f39c0e7036720b39019c0e9cc1a700a7209380139e1e380e39031c868e028e602381c39061c021ce083800390fec83f601f661bd80bd901ec0eecf83760176433b209d801d987b603b640db035b382b600b6439b20cd804d98236003643eb01eb3c0eb036b20b5901ac0eacc1ab00ab209580159c3cb01cb206590d2c052cc04b038b20c580459ff042c002c87e641f300f330dcc05cc80e643b301b33816606664133201981e9983a601a6435301533c053039320c99024c044cc01303e320f180719c3630163203190e8c068cc0a30123201181e19f070c030c86864143004330e0c060c810602067000c0ff483fa40fd037d305f401f4877a037a7817a067a413d201e81ee983ba01ba435d015d380ba073a419d204e808e9803a07da41ed00ed3f0db405b480da43ad01ad302b404b4805a43cd01cd3819a069a414d202681c69831a011a410d000d3c3f501f5207a90dd405d4c07503b520da805a9c3350135201a90f540754c0d5035520aa802a9f0e540654812a4115001530f94079481ca06ca705940194874a41a500a5304940094878a038a7818a068a4145202281c29830a010a41050005387f203f240f921bc80bc980f2077241b900b93f86720272403921ec80ec981b206b24159202c81cc9c1990099208c900640fa4c1e900e921b480b49e03481d4906a481520252601481e4907240324e1a480a4901248712031260448084900240fc4f83e201e2437120b8803898762036240b101313806207a241d1206881a8982a200a2439101913c0910111200890f840784c0e1036120b080309c3a101a12050904840084c3c101c1206081a09f82820082438120c0804098202000243fe20ff007f1c37e017e203f10ef806f8c0be033e209f001f1e1ef00ef1037886bc02bc602f01cf106780278e08f000f10fb883dc01dc61b700b7101b80eb8f835c015c412e201701e71839c019c434e014e3809c071c418e204700871801c07ec41f600f63c3760176203b10ed806d8c0b60336209b001b1c3d601d6206b10d580558c056039620cb004b1fe08b000b10f9883cc01cc61b300b310198874c034c702980498804c43c601c6303180d18828c008c7870c030c408620830003187f403f440fa037a382f400f443ba20dd005d186740274403a03da3e0ed006d10d6882b400b461cd00cd102680468e00d01f5107a881d406d460b5003510ea806a8f02a804a8805443ca01ca303280d288294009470e2806288114410a000a30fc807c881e406e47e0b9003910ec8836401646099001910f4883a401a470d48054880a443920192302480448802407c4783c401c4436220b1003118744034440a2012238044078441c2206101a1182840084438201823e04100811000887f803f8607e01be105f001f0e1de00de102f086780278601e01ee107700370f0d70057080b8439c019c302700470803807d8707b003b086d8416c006c30eb006b0815802587f00b00f30839840cc034c3053001308718418c008c38218001843f420fa007a186e802e8407403b43c1b400b4219a104d000d0c3d401d4206a01aa1c154005421ca106500250c114001421f200f21f03900d9082c8406403a43069002908248004870f100710818843440144301100e108308010878208000843f820fc007c186f002f0407803b83837001704338209c001c187b003b040d803583f0560016087304198009830460006087d041e800e8386d002d0406821d400d4181500250402803c83c1c800c821a4105200120c3880188204400841c00803f020f8103c00dc0c170007021d800d81f02c004c0806043d001d0303400d4082a000a070e40064081204110001030f80078081c006c0782c000c043a020d0005018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x302906984c2a610020889046e87ccc64520a8106f082f84186e0a89051e8d14476a2099b05cd8282418960d4b061582b6c3fb60e3307598278c1a6132299c14888a6100208dd0f9982e043e8632909c14c34fc3e9a23c89814c222418560a2b06258392c165617eb15e4c2e241d2a17d491e4c7ccc5d920e33056d8276c18960d4b05ed8356c7d93314118604bb2611121f331e448ee2476920c4b07158396c15b60c0918a0828cc1d660c3b0465832ac17120bb10bd88adc2769308890f9982cac1b560d6b05ed82e241d660e9505518c50412b60d5b05ad8392c1a96174b06f5824ac3f5609db040d8302414120a330bea85ca466a2084505fc82ce418f20c149dc4c22243e663a89062582f6c1d66099518a08356c16b60d4b0ba5824ac10360a09076485f5275130e2b0fad828241c6217e29e44c25cc3e652c898f998f4244112314104b98edc44011208984448356c2eb60d4b0465824ac10560a090564823427a13088917048c5041cb6175b06258232c1656082b15104b82611121f3310048312c16560bdb05c483acc1d2a34c105b987f2c2faa174b040d480263e660dcb1a608234412e621609df8c200468c20b8099f8c237415ba0edd04ee8377417ba3f3116c8830241412357112788f9441c660adb04ed8312c1a960bdb0ff58ba4269e309850592493c610020d0106d8886c261e30e3b0b9d824ec3e760e670b8b8ad0276e33cd107594adc63e660eb304a985f6c5ae30e4b066d4d5c66f620889046e87ccc1ad222710bb287d942faa1feb06a58276c64e3087d0719489c61002088916c88ca4418120a0905c083704146221b10b9488ec26f6308010444827841bc20d6911d8c35442f960d4b04ed8f9441c6539b1846e821f43f863a3090d8c22246ca20b889758c7bd43f5936b18f9982a8c4942326107594cac61ad6099b125082fe259630c4b072d4d2c615b60ddb06258232c16560d2b1e984fcc610020889074082b441da2098906078343c7da13d319bc8828225a630a330ffe82b6c1896085a9498c34ec16760a7a9098c254c14653e3184cd8b8c618960e2a9b18c24c42fc526318f90827e274630e3306dc82b6c1896086a9e18c2a8c16e60eb29a18c3a141d6609e307224a0c678020eb49818c23743e660a33071982ff419260df905b58392c2fb63d909ee8c7ccc1096094b06258352c15b61fdb15c8487461896084a9f68cd14410112ed19bc8830226da31f290bea49b4617020db105c44ab4614660eb3056d8f34618960bda9668c7ccc1cb60d5b06258352c17b609db07598324c146537518b9482fe24ea30df307594ed46132a0aa31ea84cd4656020e93076c4f54611ba0bf906b582dac18960e4b056d8366c51213e51843e823725ca30c4b06b54d94611ba0b2b0f958a94618960d4b056d82e6c51212c51853c836e268a32d911228c7ccc1c560d2b06258232c17b60ddb15c84de4611120e69063482e2257230a3307198324c7b23097307594b64611ba0e2b1808823741a5608cb043e8376c1c652e91844487ccc1d9217d504ca8aa82652308dd042587d2c189608cb056d87e6c51230e33043e828f241230aa307594fc463dc60eb29788c352c17353711866e827d41742090305264cc4619ba0b7d12884f44610021fa1053082e024a231f7d0f794e4463e721ff906bc85ee24223091105c04f84619ba09b9050187ce24c23099b051e4e846644223211850888461b96082b06258232c13360bdb0bad8ee8260230a3d1008c312c13353fe184ca83aca5fc30c4b056d4df8615b627e1862585baa77c31f3b067d8232267c31f5d050e897827bc31f3b06bd4b786173a1fa89af0cc904119125e186ce829ca73c30c8904aa822cc19f60bc706b385c5c61c208c90bae85ea42f3a0eb50b79829ca69c30c550539493862e160a729c70c7cec1acd28e18bce829ca61c30d670b8b8f0043eb92f61866e8239c142e09bd15b0c34cc1006173291b0c2014130e093b0bc34d5863e76170692b0c2004111209e106f082d4242c308890f9983acc187608cb06558a9862e220b889930c2e6c1a961fda9e30c24ec1ccd2c618739829ca68c308dd0f9987d0c46412861846e87ccc3e8632209fd0c337414fa0d7d0b9949e86132a09f89dd0cc5047d412ba184008d004111123a186a58252a7b43080106308e9026b43234105994968611c21f409cd0c39641a7129a1859d8351a6343093b071d87d027d4308dd0f998ca84118624a11550c2f0c1d6532a1846e87ccc14c61f431a50c2a2c1d6524a1846e87ccc118633c09850c20041112362105c08264418c21f511a60825a417112321846e87ccc1096094b0fa58312c1a9608cb072d87f6c3f362fc09b10c222412c238c11510cd30417113221846e87ccc16561f2b06558312c1a9608cb072d82e6c18762fc198a083acc15160bc305318cf0611460a3c91e0c222419be0b8896e0c22243ffe175f05c44e706173a08c894e0c322412aa17690474823225d831f7b067d824ec3e760817047388b06468217329e60c22246a821f329a60c29a417221f509c60c25a41c2208d09860c208c1d6520c1873d835ec12761f3b068b8359c56833c010bae4cd06142609bc91a0c337412860c4304de4d50615660b8892a0c22243e66098907594c50619160aa305314f9062e121f090fb88990619621f409d20c258417012a4186dc827e26483093b0fbd4890618020cdd041c8280c3e821fc104dc4a10610521f5c9820c290c1d712041849d87cec1c760d7b0fa087dc42e112b818be1828f267030c0106bd85c1c73021f090fe087ce273030c010b9d835ec3e8217710b844ba062fca0ca50bea49a061802173b06bd85c243e1217711640c22c43e81348186448341c3e0e093b065d87dec16f608c906b885c224e030d050f7c4ec06132a2b01855185fe266030c01066e85cec2e0e0a4705a38239c3e7209b90501826f41cfa0cc50462822c41b0a32018bec87d0244030b0504bc4f00612aa300104594d00617020b8904a58352c3e55300186c585e2c14e5) (ReplayFast.packedGroup 6 0xd7b0b8482ea41b52175d075a82d9c1d7617c69e6acf84413721f79053e826f271ab0cdd06068300c121920d5994a830027eab3c0106448345c112e093b075d839ec3df616fb04648224416620929072e87c2262ab0c01064489e543e820a99122a823243ef6093b073d8261c3e120bc1047c4915612aa0d15044882cc415f21f0906c382cec12f527958644838ec2e76093b0f9d839ec1cce0cfb0f848d2943eb929958bbe8348a632b1f091ef08c3827d2b0e7b06bd8830412761f3b068b8fa92652b0bc10fe085de2792b0d87164ac2cec160d34958644822cc2e7630f10f9d83a7419f61717187089be411913b15851982b6c1896176b0b7582a141b8935158551820541d653915844487ccc2eca1fdf074585f525c2b0c890b9d87cec19f6171718d282322442b0c7105c98302472f20a32920ac200410c20e6105c04c0561cf60d7b0bbd824ec3e760ebb0bb38345c1ace091718124f79610020889042582cac73cb344505c04a796152a0eb298f2c7f1c184e0a27049d87cec19761767068b8359c1c2e30249e72c2ec4192a09c49a72c7c8c147924e5846882c44468928e585a18fd9261cb0ebb067388d027ecb0c01066e85fa43fd20ab90b768cd961a0e17070f838b59612761f3b065d8345c1ace30e1070b8e2927ccb17c3051e892842dfa09f89d32c23742dfa0ad89932c372c3f960c4b0ba582f6c103638659f0285f5250cb1f4b046587e6c57013fa5846e8372c189617c313084ee9619ba0abb145283aec1c8608430673826f24b4b084b06258332a534b0b2b05c44c696116630f11f52c841461c12ea58644838ec2e76093b0f9d839ec19f630e10f848d296105208c89252c9f841b8938a599fc85d72514b0e3b0b9d8c3c412761f3b040b85c5c67f230e09592c212c12960c4b06a5838ac3e562ed09292c5dac2dd60a8504e24c49612760c469092c27c417893e2584008366c2f361f9b072585d2c11961eeb047587d2c17020a850fd882712504b0b1105c44c09619ba16ed0fae85d7467f227c584218390c13792bc58709826f2678b0c131a8248f161a720801046e8256473420a3d1ebc82e02638b1fc3051e4871611ba0a831c424bb161112099b05cd8312c1a960e2b0f958dd12798b08cb0fcd828f2698b1f3304cd82e6c18960d4b072d87f6c628234389ba2c2e246f2217b106044ad1674223f851ca248d163ea208d11a608264412222ba09ca2c237413060c83051e485161002099b0fcd8312c11960dcb0fa587d4411a2099110884b1161446174e9a22c3a44171124458600833742fd21fe90f9c4811618960b2a9fc2c266c17361f9b06258352c11960dcb0f9587d2c61412d8592f082d726b0b23a10fed496161b9608d09cc2c3374116617530469829cc137a17171342c7cec11cd3a858459838ec2e76093b0f9d8325c2e2e35a89242c2a7416b9388586c1828f2510b1f41042c83312410b1f3b16824fc163e7617169782c345c14e53705874785cc43e12250514d0825ea460b171705398b4161ace38789a82c5d4c14e525058600833742fd20c190fa2484161c3a25e09f02c7ccc191634a09b02c312c1475260584ec87fe2740b0db105c04a81612aa08b30fbd85bec12760ebb04e38399c112e0eb50bae824545ff30e9d05394dfe63e1217090b988ebe257f333e10bae4cfe6116617330599823cc6bf30e0b0539497e618960bdb1a1c4a7e619120cfb0bfd8b78411912ef9875a87e5414e526f9870e829ca75f30d7104644abe612760ca6997cc222412d20a6905c44b3e6173a175c9a7cc7cec4d0124f9873d824ec2e8d28f986008d2042e121f39073d8266463412779906085c2276f30801131882fe266f308dd0fa187cca7af31719059c4b5e67c2209bc9abcc2b6c11260a329cbcc376c11960d2a98bcc32242e7630f10f9d82e7419f630e1060e8232264f31f7504de489e613723e11163cc350c1379347986b48a1e248f30a4304de4e1e61b3a175c943cc200411ba3bb9070085c0417ba1fdd104c4eee6797208010444823743e661f43185c8378417c20a0106808cfc4413208a3181882b6c18960bdb195888ae6132a30c09e5cc200411ba09010f80837742fba30a8985cc200468a20c090504890e4146233f1152c8228c7ba20b810450832842e422d3106498d8e418960d6b191c837e26c731f33056d838cc12e63a88991cc7ccc10d60bdb06dc8d0e618460eb2921ccc3643e6639b11eec85dcc14f22c5104358312c13d60adb060a821141c653dd98444823743e6626a91dac8312c1656086b06b58266c14760b8906dc828f449420e950b94822a4184617f9075982ff4101530d99aac89aa476b20c4b1fcc82f0c64b13b598f9982fac15b617d50719826547b213559846e87ccc2ee63259062587d6c15b60e330422821f42fc53a598b9082e0254b3239911144c966111208dd0f9982cac17b63f9905c483acc15ba17291da84fe6611120b2b06b58266c171224a1074a8dd4247330801046e87ccc2e021f010fa18200411ba0a3d1a288266c1b360c0906258392c114208710fd885c8415b60b6b066d8ec044261309986258afa24133080104448255411ba1fff185487ba413d20de9062b8395c176e17cf069785cbc115e0caf06d78fda459d226e90f8a8265477d20c4b0715839ac15b60a090719830c41c620ac90b7182b3c44020c6519f44efa63e662be985ed8c30267d3174f050a8321419320cc504a38351c12760b3b0fbd8345c1b8e29c1141849ba62faa1feb06a58276c1c661f4d16444b3a611121f3306aa83b24102a0a091dd4838aa7ed3088918b4838cc15b60ddb06258232c16560d6b069582e2418120e950b9487be262d308890f998c1a414120e2b04958312c1a960b2b06b582f6c3fd60b89074a827e4786217d49834c7ccc695225a906aa821147b523ba98625835ac17b6209104fc4f6a613d60a23060a4d6a63de60a7292d4c7ccc4d520eb304ca82a8c2faa09f9172882faa4d53088905ed830ec189608cb05f5832ac579134a98f9982dcc13c6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa730567827cc7ada0eb305ed8312c2e2225849cd1c2554190a2c4498d1c30041912094d067085d843e820e3b0b9d824ec3e760e67067d85c5c11923c010f768b3e261470c890bc48332462463c01068b85c5c12761f3b073d85cec5246352386008238416c21f409491c7db457d931238444825545b86090516118df0c129a1eed04598ba947d2a2bec9611c30047f86094d067085d843e821eed170a4ff0e111209551be1c3214110a174f04678ef3417120c2319364b70e6c8608cf06828f9b43eda0c0104598e30c129a0ce10bb087d042e763983187887cec2e1634c38b8b8930e4df230e09c61c30041912095504598238416c21f41071d85cec12761f3b04e38399c2e2e3143075a838a42e2a2d8498a1c22243e2a2bcd18e682e226c873183192187db457792a43854c87d0264871f6d06008238416c21f41071d834ec2e7608bb049d82cec3e760cbb073d8271c1cce0c970fa385c5c1c8e0d090b988b2f273070c8912418255263070c01064482554136235ed17fe838242e0a330304a68dc0c19c21f411241c38ec2e76093b0f9d8271c61c22f03871483ad26e070c0117f6838bc692a25a09981c300412aa08b3047087d041c760d3b0b9d824ec16761f3b04e38399c14f61f87054385c5c68060c5516308f5f268070c8904aa822cc1d6a0e290b8a8345449f92ffd8fb68ddf43e9a17050644825541166227d05678f5b47afa0eb50fe4838a42e2a0d150f84839ec1af6093b0f9d831ec190e1787068b8359c49fb17b905398c0f416ba0d0b0b78827641009377d84e382f1c12761f3b071d835ec57d93d7d84aa87ccc3e2a0b9504e78b0f4138a0c4b0f758396c15b60e4b0531828cc2fb62750913ec255411661731070a87c241cf6097b06bd824ec16761f3b068b82a5c178e32bc95dec255411661709073d825ec1af6093b059d87cec188e1747068b82a5c178e0d67165e83854657b0eb51a9e8315458c12cbd86448255411660acf04c28f5b46a7a1fd5071485c54607a0b5d0539838bc1c16225d05928273a6a7b0955045983ad43e2a0c5505ca829cc139e0e1d161e8312c15b60e3306e185b8c3de52c3d8f9985bac17b60dc5074983aca607b0c8904aa822cc1c52171517fc82d7277bb0c8904aa87ccc1166291d12ce82b3c7ada205d0b84839ec1af6093b0f9d87dec17f60c470ba382f9c1a2e0d670464826141a52085510ae838bc133a0b5d0fd48207415220a7304f983acc17b60c3b06258232c1b960cab197c885842ea1215d8f9982cb444ba09cf05928af54112609f31568489763e660b931aea82b6c189616eb05ed8a7941b89205d860083224136235ed1bba823243ef60cfb049d87cec1cf6173b19b64967618020c89164e826c46bda3775046487dec19f6093b0f9d839ec2e762c810f844b27619120955045985c241cf60d7b049d87cec3ef60d1705e3823241a520855075a82854122a174f0539827cc5269291d8644825541b4a0ea505678273c13b2338105ca8d2043e760cfb05438211c178e08c9075a835c472220c51147c4bfb612aa1f1505ca8d6d4139d2bed860085c243e1235ed059887d026bdb17711fb6497b63e621f089cf6c30041166096d1a4a87d0416621f0918ca839ec41820e1d049d83a745e092ced872882e8269db0c891e008225c1d7616fb1046823227edb09cf0fb883a941c5e09b10bb88add266db1f4111b6c32c43e113d6d84f1899b41c660edb072582baa52db0c01075082a841c093e6d846787d3460d9366d8625833aa4cdb0da504f185f941489326d8f9985cac19560e4b046582dac1876286d9c5683aca60db0889064487ccc559a3bcd14568396c12b60c4b072582cac1ad60bdb057582e24199208c9067d87cec715a0eb3040a8d0d42e9e34ad1a1682b3c13c60a449a56c3694685a0ace9c56c2a8c4f4128ad8444832243e663141149a85d3c77d20c4b067587db4505a08c90fbd833ec12761f3b073d87c24186208230759830ec11960cab05c48d0b4159e0da505f283112685b0955050a832646601282d844487ccc19920b8906558df3611960c3b18604ef361d2a2bcd8f9982e443df20d6b05b58312c1c960e5b0bed8fb22639b1f330595832ac189608cb072d830ec7d912acd8600832241a5217891846821b44e9a3c01068b85c5c12761f3b073d85cec7a19274d844487ccc431a0e5b04ad82d6c18960e4b0ba582cac1ad60bdb05758206c171232f91a2682b3c1b4a0be505228e63413c63fe09a26c25546bea338d13808e63415220ea504e785e541ae226810f9d8a7e2671b09550f8a822541d6a09cf1a7c82f1a731b1f330bea8d45413f1218d98a082e74751a0acf1c3a8a6d2751b0da51df48312c19d60ecd1cea8830413ca1f09061883112611b210d1046c300478020d170b8b824ec3e760e7b0b9d87db47a1b17091686c7c2412e226409286c30042e121f0904b88b202421b08890644825543eda32f5072d8356c16b60c4b06a585d2c16560bdb04ed8206c171232f918fa82b3c15621f0906bd87cec178e35f5075a85ea470e935f584aa82794142a34350ba74c7d63e660da505f2838cc146617d504f182fcc1d6532f585318c504164629350ba782e7470ea29b50567836945aea2f7584d88ddd616e20d7107178add6139e35d505c98df842f892d7584aa87ccc11661709073d835ec12761f3b068b8265c178e0823075a83acc162a0bdb05398312c6af21f0a9c3ac322412aa08b306d4829542e120e7b06bd824ec3e760d1706b3829cc103a0b5c9adacd754172624a5056d4a6d618020955066e8c5041b860b9d149a85d3c142a0eb504e38371c12760b3b071d836ec190e0ca70bb385eec1b0e1fb9067c87de42f321f990fa083244137a0971052882b346e212935844487ccc18460eb305ed830ec189608cb0735832ac17120b110ff2825e2686b0889072d8256c18960e4b0595825ac17120b11110049f563dfa0a3c9deac226412892bd5866e835c4164a0925058183b4a6bab0ea505c9828ca73ab0c8904aa8e7843e76) (ReplayFast.packedGroup 6 0xa3306258c7cc2e360e9b064e83b34195a32ca99edc3a941b4a0d771340839da6bb70d9304c9835dc11e209f698edc2adc2f4a36db12288b96a6db7330b0f9949b6e13260a931b054ab6e11ba2c6b05318396c1ab60c4b06a5836ac2dd60d1b0b8d83a6c1336085b05ed824ac13b60a3d057e897ac68b60ab71f2d827dc195a0b1d076688caa7cb7365b172dc35a46465365b866e85e94154a09a50447835dc1cee0cd316754d16e1d9a3e9b1d658300411ba1f330556832b41aea17fd058e87fcc2eba20c104128359c3e120d770f9d8309c7302082106064fa6e3e661fff075989c6c111e3ba518f28926c193a216b0656827da49371fff1f8d82ab413ee089d190d4fc6e1aea0b75188d827da4e3717d304f1828cc1cee0ea50558835dc632a2681060e87cec73c1311b86008c794602a0c0d0b8487c2410421f710fa04c86e3ffa098d1ff58223c63ca30151df585c24135a0b4307064ffae14660ba5075287e4419b13beb86448b5ac602a1f3b1ef5c7c2461c208291cf0497ae11ba089306fe8bbac1d9a276b1d654bbae19ba0ab706b48c8cc2f4a09a50447839dc59d70b4305998205c1c2e093b065d85d9c3e0e09bd06cc8deca4ed7099304568223c163a2d6b1c7085d725ad70cdd04738285c72d709bd0599839f41a65216b866e85dd4153a0c0d070685d7412fa0e671135c26f478d7093b0bb34b1ae11ba1f330591890ac156e34cb1fd5481ae11ea1f409fd5c208c1d9a08dd0f998f2ac147a0afd0b91827f41d6617db072587c6c155a09f7054e85dd44256175d0733824ec124e0ca7058685e3279571f3304cd8366c17360c4b07258352c1c561f1b0fed83acc2fe60cad04fb82a744657175d06b3835a43e7632330bd28fd2c111d312b86b485d4242570cdd054e85dd42eba0e6706b3824ec3e7617670613826f410ea0c0c9215c2374799635cb16e585f6c3fb60e4b06a587c6c17360a3d04fe82ab41d9a3aca96e5cc3043e6535cb846e87ccc2e4617f3051e8366c1d9a0e4b0f8d832b4759709f7054e8e52a6597294b04fb48b2e13421f409e65c23743e6634cb8f7e837cc147a28cb85cd8352c3fb630c09fa5c2a941aee0cdd0b838239c142e3f8b11a0826f411a60b329aa5c5e9c4a97093b073d4e52e48a6294b864482a744ef21f7105b88e7b41191264b84aa82e5413b233810f9d82a1c108e0bc70ffc83ad42f720d151a408e4427f170cdd1bd988d0411fa17329dc5ce38416b92b8b8f998369463160adb04ed8312c1a960bdb06ad8f7ca63171f331245825cc79160eb30b918298c12b60e4b046d85f8a79170bdb062587d6c2fc5248b846e87ccc2fa61efd06498298c61320e5a9b85c37cc6181270b8f99822947a16330b9b05832cc5c153d0b8f998902c4d260973071983b6c1c960aeb07228894a5c17380b046e4d82e57e6200a9305c7f6c1d653a0b84258252c18960d4b072d87f6c7c0a0a629205cb3446965380b851e89f4c7626099a9005c23743e660eb31b498312c13362c5295f9c237417b62a510fed4f7ce14c62df384118a7ca6be71f2306518b3cc1d6529f38b9183aca63e70adb04ed8fbce18960d4b04cd82f6c1ab63f7305314cbce1a4a28b307694f3ce15b21fc49679c23743fb60d4b05cd8ae0251e70ea505194c3ce147a172305314fdce11ba1f33065187c8c58a60eb295b9c399412a9337385ac828f246e70eb9054c8b5ce1d421f409ab9ce7844ae71f3b0b838911252e70bc106484c5ce1342084c90b9c337444e608b29739c3224102e2c731af04e9ce1802173b06bd8f43244e71f630471834ca58e70c89050b8245c3e760ebb06b385dec2eba0ba90b844dece468209b893d9c322412aa0d1514d9833e41b0e0b3b04bd8259c736728410f844a6ce191217c9051487c243eba38e106bd49ace12ca09549d59c388c13792ab38b9d85c1c1d7209b906ec8a90a696727d30531492ce17460a049c59c2cec1a7528b384aa822cc18aa0a0b0705820142eba3c610bc34acce11ba0adb04ed8312c1a96099b06ad8298c2f8634e49899ce8cc11b92133874982ec410661ff10fc282f1274670e830441828f264673153055b488ce12760d0712224b0ce100234b106048cc4c12623a049819c7ed43fda088c9fe9c399c3eb92fd386ce82e8c189927d3846e87ccc63a60eb305ed87f6c18960d4b056d82e6c4faa0a3298e9c23743e66172306f9828f446a60a329d69c22246f2217d5044a83a541d0a0b8907188391271a70e9904de4a34e3eba175d040e897827ea71f3304cd82f6c68a5275384008222415a209d1072248d4e5fc2099a9ea9c22243e6608e507424954e13c609449ca9c2224165236d098a9c200411120ad1076887fc26ca70a8505e24994e11ba1f3304cd82f6c4f25225384aa831941ced2c5385e1828f268a73b9307594914e2eba3c610fbd4a14e7f2608009829cd254133a30f09fc9c28c41b920cc1050449e4e7e220a3c9dc9c23741c660a3306f18324c14792d938fa68c5026b270955045982f1c2e2e3213075a4864e148e08c704c2834926d2724630f9949a4e2ee61f329d49cfc4c3e652a938fbd833ec15f6093b0f9d832ec1a0e0987047383a1c3f7237129f89c35ac17b6286c9b89c844c19b9271385ed8ec4e59620a629589cd9b417b53313844482b6c69620c4b07188a6924a270cdd0b838239c44f13113963c826e242270c991e6a4f84e57f208b29709cc28c7bc634ed0b8287d3444253213858a829ca442709551c098221460263bcd04674e04e7cda1f6d1dee4c04e111209550642822142e9e08cf113182e243fca343518714f78e191217a10b828c68c11c23523071d85cec12761f3b05dd8261c138e0e67067d82a1c2e2e08c91e00834a45eea1f6d1fb14c38e628229349071c32643ef13f6384aa8e68c56c6085504a88a7e256c70889064482554116608cf0fdc8898c17122863162283ad42f520a5505ae829cc143a0af30648833e244c71f3305958c9b418962463856d825cc1c65286384aa87ccc11660969162282c54142a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x170910838a6bc6b5e2907042f4f6be4a1a173104644d6be542e31af04c983a7a535f3f4f06444c6be11ba1f33051e8db6c13360da506258396c14c60df307598308c6c9e26811d274e2be11ba1f330fff8cf3c2dfe2a1706cf88c5c18020cdd0f99822cc3ffe0afd04c98324c177e0eb30478839cc2e120e7b04bd824ec16760e3b062385d1c2f4e1767068b8351c164a1f2504de829cc130a0c0b0fd6836842e260ab114424cf3e19120955045987ffc17a60b8b04c5829cc1a2e1717044b824ec3e760ebb073d8341c2e7608e70b7d87c242e12210705df8bd3c18a60d9f1fa7ce41c73012f4f8f9987ffc6d0e3cfb07598308c3ede0c011bd988d0446e5254f8fff8c53c3eda2ff698a7ce63c13261f6d0fff88fda6c9f0e6f1a168287a749f0c0104c2829bc43262bd50bec8fd543e81244f84aa8337411661fff057182bfc3f1617ff150b87e7c3eda398f04c9821fc11e21709127c82c92731f08dd118b87cca631f08dd066e87ccc11661fff160783af419c617b3057f87bb4462e230f10b985ffc542e09930fcf821fc11e21709073d824ec2f4e0a9d0bd648c3e18020c89040b8245c12760ebb071d87dec2ef61f090b848841c10fe0c53170b87e7a641f0955064c8285411892c0f8fff8c3dc71ee300f0f7687cba601f1fff0f768dfdc5fef0aed0b7f4dfde3ffe2a1706cf8f7dc132623f7873682efa7bef0955046e87ccc11661fff051e8db6c13360da5062582c7c1cb60a6306f983acc1ce60c230fb782854722e342c9c7bc7ffc3eda0a7e987bc322411661fff163b837b417da0b2f053f82d741ace1f3b06bd8285c2e12227704cf823c44d020dbf068f8c9dc2efe3687057e8b5aa64ef0da5136d489de542e30470bbf4b1de18020cdd0f998c75c3fd20c1905208a4dc1b9e2a171e7d83acc1ce625b70b8482dec19761f071222496de191208dd04598bcdc147a247b04cd82cb418960e5b053182c8c488a0d07049d831ec1a2e09970b78829cc1b520ba90f854bcde19120c53049782dc4488a0d070f83824ec19761f7b05bd897b41191293784aa87ccc11660ac51ceb823c4125e2bd71b4385e4c1d660e73181b834943f2a38378539888cc1a2d30378ba38231c12761f3b073d8b29c3e113bd792eb8255257af0955136d836941d9e24451a408975e1c2a37049cebc5c2449f2172498ebc237419ba1f330fff8a91c762e16ff150b8367c4f2e1709073d835ec16f6093b0f9d832ec1c761f7b0ba385d9c1a2e0bc70f838e95c15fa1efd0649826f414c60eb3072d8256c18960e4b0bb582bac1d0a25469d2bc322412aa0cdd0fff8db6c6d2e0da5046482c7c2f2a0b250f9283ad41a8a1fd9188949e5e19121fff06b8823c4177e0993136d83694163e26810f9d833ec178e171704648da5e12aa08dd0f99822cc3ffe0a3d1b6d8266c1b4a0c4b058f8396c1c2a0a63075a837cc3f2a2206938bc27cc68713b17846e87ccc642e2317851e8266c18960e5b1b858298a722f1f3b05e385c5c5df12117870e83b3461c12e1786b885dc46c0d2617850a832643e892a17875288eea642f0c0106448237419ba1f33045982bf43dfa0a63072d8256c18960e4b0bb582bac5b4e1f9306298364c1d660c7f07398cd9c16e21f7116338a3ec3e120a73073d825ec1af60e9d049d82cec3e760e3b0fbd85d9c13760d670fa082324137a0b5d05cc825d414520a2099b3c300419ba08b30b84839ec16f6093b065d838ec2f4e1767068b87c1c137a0a7306a18b51c13723c6785cc87d0258cf0c010644822cc16e21f7118538a3ec3e820a73071d85cec1d3a093b0f9d8399c19f63cc696d3c3a143e663127042f8fc9c3e1217090478835c418fe17930759839cc594e1f3b18538e602594f08b3067d82f1c2e2e2cc705394c29e1802202706444fc9e18020cdd073d82dec12760cbb071d85d9c3e0e09bd06a1826e41d720b9919004c49e19ba1f3304c98324c1d660e7310638889c5e8e17089113c300419122dc71be383a7c2ee20d710fa08809e3f820b311df08944a6f8f0c01108387dc419f61f410f9d87f044a252dc78644822cc1c76173b049d87cec138e0e67067d85c5c14e62cc7074f83a7416e23cc79a5282d72598f0c8904aa835c43f2a08c90fe483ad2418f0cdd0f848bd1e1cf60b7b049d832ec1c7617670f838951c13792d47874e82bd43f59254786008350c13720eb9050c82e641b32266d0fa085f64143d2a4785e98a21a648f2341075c4891e12aa08b305e38359c2e2e0eb5127082d72608f2f8716b54811e3e1221070b844be1e18860b329bc3c3004191208c90b7882cc414f638b30fa04b61e12e235878f98823224b0f0cdd073d85dec12760ebb0bb38245c72d53687846e87ccc147a099b06cd8312c1c960e5b066d8298c1be60e529443c300419121fff1a7d8fbec3e760cfb1e0387c242e12320714838981c1b3e1f411c83c35c472f529078f998f3ec618121078600832243ee2357a9b03ce5ec3e8126078fff85dc41b3e320787668c7ea440f2c6107594f01e2ef62807075d8210c122e0b329403c33741cf6177b049d83aec2ece091704de8390c166533fb846e82f6c3fb60c4b06a58396c173627d505314c7ee191230151ef54fbee19ba0e3b055d824ec1d760817067389f1416653cfb842987e4c48f534fb850b8b5ac10860b32947dc300419120d170b8b8225c12761f3b075d839ec2e7616fb0f8485c246af71f4105b88e5ee166208c894bdc3004102e0e17048b824ec19760ebb071d85d9c3e0e177b0fa08decc3f821f08923dc23743e660a3d13dd8266c1be63b1297ddc29c4192a252493ddc2374147a0a5316b88366a47770d931b6d4f6ee19120e3b0b9d824ec3e760e7b067d87c242e121f3105b8823224d770d110f864eaee100208890fff82b441da209d106e8836dc17ee1ff7050782c3c16020e8905b688cec12aa270b199dc2594111d233b84aa87ccc3ffe2adb0fc58f004111e0d170b8b8225c12761f3b075d839ec2df631db0b848cf6c6db6240b1aed832cc6d26) (ReplayFast.packedGroup 6 0x72e1399092182e5c308b30fff82304166217750fd685c2c1cea0a730536830341a3a089b064d8253412520c4b06a582844165617cb0b828f79465f21750bbb0c22cc12160a732cb082cc4c6c15b61860085f047c221f3905128274ac6c30cdd068e966841cea09bd067a9a182eac30d17147d824ec3ee20e7b0b845658618020cdd293085c241cf6097b049d82cec1c760dbb06638369c3e821f31068e96684137a0ad305819db041ca95261860087dc411e21f41071d834ec12760b3b068382b1c2fce0e5523908274ad0c30803050652186180208b33f1085c241cf6097b06bd824ec16761f3b071d836ec198e17a7068b8369c1ace1f410539839cceb427ec10fff833fccb4216febad0c7ffcfd821f7eb2d0c7ffc93427ec10baf5668666220d130696526863ffe0df5057a87eb43e620d1d05368226c19360a9b06258352c11960bdb06ad8376c3e661fff07599b284d1420ea5054e8367ad94309550fff82e54153a0bef068287ffc5b260beeb450c33743ffe0e55054e8367c1d260e510fe982e842dc60c390696829d41379472185ec8c102f64308dd0f998258c1ac61fd2b990c22cc12165d20b190c3004138e204105e3574861802095504599f8842e120e7b06bd824ec3e760e3b0bd382f1c3e820eb50b858bac2fc436dc1060057886c78277c13910538862ece08e70673824ec3e760ebb073d833ec15762046b910d408493824c2134109f704eb815c21866682c341c994c21866e9e084d5821fe33160834caf0437d4112c3897b2d0430917075d85dec4bd9502184aa8a6fc1d6a1f310f84839ec78d67140bbe0c322410525e40b3e0ca19411b947c1860087d0452f65740b5e0c5cac1c9609cab9e0c7cec730153c1a5a09a102c7830b312f2050f0618260cc4bee0c204c93815dc18b8e8c9fadb831f7126e0cf6ec3e8175c195b083372ab830e3b055d824ec1d760d07040b9ad02938308b3053987cc41a2e41c192a587c22fd830e1d124257b0618021f41149885bc2ed8309f5167655b06180208bb0f8387d0410720eb8b560c26f42ece093b073d897b2c5837d411fd087bcc750a0c97054b83a5c12760b3b0f9d87dec17ce097b16f798d043e1150c18b838239ca68140c1875a9fd06138e0bc7049d87cec2ece7340aba0c38ec1576093b075d8341cd6830ce7252052d063e625e40b9a0c5c1ca6830a17252058d062e12210706e95f50618020817048b824ec1d760e3b05f385dec3e8217090fb885dc41ba571418bbd931041d760916a0a0c32ec144e0e0caf20c7c24dc830e7b05bd85dec12760cbb075d85d9c3e0e09172520c337446823f8b059983ae4160609bcae20c7f8c1c861732a620d61041165744186258352c13360bdb06ad8fa82b083090b1ad05a10612aa08dd066e87ffc3e621f09073d825ec1af60b7b049d82cec3e760cbb064385d9c1a2e0d8706a382f1c3e0e0eb50f8a9ca0415aa7101075283694c2021f7f067f85cbc2ebe0e3f06cf82c7c172a1fb905f78dc4c3ede1f4d1a6296a041b3209bd057e8c712b5031f39061287d1295030a2306b75ca06100208dd0fff922043dd209e906f482fa418ae09b705e785cbc115e09af170987eba91031fff3880984043efe0cff0ffb85d7c1c7e17050fa6822cc82025b013480829cab60309550fff827cc3f2a0c551b058367c17de0d93046c8ec529a030cdd045987e8c19f2177905798a652b2030a2306775a4061ce617c31cff5c4063ffe16ff3080c3b3453fd41018fff87dfc19fe1ff70baf838fc2e0a7801056d8276c18960d4b04cd8356c14c617c304aa822cc3ffe39ff1250839cc69c20beeb200c278c1bc639febc00c38cc14660de31c3f5200615b609db06258352c16561feb197c85f526fff0a63193f8edc41cb52bff9af987cca67ff0d43123c48ffe104639fe9effc22cc1ace1717147082d7273ff240b1b6d4a7fe11660e7b06bd8830412761f3b0b858345c49852aff864482f1c2f8e1f3b075d835ec16ce39b29c7fc32243f920e2918ca483fe183a22469fbfcef5c69012f7f860087c242e1221071bc38f5fc15420c049ebfc30041d4216f09abfc3224173a0ecd0bae8399c1ace093b0f9d8329c1af60c4d04d485c2264ff0a6304058d8141cb52c7f871d87dec4a1a08c89c3fc337411661fff04498adcc67f63bef0f9e832f4198609c30439828dc11fe34bf05cf8a85c520d29bf860083224138e0bc7049d87cec1c761f7b06bd8cafe3e12170906588b61c3e8134bf86448255411ba0ac50fb68d37c17a61f8b1b4387bf41bfa0bfd05318396c18960b2b06b582c6c2e36343f0f9d833ec178e329f04aa87f545bbe3bdf04d8823c41ae2383f0bdf4d0fe1af6236d1cc04e0fe19120cfb06b3823241c520b5d058e8373411593bdf8b84839ec12760c470ba38d3c25bbf0c8904aa89a041c2a1f3b067d823241ae21709073d85dec12760ebb0ba38245c164a0b4506994d37e12aa08dd0f99837fc413e2f9f0fea8a57c147a36db04cd836941896171f072d8285414c608ef06f98d0e252bf0c8904aa8264c2f7e08f10b84839ec1af6093b0f9d87dec188e174706b382c94130a0e150464826741d9a175c97cfc322412aa08dd130f87bf417fa0993053185efc1cb608f1062585c2416560d6b073d835ec12761f3b0fbd82f1c653f0eb50f8a85e54172a08c90bf7833242ff20b9111e04827e12aa1f33051a834d44c3e0993064985efc1d6608f10b84839ec12f6093b059d8311c2e8e0d8705928dfbc1309261f846e87ccc147a36db04cd836941896171f072d89a0414c61f3b06f982e1c1d6637ef86118838c11dd3bef84aa8c63c146a0d351227897ba5bdf1f0914d785c224bdf0c8904aa822cc3ffe30ef05f685fb414fe38f70fc585dfc542e099f1cc78264c1b7e08f10b848d52c2f5930ef86008255419ba1fff18b787fa418321f2f0fc58f00410de0b17150b82cec1b9e1f4706924c5be12aa254f1c5787e2c1b163c01068b82c5c2e2e0897049d82cec3e760ebb073d87d1c2fce173b052385bec3e12)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29c10fcb87dec19f616fb0ba8824ec3e760ebb06e585f2c1056081704738225c18960d4b04658266c14b60bdb04ed85d6c7c0a3ba105318fdccf29208b711a085bb45d82444905995e52611ba1f330bd290524147a1efd0b9191922829308dd0f9982b7410fa0ea306f987f4aac931f973324deac49b6146498759825cc3fa55a498bae83674173a7249bec482322a4930b332e2485cca84930b33222485ccab8930cdd045982d4c3ea66870aa24c5cec6a4650c0a224c337411660a13040992126137a0d5305395412619ba08e7050b82ccc2e661f5319a053e2610260a72bbc4cc794410a6e70b3c4c298c10462bfebdc4c222416560eab05c482ec419515389b03883ae2c7130dd905ec9bec2fb1334c30459576262f0a0a84b6c4c205c122e093b075d838ec3ef6177b1023566261a7233730400834e47af27a70b0c4c5f0c8e1141898459833ec2df61f3b075d8bd84112e7f30b344c328cbb814689be4487c22f5135c890f8456a2615423172b544c7dec19f6093b0f9d8341c102e7488be44cf6bc19115c8986448e9cc6b0d4c898b839d22611ce4a40aa44c20ac7f4a08cb0b9185d6c14c56889846e82fac10360c4b0ba58266c16b630f2af84c396c2eb60c4b046583b2c10566308a384c237416561f2b06258352c1cb60b9b187958c26100208d10ba88248410a16d098400822242eaa0d9505c4827841bc21750ac84c35a42fe1690985ca8249292130d7b0613983c2a2130c890459833ec1ace1717046489be416b97609870e82322ac13081d07165982611ba5a0906225e8262e0a6a08ad04c31f41c896a09be049a3c42f863abb3cf88255284130ecd39b85f02612aa0cdd27f88222c196a3c011d5d8345c2e2e0dbd049d87cec1cf60d070b9d8239c3e1209bd11208c1029fe30955046e85f0cbbe2088f07458eaec110a0c85063b87edc698a0a3d15c599bc2bbe30bd304aa997c413aa79f11d5d597c612aa69f13cf8c321414461fb6b4f8ceaecdc820c8b0545833547c0a1f0905ed82ac4189658b10fad82f8acde3095507458e7fc75760c85061187edae5e30c01066e85cec2e0e0c270473826f471aa0a43070685bd42e061f41061082ae2d1e309d524b8523c6119209710fa0543c62dea1f40b078d05c43e1217090f98926c2dee354710b9953dc6191208b3067d8359c2e2e30e10bae82074183a7670b9b8c3224602a31e5373887c242e121f3b067d8359c61c2175d22b8c20a4175208c8acb8c26f412ea1f40a4b8c2f547c0a0bdb17188c8ca82e30c010bb0833843e816e7184738285ca4e17671947082322ace354710706599c6137a097510355e9c61ab20b80ad38c346416324a7185c085d6414795271866e951c469f67c718b9983834121a0d030fbe826f2a8e327c5066e591c619ba08b3046985d4cd0e309bd0ff1829cae0e30d691e8883022c0e30c01066e87f642fb26fb19e33826f29f630cdd04cc83664cf6356c104de51ec611961f4b1e8856ec67c820c00b5d8c34a411914bb1869082c843f8953b1866e85c1c11ce251323908e34adb630d750556536c61d9a39e10f9d85cec1af60c270f8485c2493630c010644832c474e61f410464826843ef60c0d049d820b47fa566b1963f832228d6320d506485eac619121789066497cc41d1660b112f6835ec3e760bc707668255471fe29ff075a592c619ba0a7d0bbe826e2b1630c0f073b89d4c56262540a858c7cec640d60b18fff92d042dfd7f318609829cabe630c8904aa822ccd3a21fc90714838541a2a1715061487c241cf6097b06bd82dec2ef6093b059d87cec19760ebb071d8269c2ece0d1704dd8369c1bce0d6705138245c14e609f306fa85c143e9a5a312e1887ffcd862175ead18c22cc3ffe0cff181e82d74179a0e0b1e0393742b8634c313618c3b3471fd4c318600833743ffe1f7f0b97838fc3ede0b1f31e899f44780e0d5304de8390c2e661f7d047e828341442206ab3e8c23743ffe16ff06d2917443ffe6dd10596829b2c7a31f3312fc8226afba3089b1f798326adba30bcd26e8c28b41c5a0a750f895974612fa1732a2e8cd82c15ba0c231cff5a746a7825e21244899b441d9a0955157f93b441d696ed1bb688345a9da3610112f65db461d9a093b1fe959b461802088906448255419ba08b30fff87dfc19fe1fd70ffb85cbc2ebe0e3f0b7f82efc3e621f09073d825ec1af6093b059d87cec1c760c8706238331c124e0ca704d38319c2ece0d1704dd8361c1b4e16e706f382a5c178e0bcd075a87c54b1220b0d0fa69f1443e8208c1073a85c14145a092d0514834742dc60a210539823f418aa1f950f8982fbc1b3e0b8514308efc41d4a0b9305c487d645f762fe10fe95f1462e0a088904aa833743e6608b30fff98e443f2a177105ca829cc17de0e73068e9668450c20e2d04de82e2416260afd051c8261459e639d707598224c15461f1d3cf058e4611120c8904aa822cc3ffe0d9f075282e4ca52209b3062a82fbc3f72286105c4839c4dd220a29268097a4614461f6eb748c28b41c5a0a750b7187c4c3fa60b85056d8312c2ed616eb1b2954a4619ba08b30539831741caa0d1d2cd0826f43eea0da30728970842f1958918fda82474145948918600825543ffe0b2d27109d584ffc21f710478928441d6a5c11067f85cbc2ebe0e3f26e085c143e9a4310b188c242c14e543118fff82cc43e120e7b04bd82dec12760b3b065d8331c17ce09fb0f839d84417de0e5504f9837d414da089b3a208326aec23095504598315414e654112db08347412514a1185e398c843e760b3106bd87c22f823177506d6570461d9a39ecb608c7ccc1d6636b113895504690c20b310f84825ec16f60b3b065d827ec1b4e0a970f8390782ffc30955045985c241cf6097b06bd82dec12760b3b0f9d832ec2f4e09fb06d382a5c178e0d67051383ad4b3c245e10459826cc41fd45e1bf60829caf3c337ff0f99567863ffe1fd70ffb85cbc2ebe0e3f3d705078618020cdd0459829cc90c20d1d0494966842f822d78bd70c37d4eec2) (ReplayFast.packedGroup 6 0xe39045c576e63e16093304d18af12eb730e310504556e61d7245e904dc516e651a608b2bcdcc5d74e0721f5cb4dcc5cec2e0e08e71923981c46f6541b984aa82e544c095eb9a3b482552dd736be904dc53ae61d1e17a5043755ae6e9720954b35cc7cc4125146b9860085c245bde6ab98750838e2957321730bff5cae6f97208dd0fa58f74479897cb9846e8212c18960adb19385d2e6122a43c0aa5cc276412aa0b9506925e2e6bb1217d4ac5cc7f64137968b9859d8305a91732685067d5c2e612aa0b4304b282cca81730da107065fce62ece09bcaf9cc2a742eea0baca79cd1ce412a9773986a699e22ae7317750fc659ce62dda5670a39cc259481817b3984cd82e6c18960d4b071587cac7a61633984378333c1d163478ae9cc5cec2e0e08e71bd988d048bd20eb8a29cddda42ef179398f999f0e4db320e331dc98278c1d663f530fed830ec18960d4b0465838ac12960cab2bb45e8e611ba083d061e834dc1a1e7b213e1c8253a8473640107195f0e615b60ddb19898312c11960c690425834ac58657839aec482f12b0730e27075d8221a9073081d220c5c0e6183a39c0a81cc322411660ded05f682cbc12fe0b7f06f785dbc1aba38e12dec5ef662dc20856adecc25541cca53b0a5ecc322411660cfb06b38a7041bda0bed04ae5b7661802090d0706831d440d565d9846e87ccc15b609db06258352c13360bdb06ad919a414c57ed99a308884450c23d113c6c5db6615b634b1336cc312c10963d10bd6cc2554156a17353fac82572e5b309550674839942e1142d9ad4483002f9b30c890bae82ea44f294cd9854e9f042e9b31f3b06b385c5c78023e12bc6cc22243ea234c104c882e24f73238c118998efc2feb3721906b357d6618020cdd0fe38289c1c4e093b065d83aec1c76176705bd8221c3e82170907508cffc1d715d5986e5888441896099b1899555663e5671591430515661166082f059785ebc706d4959b64c82552e2b32f1118995456610020b8112d283582fcb356590f995796618020a911abf95162ecb36c593d2c55966d8b23438b32cc5e441b222ba0bd2cc7ccc4bf20dcab52cc337411ce0a171a7d951c411a62bc50b99571661686080cb62cc237414c6172318e2551664f2a1f41047a83834109a2af90fe3521663fb60c3b06a58232c12960cab27cc57e6611a21f5127ccc200411120b1104888e7928f3350b12a245ee661002088905cd87e6c1a9608cb0f9587d2c17125d999c6082e02db33099b05cd87e6c18960d4b0465838ac3e561f4b2bb45266611a21f510588824447bc9419986008255419ba0d7b048385c1c11ce0a1726448b5ac2e1209bd0b998221411fa0ab907509f2661c4a0e38ae4cc7cd4d9330cb51e008345c2e2e093b0f9d87f1cc431589986139b9c2d1330c8918f29b9c43e760cfb06b385d741d3a099d392453c661166173305998204c6bf1471985399ac64b88209bcb58cc255411660b8b04c5829cac633173b218cc7cec2e2e3c0127b85b466ea320954a68cd546412a9751984328b7baaa330a65234459466a1e209bca28cc32242e7630f10f9d82e7419f64419108b82322823316e10fc75f8663e765e198b9d90862dc330c89067d9e9a2ec3308d315e2558668c32741904aa5186616da7a1987669206484325819390cc7ceca4330c27310cddca44a254219ae0c83002f8330d5304de570663ec20ae10fa05306618960c5aba0cc32149501541987339a3a41acd44199182822caf0331f3b2c0cc359c70f24018a40cc5cec61e21f3b06ce90066fb1239e0bff4c35ec8dd15fe98400822243ea208d1068885c4473c947e984448d30454c208d0b5f4cb2541a8d4be9930b82552e7d309550459820749a020a730fea8342c14094de9856083b04128955e9862299824113145e9860098e2419b959e9866e87e8c19321f7906919dba41afa0b0714d08c83addd317c311ff53ba61bb21f40bb74c7e8cc9620d22b374cd48c8dd31f6d3d445eba619ba08e7050b88d04ccd20b330b9982c5c3e2e0a13059d832ec137a0aa705938340c1b460b0d04265a3a612761f3b0bb38345c142e6668a074c322412aa08b3067282b941d6977698f9d82e1aaed30c093db4828228ed309d934845eda6100208890718824c44da17369aae09aa2418020c891a91985a4a7516d69871d85cec1576093b0f9d83aec102e17170673999a292d341691ed05c5a613360bdb1fb9585a613da6e40a0b4c208c3e66094b33e08e82c1a9617231305599a62eda66c8a334c5f0cad917a699eff82322b4d30801044487ffc19020a810f70827841bc20d8905cb8295c11ae0ed705eb87f5c146e0b370500834042e0a4068a834c8d04a49160699dc59430280d30939366493b24f7520bd51f0282f6c18960dcb0ba85eea616da0df53ed45aea6ab826a89372094ea6f5621709168682322fb5309552b949e6a43f16096526e48c4ac84121f96bcd4c2554116e58a92d5487e5c1ac20e65066582b2cac920c4b06a58221413360bdb06ad8ee8416ad5aa986b485d441b9617cb04158312c1a9608cb04cd8296c17b609db0bad8298c77423f733ca4562a612aa68a98f9a832d478020d170b8b824ec3e761fc7128983b34ee536129066e55ca612aa43c9045b9a0a4146a1f35065a8f0041a2e0b170b8b87c5c112e093b059d87cec19760ebb073d829ec3f0e173b074385becbc522560b094dcbc41a860cfd0486578a619120dcb0be5820ac18960d4b04658266c14b60bdb04ed85d6c14c63ba105918fdcc16ae794929d887e5c2f72170916f78281413522f7eb414c25544ac20dcb0be5820ac18960d4b04658266c14b60bdb04ed85d6c14c63ba11fb982d5cf29208850fcb83994ac9143c984aa87e2c12ca256126e4c25541b96082b06258232c13360bdb0bad8ee8416ae0885286083b34fd931f3b1cf09de24fb114ec98bd098b248d9156c996f9828f2cd932341212451b263e66256106e58312c17b672c98411952241d6562c99f0282f6c18960dcb12b05b32612aa0869067482ad42e6a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173f0b8296a542f420ecd27a283032f52b0ecd224a56a5682d24c9505ea8f81417b60c3b06258232c1b960cab2ff4532563e66666539328cbe2c92b0b2128ac5125612aa0e65393c56256190a0a230b775225646821733059991c5483320e1306a9906249a314f15aec283222ee2b1f1905c055c561b6a0bb52e2c51c5618020955066e93224190a234120cc82ccc1c7a0b03055c87f0418b14d15846e87ccc12c60d6305598343c175e0cbf0b829ff94114a0ed504ea87d34c02a58150be982ffc19ba08b32bf28d48c1c76173b055d909e412761f3b075d85e7c102e171706738329446821f1f0b999221416655815856d8276c18960d4b042596212c02b09550bd09df92ffcb47e50bd08adcc12aa77e5a0f299922afcb095520f29cda28fcb2b730fa6825542dc245e532f2830cccc920adb04ed8321418960d4b067785f2c933165e5a10482ffa8bcb095505ea85d5411aa4801061982ffc8f3241e5864296402fdcb08dd0f9990594114a48e504b182acc1a1e6ce504a756b961096094b15928312c1a960bb1071587caceb723cc0b672c255412ca0c6505ff87c7c1d160e333d1c99b6415b548e58b8287d3466f2095523b285ddc171e0d692bb282594df49576585f599b6488c94765b2b29f59496ca0e8b23bc52d968ef2095506328363ccbb24238beb2c35a49aca6d65b7a2999929acb76651e888d6147c09656584008222412aa0ad1076882adcd1e20d6922528ccea82cb0ecd2bd25f9963e6617d5054a8c3029ccb4bb104005d9967c0a3cd12d42599963e66416931328312c1b965fe93932c32acc31237ccb132c2cac17b65684be32dc5a414c55c65840b8385c12760cbb2a32c5d9c3e0e55b8a232c2fac3fd6081b06258352c2e96084b049587f2c181256a505045be9611121f330fb28e452af4b590535d29aa928f4b1f3b3dd2c239c142e6f70b5d2c22243e6617650fb285ddc14be0b8f0b82835a4d18a1fdf074585e942faa0beb0ff58206c18960d4b0ba58212c12561fcb1e889c1c414121f4d2b52c200411a21f5106e08e962b54b08f3220c5aa96100208892c5282b441da20af706078343c156e68f106b491294d18a088ea252c5e9468a21ff0ac52dbf1415aa0ed521928213c12aa6f2506428288c131d6f25ab9293c963e76173b366255c96178e0d67187085d741912095504599006473c2170b178150c962f4a0aa504d290894ca4a0cbf316282ffaca4b0c01066e944941b6a0bb504df94c14b8b15125864482554a44a085f351287cec178e30e12e8296c14183e39e105ca8bc0ad44b173b210c93c14a4315225a28293c148d0942258bd0837c47a220a4b072587c6c66f27745046e87ccc1ac60b63065f82ffc168631e5344c83834db621fbeb7e2c23743e6642c504b18358c16c60cbf04a785c141ad26ec50bd08f44410960a4b06258392c15b61f1b061982ffcb1320b4318f29a2643e760e0d0fdf8359c1aea1f2d058e85d72dd8b1f4d2d428312c10960b2b396282ffc186609db06a59a212e58b54852bb498b169b0a1f1ea162c23743e661f4326625b31684325218a662dfd14109e17053c6283a2cb18978c5b86296316169e68c5b062923168a0a4218b862c7d34ddd150c5997c97fa2c18b63850f9d96262fe8b43450b829bd16ee8a3d10a7a2d8d14184d77458fa6905a2ae8b0c010b9d85c1c184e08e73b9487d049cf240b9055c58d163e766384a1a2c5c14f3097d45844482e241c2238c106a882d3410a165458400822241d1634791a289e4e414120c0906e0828c4a88a0c4b059582e242e520d5105e585f2c3f960e4b06a585d2c1bd608db04ed8206c1c6639531e44830543f863630aa22c22241b965a8506a882d342e52085135e082e22a08b080104cd82e6c3f367b3906258352c11960dcb071587cac3e960c0905c0822241b62598505c458e1619120cfb06b396922bb0b441905ce9d8229b0b4f71048987ceccb0b08e7050b88b02f30b0d6930c256616100208890564828c474b20d50b0c2c7d34b50a0c4b042582cac17b63e052b42c7ccce5925fe8a342d0864fd925218ad42c200411120dcb0715823443ea20a09060482b241b8217210b948ae82a90b0e2b04958312c1a96588585959a2162f965fe8a442c384c18264848a842c396c2eb60c4b0465820ac93316f05bd82825529e0b5d052d825dc1618020cdd06da82ed418197b058442827bab60b095506428221414460c6ea982c2d0c3f8e0c2716b28289aba0b1f4d1a308a18444225fe8aa82c2434d2f20e0ca282c2aec61ca28a4ac82c300419ba17e90ff48206418320db70fe782abc175e173d074785c141ad254f927fc90814c40a28e504aa82214c6716205be029e012840b6c053e02c3a2c51ca086eb602d2014f00a28e504379e4e4d5f20ecebc02cf44451ca72b9043752016bff20ecf1472821bce5723d113c9c57fe612aa0e151ab953fe612aa17a12e7c821bcc6720e8b3c9c822141d9e6af90fea824541c2a39e10f9d85c1c118e08670ff3822e42fea71f904978885465e60dceb8fcc322411662a050464826742eba0e67049d85e1c1a2e1ff90539826a451661facb57cdcbe4f0320b46b97cc23144a0a16e306189db641c655cf985a19d3e499f33365045c5d3e6e1f20954aa7cc25549d7228e505a185e8466ca08b9387cc3214110a1f4f066787d34442224e4b7bcc35c42e1224f9049255de612aa0e6523bcc255412ca0b4eadbcd662411b96b7984868383486f20c21067e9946286f30c0138bc832e41b421f40a6bcddce41a9a2b33072d8a3cc1c660c4b3fdc5a5e618027679066e5c5e619ba4e7904868383419720975373cc5c0c13794e7999ff83372ecf31f753338559e618020cdd339c951c43eea08f52cb882432e4f34f710f9d85cec92114279871d85cec1576093b0f9d83aec102e1717067388d04b0f31733323882cca90f30b55075282e9413f23b79076c5fee61b260e9313295bee62e764fb98b838239cab7157b9866e822cc166617330679991c414e67c19066e838f411fa) (ReplayFast.packedGroup 6 0xb1f044a85f545d020de51b588a90288db09550b7c82214df721f3b067d9deb43e120e7b05bd824ec19760e3b2a325deb6191209550fff830c48a5a1f6f0f98823241a52085516e0916b4193209b9068387c1c12760cbb05bd99ac28b5b08010f9987ffc163e60ad05f28367c2faa0a9507598954c13c6089907609a6d2ad5b58ad066e59ab6d55a1f3106449cab411916aad867d87cecb7b172ad860083374915a0971065887d04cc6a0abb049d83aec1a0e0ce7273c962b68e4238d304dc522b62e120e7b049d9f0d2c15b09d906b89bde42e1209851892839eaee5b08dd0f9985f5490020beb040d8312c2e96099b052d82f6c16b60a633e3290524d1120a3d075987bf497a9452d843c9753465f21f330fff967343e06313304cd82e6c2f361f9b06258352c2e9608cb06e5839ac19d60beb063587f6c11d61f4b05dc9bee43e760cfb05438211c2f726dcd0bea9df34163e402d05888b704da120c951a18500b6100217510468825e412427714bbe6c32243e661fff0b988232418460d2907598b704152a0b1106cf85d44152241b8b6e6c32243ffe0de50ff282c7c5b82173135d8567363ffe6b4d20e685f541bca0ab1058f5073619120cdd0fff87c54f86a093b073d8341c3f8e1709239093d349cf209bd04dc83ae4ab720cfd04ec834ec2e76090d05068367c16761f3b064a87e1c19f60a8716e085ee4199208c904d48363414094f4d86008339c1d760abb065887cc4d46a1f40b5a6c2fac10360c4b0ba58266c17b60b5b3f2c5753616561f2b06558312c1a9608cb072d82e6c187631333f2c5253612aa08dd0fff83594b2ea7f75049c82d0cd56a74f536c685d5411aa0ed5197c82cac2e561f2b06258392c1a960ceb0f7587dac1736698d06189ae3417de0885372095704d51217092e329f224136270b90b9982c7c112616e321c683914147a3d530b7e87f12d71b09550fff85be499ea520cb1c6c2ef411b9438d846e87ef42f7a0944b6c6c25543ffe67f50b7c94834190a1f6f24c69a636a56a1f08a4c6d4634a56a1708a8c6c300419120cb1214685e2412e266350fa095a361276173b055d8fbec102e1f3b075d85ccc2e2e0ce7222450a3618020c890fff994343e820e210bb88367c112a6f0d331a8232412760cfb073d8201c1a0e08170f9d9c832de1b08010fff833242e620b1f06f28329464ca24e528ac833042ea20b9116e082cac19560c4b046582fac18763864b286c300419120cdd071d85cec84f2093b0f9d97b04100e0d070fe38205c19f609a1075085ccc11920a0d055c85cc43efa0c58b906c239c9129520daa249fd04dc826a890f9d85c243e120ec7367a83004191209550459825c42ee20ea1046483ae43f921f07075a832ec1caa0e1704859c2e2cfeb09550fff82fbc9d6a08850f9d9b904ab820d2707538299c2e121f092e329c2e42e6671b528fa9c7d2f3eb0c01048683834104222cab8fade5d49de951f586008389cbeb20ebb0fe08221c13714ef58586832c418020cdd0fa097d64154209a107509d2d4141a0eb90fbe889ac1a0d5cf58b8898c22d9eb0cb123e0533d6190a5e90ba7ac3004191209550fff8288c3ede0c8535d4523d6100234c10fa88b70413225d98bfbac2554196a6b19068b82c5c2e2e0897049d82cec3e760ebb073d8341c1c0e173b047385bec2e121f09368c830049d6a324711209aae2f2eb0ccd36ec565d6ad6a16f93b3a9f9d4d63217170f9d93ad2fceb0c01064482554110a6ba8bb3ac25543ffe1f030bc18260c1906394504cd8366c17361f9b044293ad418960e4b06a58232c3e760dcb04d5833ac17561eeb0f9587d2c19f61717197c8f684d63208d10fa89b904ab820a9127cc85c243e127c892e328992c13620c31058f82ccc2e660d9f044985b8c194a69b516e083a44192a3cf2b4dac2f9471823bd4b8dac322411660e0b05d483172fd6b0c010550826843f194eb584aa82214ba7156b58fff87dfc19fe1ff715a282fbad56b756127109b624a49152b5873d85dec12760ebb0bb38345c122e4248ba5ac33741c060d030726512d619ba0a1332e8824b2d16b70351ca28266c17361f9b06258352c11960dcb0f9587d2c7b4250c4b39ac30dc1a6e5a68bd9acf6ecb7615b35860082434184209b8b99ac30043e0663358486838341d7209b906d0830843e8175358be482322aa6b65d9276a935e28a6b1f7b067d824ec3e7649358fe3983c2e26b0e3b1e309f362c26b0c89050b8245c5ce61f3b075d8359c2ef639b2b31ac300419120e3b0fbd923c2d46b0c8906ec825c41d7208c9245c939e2f86b0c010644838ec3ef61767273c956e43e0e0cbb05bd8cafad06b1f07065d82deae06b49692d4a540d62fe20e4505d882f9479815fd5876699f52dfab4169120a96a52efab0b393e6a834e2cfab6385228c87cec184e08e72b3c52f5613c61fd2b9eac3b34c7a953d5b93287ccac7ab43190600833742e760c270473939e41c1a090d053a839d4ca3159d59e8896052d3ab538904dc527562e0e08e71289939e4a71141d5920a94312fdab31410be18208cd8214ed58f9987ffcfba2773905368396c17260c4b0fe982f6c13c60eb3054a99a22f9ab08012d3882372d9ab095523ca8222c3e6a0cb51e0087e2c1b16178b068b82c5c2e2e0897049d82cec3e760ebb073d8341c3f8e0e070b9d8239c2df61f4d39aa52d5698aa0ab6b9aac23743e66665504b18358c15660d0f05d7832fc17fe17d3056d8312c10960b2b0b828cbe4b02a17a11e888253c9cf21f092adc83ae4448246b8b32ac200411126455056883b4413120db7057b8303cf412088f262a8d48c156d4c5586b491292e8ab0a99074c99ec2c8ab33790b8297e543f9e0a5f0fef99ba4171e0d690bd295d94df495f95ad4a85e848ab267952bcac3b34ee0967958766925628f2b09553f7287bc49a2a1f4d38ca9ea541b6e1fcf055785c14b52a17a1073283b348b296595864885de28b2b095524ca96656190a0a230fa7526564ae65724b8cac300419ba0db505da82bdc14be)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb51819824343e4e0b3b04135390e8f621f9abb21c25541aba0ab504ae5190e2dc20ab6bd21c5b842f1d5a438400831b468a272b938388f444e6054243849d838ec84315c438ff687ed419194c43854e95ce2e887431d2a21c3374184e08e71289939e41d32327907065c10e12aa0d350bc58f0041a2e093b06838261c15ce76e9067c59e0e18020955066e87d34e3060db505da8213c19d20a230b7082dbc190a0e650766830343f8e0c27049d87cec1a2e3c012b925c60e1d9a09553541833a412aa16e139ea8288c1cca1f4f22ca832141b16178b22ac5aa0e12aa0e8f264a8288c2f42098f39ea83214156a17352a015d20e1ad21f4d2afe5920e9cf2170d05118324410ee56ad0fdc9b472a1070a23043b5820e1d9a3053210c98f52be0717170f9d96c0a9e074e792dfe8944aae071f4d339a59c0e12aa08b31c8b96c0e2e76421924ea52c0e16da6cd4b981c21c4ca8a0b80b181c7db42dc2459cbe81c200414020d0106b089582ea0708dd051e87e0c9832099abc81c80441b9559038b829a2d2d2070c01064482f443e120eb6b081c212c1496094b06258392c1a960e2b067587bac3e562125281a5680e119a68b4b501c2554190a0c99050a914e44a254203987882e745c295c038f9d92f64c7094c03848c8386494e15403b90c92f62c8071f3b2201c5cec93a97803840087c8474c96803844285fba900750853f2c9d9643ea2485904685fff61172356125ec5bff617461f0aa7fec322411664bd92b92837b43eb97bfdb1c6828f2b7fb7455066e5aff611a21f510b8883444ccb163fd9c568c30287fb0cdd045987d8c11c60ecd277e98df2abfb4afd18999b5928bfb1f55066a827547c0a32650fed830ec1a9608cb04a5832ac7a225f98a77ec2554fefa4afd36b28c4cc2ffe16ed06429d3f295fb099b05cd87e6c18960d4b04658372c3e561f4b25be5d3f6180209550fc5834cc16860817070b824ec19760e3b0f838289cc6697f7d8faa8335413aa3e05193287f6c18760d4b04658252c19564b7d9e8897fa2e6fb1ef121be98df614460aeea1bec21e43e9a757caebec25543f16613506995d5f61272170d299e8227c2e0a68b530be83a2c88ba0b430bff585f6d8fa445d06d29a9f42df2667d209e92d7465f1667da9ea96a54cbb232f925de5a9f6103e55592eac8cbe490ba78d93e3ed05a480fa7ed4b63ec7c0c168653d520b496a54cbb217ff197c83694977a081f283edfb54bab2407d872d8256c16b60c4b072585d2c10d60d6b060d82f6c1236081b3ff652ef6111209550f9985be4dd7a0d29042a82e2417ca772d2f5e87e7caa6a0a95041183acc17b617db06258392c1b9609cb306e57af613b26f78b75ec3b341912473d046487dec11f60afb049d82cec19760e7b053d87d1c154e1fa705939cb64a9720b0d0fcf954d499b2087f0b7882e4c1c4242d93f5a87f4ca2b20b23058e8278c1a220a633cf083254be11473d92f6825ec16760da7060e87cc41c59533d99078251c1a8e093b059d838ec3ef6097b268c554f618020e7b05bd824ec19760e3b0f838289c1d725b352774504f618020cdd0b86940f41b6a0bb506eb828fc3e7e0abf050687f1c184e093b0f9d8345c78027c3d876695c92b87b09550f9987f541a2a0b151ac99b86413e60c2d0b99826fc51963132a81ec3004191253dd0bf0820442e9209370f9b85d5c1aae5bd90f9d82e1c3dce17171e009b472a7bb43dd0766940e287bb6ddd0bf78207c8b396ddda0ae9977411de0aef22ce5977612aa0cdd0fd1991743e760cfb06fd82e1c108e0d670f7385c5cfaba4b5d2dae834d42f163c01049e911741a46313306cd8392c13960c89074683b34c1ba0d2904649fd7419f2455d0be4828a43e120d5d05bd82e34828160dd8444973d417117f5dbbae93d74183a0d5ca7aec2974cd71775d864482de42f9209b9341a87c22b6bb0c8907669e6e296bb1f2b06a582e6c6266445d22ce5f57619ba08b3066182b0c1d8609c330ae9157612aa0a35069a8281419f20a91050885d42c2bb4c5d06445057619120955066e822cc1b960c4b04cd8c4cc88ba459d066182b0c1d8609c30477837fc3f16645d0f9d833ec98bb0ecd1abf89ecc1191645d95598300288bb09550bff87e2cf139685d84df9167290bb439d189995564f1b2099b06cd82e6c3f360c4b07258352c11960beb070d82dac18d60a1b0fed87d2cffd9639db7f687cca873b1eed0b86966741bfe17ff065b826fc2efe459d87669e67692b26f24accec322412aa08b30fc593a74893a0ded05f6825fc16fe6068a74ec300419ba0db505da83904167a0a0d0fe38289c1c4e093b065d83aec140e0b7b070b8221ce5b270b93e4c83ae2893b471d3c4ec30043e6e4ab9040b8385c122e093b065d83aec1c761f070bbd88db41d722d73396c51c7618020c89228e85f841022093706ab94304863b1f3b05c387b9cda3b095507669106461c20b1526805147611120cdd045991e6419860ac307618270c11de7c1d23f4928742ea21711068882e24a2b20d29071083b3462a94a1d840082484a2b208c1076697962f83b08dd0b9587cac11560cab07258352c2e9608cb05b582e6c14d60c3b06dc8f99445721f32bff6c7ccc1b726fed915c82004111217d521f682e443f22099105c483434170209c904e089aea87db08010ba889c041a226494a6f6d69b43e6575ed86448255416d21f6904645e7b6191209550fff925342dfe0e8b189983a0c13360d9b05cd87e6c18960e4b06a58232c1b9609ab067582fac16d61f2b063587f6c3e9632f9223682fbcf1b2616d0fb7836e4190a456d0b8487c248eda756d074a822545b820d9f0664835c4119230a739e0833ea8edb0801052c82c841d720b810683823041982093b0ba8998d417220cc916e05d5b64e02398d05c88b7028adb0e7b05bd824ec19760e3b0bb387c1cd4d9616dbb368b7041d2a0b910bea839e42ea1766d8f9987f94f4d9666d8f9983794f4db17d52d36c265468716a6d8fff83ae4137269d5052c93ec41b3e) (ReplayFast.packedGroup 6 0x5d592aac9e3649c863132b2f9c37d4dae66f7322ce826d41dae0af7052f85cfc197e09ef04df834143e9a0e8b3c5997564aab232f905119e364a5e66782b979c288ca5e7088318998266c1b360b9b0fcd8312c1c960d4b046582fac1c360bab05b5831ac14361fdb0fa5836e4c73a0863243c5bdced0ba0801044483a2ce6e60a8104f083784186e0d372f395cdce8b3a09b5057b8297c2e7e0cbf20b95b5ce2df25573052f9cf52aae74573057b9cf528ae7459d04da83b5c2e7e0cbf04df83a2cfce641738b829d20afce766730427579ce2e0a6e738fa6939cece6a312b3c818c4cacce77273055785cfc3dfe66490f8193ccae4e70cdd04599e1cc157a0ebd0fb18238c19c60ae3059b82c3c1b5e5732bc39da1ccb0e70ecd24ca5a1ce18020cdd3181826d41b6a0bb5076b82bdc185e0c41069e82cf42e0a1f4d21d994ecc16860a0d3b998309aa76709bf074599e0a87671f03050687f1c104e0c2705138389c12760b3b0f9d832ec1d760be7060382f1c16f60e17044387c242e120eb904dc82764c56609bf189982e6c1a961f2b197c8288c827962b384aa9c2e42e661745062c970f41d6a0c55042a9a50ca21178b3b3a18871413360b9b0fcd8312c1a9608cb06e587cac3e9641d4a799dbee4ee671f3b3e1e55cce117e737cb399c322411921f7b047d824ec16760e7b053d85bc4e5b14333865594f5411960c3b1f02534ce3ffe494d0527554ce134a5768b299c222411a234c11412564ce10024e6526f482e02e267174d2c81544cef6420adb10e896752fc674c5518998f8c43fe14e3384aa822cc3ffe7c330fc582e2c1316080f0f9787d7c14fe0d9f2f81829caf8670955045987ffc9aa6080f0f9787d7c14fe0d9f058f9884cb606421905a182b843ec21f3b071d834ec157642790fdd833ec150e0b8705e383a9c13ce1717049d82cec1d760bf50ffa835b43f720d0704a38205c14f61f4706739074c142a09150fb79484c14e541d38f99822cc3ffe1fa325a999d4c3ede24e510a29200c1b960c4b06b5828ec91a609b307398304c1d660933055198c8c112608d305488202c2f460b1d05265234e12aa0cdd045999c0c14e60c353ca185d4c12661f250709962e2cea70cdd064c87de41c4658b9045c52d4e19121fff051187dbc193217793af182f2419214d53a4a9825dc1d9e0d1f070f8287c2dda4279210c5254e12aa08b324298373c16ee099f054f85bb484320b430fb0838ec1a76173b055d8fbec12760b3b0f9d83aec1a0e09c7040b8381c19f61717067385ccc538257b9060998c441d694853860083374116616ed29c985fa43fd2082f059782d0c11720d070f83824ec19760d17070b9150c16655393b52c87cec3f760a8705c38359c9b270b43057087d8414460c0106448337411664a93067287b9419ee0c4904b787d0419320abb1f7d87de42ef20ebb04698324419ce3ab2a549c322412aa08b30fdc9e24c1bda0bed052485dbc12ba0a15064c82734cb29789386008322412aa42790fa082f443fa21f89043b8285419324be90fbc85de41a8e0c91059d8248c1c460c171cc282ccaa6271fff34f1823fc101e1f2f0faf824fc14fe16ff06cf82c7cd3720b430f9d87eec19f61ffb054382e1c178e171706cb87ee4d63244132f485984e102e0e17049d832ec2ece1f0727d88decaa42727170f995884e17b61fdb061d8312c1a9608cb06e58252c195652c2a209c322412aa0cdd045982854193217790fbc826e41a0e0b070f83824ec16760cbb0bb38351c1c2e75e3061a82f2415d20ea92ef1829cc2ea65db8aef1c3004124629732b5c5d78e19120955338183ad4ad7217953a9a5a78ebec634610f819078c14464f22a0f1d7b8c14466d62af71d538ce5c6177f0437820fc10be44030f9d833ec53820b6d22ce5cb8e12aa1f8b0b769338c105e24453fb185c1a99c75ba3051192a8aa9c70c0104aa833741b6a0bb504af826fc3f1616ed05068309cfec71f3b29d157d8e18020cdd1e888288c9e466d6320b1836d4176a09bf048f82dbc2dda0b43064c826e4b0720a0cb6b1c255419ba08b306618270c1bfe171f047782d0c19320a1504dc8f2543ef1416386008322412aa0cdd383185fa41032082f042093ae41d9e1f4f122287e2c2dda0a15058385c1c16761f3b0bdd8361c1a8e0d6727fe85de44a0a09cd0be483242e0c70955045992a8c8f461f8b06c585e2c2efe083f042f94c8c14e547a3a1d185bb4b74750c13fa087cec81d253a386b383b349ff943a38644825541166177f064f820fc10be16ef22018285419322a930f9d99c0c150e0b8705e387ee41d6a6a030fbc85e543ee608c92e8285f243e066eb9066252a8e12aa0ab5049a9328c2efe0c9f041f9bc8c2ddd4ca38644822cc2dda170d286087cec170e1ee72f9185b943dca0db3070f967a412dd5f23876692f62de472a9314e053c8e18020c8905e887f44191e0977043b82d0c19326eb925f454c8ec8061716b191c2374760216fd3dfe5748e3e9a4ec30444825543ffe7c230625826ac19d60beb23e18f44414c2094b05a58352c2e961f2b0fed823ac7c0a17d5074a822549bda0b891ea987dbc142a0b1f0718957a2f84709550f9987ffc10960b2b0bb582f6ca5863e0505e587f2c64ca0e4b0ba5826549bda0aeb040d83acc3ede0a15058f825cc75a547c38644825543ffe0dcb071596a1449ca1f511a60821b43ede0a9104c89aa24a1820d15050a87cec11920b1f0bfd8d64c10ba1fa904d885fc41c62093115d053b0e3ffe0bef275a87cec19f617fb04238365c144662c30fb754b0e7a2248f4b161c322412aa0d151ac99bd0c11920ba3042e825443e1617530502838143f520d7906ec826e415e20d07049d831eade87359305a99950aee871f4d06b49b592ce871f4d37ea51d0e19ba5471358c9f1c47df54b43866e939e4121a0e0d075c821d4dcf15d4386368f444e0e27b392cc28bb12ca871f9d37fe5150e678a1732bca1c322415520cf0b4a1c3ab41ba5494385a1820fae287761905995450e3e06))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9553fbe82d3c19d257792c4a9f02a88770cdd04599fd6c117a0cc3056183b0c13864ddb10e28905412aa23c52dbc9df5416720d390bf782e7c2e3e0a19052c9896c172a08ef0f828285446c21f78a6edc255412ca1f4d2f6d87c0c728a7f7d072797fa419d216e1206d85fbc110a7cdaaf6dc2554fefa0e4f06749a2d4168616e12d4a92b6c81b66802a56dc393c2dc25a95206d85fbcf9b70ecd309a954f4e1721733396c87c24112616e3389a914d48b567c8905cf964cc2e3d40dba50e90c2afeb70cdd04599b56c157a1f63047182554bab60d4f06748359495720817049d838ec6a460ecd2ebe5756e3e9a7f7cb6addc16cf8b6713320ad83b34c70a1f3b06138300412aa0cdd04b295c54d189415b86008255419ba1735045a8a7043ef6093b0fe391e6c1b6a0bb52e2c8f444129a5a94b12dc2004980608dcbe2dc255412ca645b045a833a4f73629c0b22dc2554ef160c8507669efac14460b6eb82dc7c0c18c621c51ca28255412ca6b9b3bc5926ac19d27f7d3dcd51e6e9d566a88bdcdc213cc6966a88b5cdc300412aa0cdd045a832141d9a7beb06da82ed42f6a0b6f3782820348bfa65330fe38309c8616093b0f9d82a443ef60ca7187093c543f194e9b86008255419ba1fff0bf487fa4183209570bdb820bc165e1f2f075785ebce93609650bb69226ae937086f074582db412aa0ecd384d83994a7e5489b87669c26e12aa571b0445832d43f16178b06c5821bce7e64558ab8dd3fac10de0e8b0b8282554bfd67c0b071a82214190a0ccf0fa79c46c3e06411b0bd2836941d4a4eb907678373c2dc23f7f055c5c46e3e9a5a950bd09165282371f0318998266c17361f9b06258352c11960dcb071582fac3e561fdb0fa58cbe4ccda0ecf31c287cec2e0e0b47043382ae43e8a08c50bd085b8418620e8f0bf89750c1362092f0be697ce2bfd70955067494fca9fd7170504aa82d0cb32a7ffd35c55efae18020c8904aa9bdac3dc217e10ff08204418221797072b8335c13ae0e372c75824d4116a69eaacf5cbf4c14e569eb86fa951ac9d5658990f9d82e1c114e0ea70f7385c5ca5d67aeb067c91bae14460d56bd75c337411661fa30fb9835f41a4552eb84599b3ac895670b93455829cad9d70817070b824ec197617670f838289c968558ebb8998c7943e9a736b2755822ccdce21f3b2d528c382ded7776b346253dae714a30e0bbb5ca70497b216fb0f9d83aec11ce0a17044b99b22e6d70c0106449f1ac19a20bd10418839241c1e4a8b2ab5c255412ca0b433dd285ccc3e760817060b8245c1a4e0ea70b8b824ec16760ebb071d8369c2ef65a6b38d5986aab4d7170d264582c3414ee08b317e99582414e57c6b84aa931ac2f2e43aaa635df6ac1c6e546b84aa8259416867ba50b9987cec102e0e1706b385c5c12760cbb0bb387c1c144e0955066e916e4116a4eab0486838341d7209b90b81833f4137943abaed5956aafb5775ab2ed5c25542e6a47a525ec5d6ae12aa55abafea82594918945ab86008b85c191159ab87079640ad3570e372c81526ae5382778ab8d5c5b841d6e4218b0d5c300419120bd10be882c241d6d4eab86008322412aa1fff22e585f843fc20811060882d241cae09d7041b85e0410921f8b07669ef643de20b433855512ae116608f30fb982a32d15708b307059f4aae1577f2b282487cec1d4e4c42bf95c22ccba5617670fb38239c12760b3b0f9d8205c154e1717059985ccc9e32081305399f4ae14160c4cae95db72cb886452aa695d20e461c1752b86819bb443f9a080ca295c255419ba08b3254587d34991654190bab8288c110a0d5721158204c14265bcb04de8d3ec17b21f3b042385c5c180a1ff90585829ca845709553dd285ccc3e760817060b82e1c108e1ee70b8b824ec167641b906238269c10f60d4706d383614179a320f0758838b49a0273e9049a85d72b7970cdd22248284c162e09bd059d82f641c061f8706025b72e2e4e08a7049d87cec1a2e5b4aa2e5c255411661fff2f6587e2c1716098b0faf829ccfc321716af65c322411665d4b39a592d2ca6960ae50f728397c1d9a093924a1908641c760d3b055d8fbec12760b3b075d87f1c1cce08170fc38339c2e660955066e8284c137a0e0305818340cb8b21fcd0fae87d34116a4c8b040287bbab69734fb22249ee92969717cf21055cd2ef486534bbea598d2e5382434bbf0c833eafa970ecd24625752e3ffe1f5f3aa55352e2dc20a4ebaa5c2d0c9f164218b2a5c5cec7e0a644abca5c322412aa08b3075a83854142a0915046485ee414e6095112595392e2df66a89075d8225cd631464b873d82dec12760cbb071d85d9c3e0e4e7934ea5092e3e761717358c5712e19ba08b30bb38345c8e31544bb08196b92c8970cdd0459838ec15763efb049d83aec11a61753040b8339c137a5c41053953e2ead1a0e3abbc5dee2cb71609b5051795862f71716e93c0556e2e2e0a6b8b860083374e416768b06da82ed41dae0af70b9f9e62c129a57250f9d8309cb8b1798ba0c583b34ae4a1f3b061396a542f427704a0c5c7c0c1d9a57250f9d8309c1019768b860083374f43217e90ff483b3416864cf8a545c7d34f165728b84008222415a20ed12c845f22e3de20aa504d29c42a991708dd0f99835a4fefa7743051199c2cfc163d1105258252c1c960d4b05b5831ac3fb617c306dc9042cea05670b846e8372c1896086b06dc85f0cea0616fd04118ea4a86171f55066a8f81464ca17db041d85d441c96174b0f8882dac14d60db921f65c42e2df253130bd0938ca821716fd31fe5f82e11a21f511a60834442e22099115d05982e1a0e1f07049d832ec2ece0e1733345c82e3f9e0a5f2fea9082edad24218be05d8fcc9fe6740b052f9e862e817640b04df9e862c8170e8b2c059e02e185e7a18ac05d202c197e7a18a405d402c2e7e7a18a805de864136a0ed7057b97fce82e616e1042753fce2dd20a5706db87f3c145e0aaf05d7821bc1d1673f38b7094fce82e60e8eb1f9d61cccbe60c2f22ce577cefdb2) (ReplayFast.packedGroup 6 0x1fff304b83b343efd60978fff97c5c1d9a1ff6af8bc7ffc9f4e1f5f0b7f83a2cce2f0c8904aa87ffc95164173052783994f8ce791706d283a94163e0d9f2d819192c3e760cfb3af68dfe2f22f1fff051187dbcdc2e75ed067d82bec3e760cbb047393c0adc2f1fff390b9325486664169197c9a85ca0fa0beeb50bdf0d4cd5a41c0b90bc7c0cf3d952178fff9705ac42f1fff05e99b05cb82f0ecd041b5b05e191208b30fff9df9c16ca0ce5057287b9411ae1f770be78397c3ebe0adf05ef831241b6617052f535df9e1d9a09550fff87dfc19fe1fd70ffb85cbc2ebe0e3f135985c14cece0ab5061a822d495161fff05a19392cab8250c13af687cec149e08470b8b94b9a83cf0c010fff82fbcb8ca17330599911242ece093b0683826e41d720dd9387387d02a5cf0c010fff9322c17de5c650b9982ccca1ce1f410fff911242ece093b0683826e4e1cf0a992f485439e19ba0e5106ec83ae41c0a0d0705d18380c12765c4ab3b3c7ffc9a661ef106b49f19cfefa4a8b3ba187c0c9c966567358c85c5c3e765d39264582fbacacf0955045987ffcfe8255c1286087cec150e08470b8b9e99c9916646705f783ad4b8ca0c5527c485ccaf4cf1fff05aa82694f9160b1f05f79e52cd8ce08b2be33c25543ffe4cf4b633d984c2e660b33060998c42c8cf095504f287f54ba455867871d85cec1576093b0f9d83aec3f8e08170b8b8339c8e854fa7bcd39569c1d9a420707338359c12761f3b071d85d9c184e63a784aa939e4da76090d059a95d1412ea72f0aad3d2a2c2dc2482706275e69e191208b32c138339415ca1ee50624836cc3e9a5ea784aa824e4c44e083f07459829c3dde0885241385e3cf4860e650b8683b34a4321f3b0fdd82e1c3dce69fb066e87e8cedd20d230443829f416fa0ebb071382432c14f09552aac97564bd8e178f067485c34f64e32f9397991fa2f64f41693f6a8396c12b60b5b06258392c2e96086b06b58306c17b6091b040d825542f1e7a4307328255465f247e90511825bc1b720c8531ce83b341b4a0ea52a218387c153e1f3b35019192c3f760b87235887c22c44f095505e987e2c12ca0955241393aac2f1e0ce9279c8321493f5582787669c09ad04f09392413d7b1ca08d702784aa92b1cdd8d60278644825543ffe095f051f824fcbc0e49c70427833a42dc20e6507669dc143f8e0c270513824ec3e760cbb0fbd8345c1ace30e105bd8f0042eba72d922b887c22938f09392823835a4c38f1f4d2afe9322afd8f1f8b3df557b1ed18e76c6b763dcf5484064218bb63c35a4b58e0e7f0fa6977cc99155ac7a2638cde4e58d4ac78b9a98b1ae58f5cc70fa6977cac58f0955045a93c94980d5cc784aa9dbec3f16096537b582534991544c7856f9dfec3e9a4c8ab463c255411ba1f3304b18358c2ec60bdf06bf9dd1c83ca6646bba3c2554114a0965063287e9417fe1f1f0bcf83a2c112a0d690fa69a51c7a22084b05258312c1c960adb0f75820cc17e20bc4b4a3d512cfc16548506e582f2c18960e4b059585bac15d650351092954cacc8f0d6931238222c1d167a1905ff8a70486964e4ab123c2554a97629c13d0c87e2c78020bff0b8b87d342f4a51330f9d87c0c2e764219245d5411e18020955066e91a1c1b6a0bb504af828fc2e7e0cbf37829661c2e0a5e0736c398e1c12ca4586b1c3c2554bfe609bf0fc59ae2adb0f29c10fbd824ec3f8e798722c3d7fcc137d7987876697162b30f618714e087dec12761fc72bca5861e12aa170506b487d34fefa55fd04df87e2c12ca798aa343c2554890e0bdf06bf87fbc110a6487210c85cec3e760cfb0b8b8a704e90f3c012a43c3b348a316487b8439cf52890f08dd0f999501cec0e1f433b835c21e12aa173514e0833ec3e76173b0473939e49f7177078644822ccaa0e0ded05f6837bcdc0e750731839dfec2efd630784aa87e2c1686096505ae8e384df71750787669eb62aa0f09550b829781ce7aa0ab50b9a822d453820cfb0f9d9430482e65cbaaf03c3a2caa756e0784aa822141bdd7607a10c838ec2e76093b0f9d8399c2e2e0ecd26039081c78026384a103c322411660ded05f69d90a980f0955055a92f62a80f0c8904aa822cc3e920ce50f7282b7c18921eef044299fec2e0a77fb041f82594aff577fb8745905caaff745cb041f59fee2e0a0d6904aa85c343e9a7f7d20b9820fc92861f8b04b295704a1825c650f9d85ccc3f760b870f739ebacd3f771fb24fdc288c12dd71fb867c87de415320c90a0fdd1bec10da41733b7d5bbee1aaa78392c845dbee2ffe09bf06ff972ea8df70801044482554f4f608690b9a822d453820cfb0f9d85cec86f6089525bd8c4cc1d0655bb04cd82e6c18960d4b0615838ac17d61f5b056d87cac3fb617d5295d8205417120bb1060487fc415820d30a5bdc5ffc137e0dff05b6972ea86f7557b189985ffc137e0dff373d8307aaaf7099b06cd82e6c3f360c4b07258352c11960dcb07158272c3e561f4b273d5b9ee84324fb8a73ddc1c47a221fb105d89f514a0897a7b840082224b576313307418266c17361f9b06258352c11960e2b055582fac3eb60adb0f9587f6c3e96379139dd87ec417620b8105c495eec2faa55bb040a94aeaaf771f3306aa82a541d8a28530759835cc106573bb8400830243fe20ac105c082c84eb760d553f325d6ee7c4a55bb844487ccc6266099b06cd82e6c18960e4b06a5838ac17d60adb0f7587cac3fb617d5174082f941d66213305c456aee2ffe09bf06ff82db4de7552bb8f9983acc2fc60e930419572ee12aa6f3b045a8a704a9770cfb0f9d85cec11ce4219273c922ee1d9a6d3ab85dd1464c70a1f3b06138239c9cf25504b79ddcf5484320abb075d8339c9cf24b3b076698c6484314b3b84aa9a2a4ea760ecd31c287cec2e766d3b8600988ec19b9753bac4a82552aa77088b0faa8335413aa0bd51f028c99417b617db0fed830ec18960e4b06a58232c2f560ceb0f758252c17360cab221d837fc2ffe1f4d2e1d588ee2e0e0c2704739ade2b877)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x572eb057c22cc3ffe0bb3059b82c3c1bbe732f057f55cbe3dda5e073e1751cbe965e7b2f85eb82fdc16be542ea597c33b4941d732fa69787bb4da5e612f2507830fccc5d6d2f84da938ba9a5f0c4f042782db4941d652fbdec92f3cdc5e512f208c9e0bc9c5e674ea897c5b841c9d612f864485d2410ae1eed25075b8be2dc20d4ea717c375c3dee0abf2617598be16fe542ea317c24e4c38d7a2f872f95d3c107d6a2f86fa85bb4989d722f8b8687d34a19d622f8f7685b84941d7c2f876685c34a89d6c2fb467905c2985f60270f768213aa85f1fff0bfb9cd3c14fd782f8fff9352ab05f0955045a9a65c5381702f93599313aa05f0965047693bdc8432173b212593e2a9f9f0955066e87e2c2dda6bcf055e9cf3c95716bcfb1e795d3a979f16e1075b5cf3e941e4243040b58f3e2dda6026a1e7c7ffc14fe574f0bbf5b73ebd7217470fa3824ec167608170fb382c5cb0f169cf84aa87ffcdd9e093f053f85bfc12ca08ed26275bb3e16da4ecfb01393e9aed9f0b6d3cd355b3e18021fff06a082d043dc21797066b820dc1c6e17370b829f33e3e9a170d2c819433a999f0b6d3a67d283c12aa0ecd210c92b1c62f158cf87669abdad19f173b0f9d85c5ce90d50cf86449c53c8e9e0d4904879dd0c1d6e1eed332755d3e2dda4fa6b3a7c2db49f4d474fbba19553cc69e097f05bf9cd3e189e1eed27d358d3e16da095537c79993c1c9e0ce923279d13aaa9f0c890ba4824dc3e6e08570f769193c9ded714f87459793c191e0cb705b69713abc9f0c893d2783524121e16ed3327d283c8c9f17a12d4a5e93e191209550b769713c2e9209370f9b9283c12ca4eaaae27dbe3cff1e5e06a627d3aac941d744f87669513e19ba08b325078330c15860ec304e199e3ae09f1fff047f82bfc14fe4ef6bfc7c25fc16fe4fa6b7c7c7ffc3ebe0edf0bef92b5acf1f0955254587d34c71e096507329dbec82e60e4eb1c7c2554bd1e0e4f20b99dd0c1bfe1f030fc58288c11de0c850644823bc991617ef322e87cec19f60d673cdc57a3e12aa1ef1308792a3c65f21f2b21998352c17363133294752a3e12aa7c8f2947c37fc3f16650f3f075f23e12aa0a2304779b83cca1e0a35069a9b43c2fde488f0f9d99c3a911f0c890fdd82e1c108e1f79067c9c7ec100a17c90b9c954f43e11670f86bd9783c3e1217093ff49ecd474e61f31047d99ccc16761f8714b65b43eaab25d593c6c94bccf8f9650f9abf985744f2a1f7b067d824ec3e760e7b249a5843e12aa0c853f07c288c11dd5e0f84ec8ce02dc1f095506d283a942e3e0b9f050a832644d0277690fbc5283e19ba08b30fff93bdc1cc61f6304718338c15c61fb3059b87cdc161e1f0f06d78377c117e1eff057f85c14bc0e0ecd04aa957dc10d20ab50b9a822d419d24bd906a787cec2e76170706138219c142e4ab9399a85e94b4864cd9043f557de12aa71f704b2975f41a9e0d690fa690ff2e3ef17ff04aa905cc1a9e0e6539be83214c6f94ef78fff9765ce5ee0b65066b823dcf1ee175eb57bc255412ca51b6b97bc7ffcd9ee17370b8782f7cf1ee0cfeb67bc7ffc91ee0e37070782b7c3efe78f784aa97264b8065ad6a47bc7ffca0ee088b07458375417aa6777046b82b5c19ee4ad70faf59ddeb4ee657729bb82554e6ee09653df55cdde196e76faa9bbc255419a20b9705db85bdc191e743706749756c1d6d657784aa822d4166a4e7728bb82edcf7d61faea8bbd79dc19a20b972ead92e5abcef7beb065b959da9cef16f73df583afaacef7beb0fa6822dc111e5c3aad3bc25543ffe1fd7041b87fdc101e172f071f85bfc168609652d6b9619c3e760cfb267a87ffcdc8244b72ead8293aa0ef6f570b828300419121fff20db825043dc217e1040882d242f2e0e5704eb820dc9b6e09553edb8399410ad7db784aa905cc12ca0cb6a6dbc2554a36e0cb720b98215c19d2433705118355ce0867442a8dbc255417a67ec6a0dbc7ffcc5ae77370ffb8203c2e5e1f5f071f824e4b5ae1f3b067d85c5cc16e48b705e99ac6416866e412ae0912dc149e1f4d26459079a896f75ed0f8485c24a3ea79f4a45bc7ffc2dfe1f4d338b582de12aa1fff04b2839942dfe417305275dcde18020c893b6b8334417a217d104a482edc2dee1f810fc4934da866f74d90b838309c11ce4b42a69bc2554f86e0869055a85cd419d20eb720b99dd0c95160c8f0f81943043e760d670b8b9871c14ee660b351b824ec2ece56ad28415a8de3f8e0817048685ccc9e321fcd3b215f0de12aa5bd7064787e2ce86f095504b283374b13231e50f9d8359c2e2e30e10bae82d0c67f20e0d04868cd94102e0eb904dc824ec2e060cfd3f9c56f5e12aa5dd70f9a8f0041a2e093b073d905ccc3555dd784aa905cc1d6e0e650484839ec12f60d7b05bd824ec16761f3b065d8321c2ece17bb06c385b9c3e0e6482bb6bd2b5cd5ae09553cce87cd4e1755ad78b9d9e95ad5af4ac704aa52b5e3eee17cf072f93e9ac5af08010444825543ffe0c810540827841bc20b97046b87f5c958e09552e4c82554f43209650732822dcbce61f96b7abc2554120a08b5065a820d41c6a0b3504aa87ffc12720c8526ab9b95c19a217970fbb9c2ec3fed4d578400822243ffe0c81054087b8413c20de105cb8235c3fae68c5045b979cce4f21f96b72bc7ffcd4ae0e5705db85f3ce176172ebd2bc309c11ce63a6b52bd2a04a1061f4d362b9115c82e67c6735cb9a09ad8af4057284191bac88ae6ec7338b5115e191208b30fff87b9415ae1f5f0624836ccbd4d40578fff92e5caf2e0ad70faf9889c107d57978fff96e5c106e4d330b7f56e5edd8e6b97bdf5832da972f0c890fff82524101e6903180a8323abb2f1fff04a69565c1d9a080eaacbd885c2e0a1fff2f4b83b342ebd6997867d82bec3e760cbb04738944c9cf24fb0af4bc7ffced2e0ecd067f5da5e3ffe4697076685cba8d2f080104449485cf12e0a8104f083784186e08b7339a939cc1706313304cd8312c19960dcb3e815e25e3ffe48970766838fa912f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f650fab8335c11ee1fcf062f8297c16be175f046f8337c13be0ddf06fa82554c45e0b8f5f00b04043fbe16ed0fc58259484164a0ee080c2f4d6c02313343006f80612aa08690b9a8a70419f617050f9d97864eb5db60184cd8312c17d617a50b82835a472298601a581821b4941e16e105c7831b4c1060d5ee500c7ffcdffed20105b687cbba4031fff510082db4106da2018fffbf00416da080efe00c7ffd5802093f0f9f82afcdefdac018fff9fffda8020e6337bf833fba8031fff780087dfc15fe0e3f06fa87ffc11da16ff0b8287ffce0de0a4f3c1791cbbe0037aff0fb6837d42e0a779f06a785bb4e0de17febfffc7ffc16da08feb7ffc337491fe5dff045e832f42e860937048782cfc13fe737f072785c14e266512f3657577fe9bfe0b2f2d3f537fecbfe0a2f05d79dafacbff0c0130ff85d042dee170f39bf977bc979e4a0eb0ffc7ffccdfe0cff071f824fc1bea704f39bf9e0bacdff5cff2d7f9ebfe117e6f7ead7fc3374defe0abd073187bfce2664a0f39bf9b8bab9ff09d7071b85cdc3e6e68ff0b8287bc4d0de08cd331f5a3fe9efe0856a47fc7ffc3dc20b97052b87f5c146e0b3737bfc5c14ef3d4f7f8fff9cdfc13ae16f70517830fc1c7e0b3f045f909fae6ff09552a3f82294ed7e4d7f070782594c0fd4d7f86449e5fc2e920e37049b931faf2ff08b30fff919fc2e8608730639823fc2e0a7bef2f0387c0c12aa09650fd2907ec173d467fbe3f9a9fcb4ff1705269f5a9fe12aa427f0f7f85c1412ca71bea13fc5c14de3d7c7f8fff87dfc14fe4c7f8b8289acce37d547f8b829dafcb0fe3379343f561fe12fe4d3eb43fc7ffc80fe080f3ddf981feeff60c8ea03fc22cc3ffe6bbf0639824dc11fe5e073ddf905cc1bfd7bbf84aa87e2c9d7d6bbf84aa822cc3ffe71bf275f87e2c1716098b057f820dc3ebe093f053985c5c3e76173b2d0190864e09d71bf8fff97afc106e16ff06fa95ebabd7f4baf065b905ba9d7f0bd32b5f5dafe155e4e9aab5fc7d3419ba08b30fff974fc117a1743066182b0c1d8609c30439831cc126e090f047f9d9bcf7de1f0306fa9e2cc1d9a573f060082554116a4c070f9d85cec2e0e0c27210c98cd2ae7f473f28a198e3a8e7f4219071d85cec12761f3b0733833ec3eba175d381c83222ba7f4d3f06b49e4fa9a7f1fff0beb85fdc14fe0b7f3bcf5e4fe3ffe613f06eb87bdc127e0abf264f584fe3ffe563f0f9b87c3c3dfe0aff345a93f3aac7f0df5231f598fed3564c9ea31fc7ffca47e723f378f87dfc989d723f871b9313aa47f0c010644825543ffe0bd10be887f4410620e4904a48203c1c1e7bef3fbe9283c3e0617a129ef82694154a7f9f04bb82ddc3e760ecd29cf9b73c3f760a8705c39717c116a4d92a9efd18bcf1660a7736e783b3416ee170d0511821dc93be54853a6f96a14408a665ea4efc222410960a4b04a582d2c18960e4b06a585d2c1b960e2b05f58272c17561eeb0f95823ac3ea26bfd306e9e00c2e520c951e729e2e4b21174dfaa429037c1bee5f390bd387e9c12760b3b040b87d9c162e5068a06fc200411660c712c849b97c12ee0e31049882e04cabe0b2b06258372c3ea20a913d74955ac3e760813069383a9c2e2e0b0d2cf55957e11125fe905c48372c1d220c9506259ee2464ca176b0b7585cb4ddf56e5fa5f48244c1a8e68b90b995997ed0be0c0904a38351c18e2093b059d837dc2ece0d17060b941a2b8bf31e5202f87cec1ace171727b58205c127617672d375a17e14465485043b954cc97d20976a02fc239cb4dd7f9f84d282a9412ee6a5905bb5de7eab3e0bd705fb834bc187e0a3f073f835fce266674ea9cfc33741cce0d67049d87cec2ece0a1738a199612ab3f0801234f8360418ae09b70617822bc135e0df5311782a3ced3e4e9f05e99a8ba9d3f706f0fd75da7e12aa09653bd787eba8d3f08dd264f820f41a6e0d0f065f837d416da4a0f049c85b84904e094ea64fc2004de3e088105408235c1dae0c373df787c0c1bea409f281782552813f08b73837988bc3f2d6f1f99bc94c7c3eee0e5f04af9ac7ce26677fb3d175ac7e2f1e0df50f769be3aa63f0df5040082224b83e0981056883b4415ee7bef348f82adc3dda464325075a47e12aa561f045285e94154a088f06bb87e2c2dda654b210c9283aac3f4a1f06258266c6266088f0b769633a943f0e2b3e0f821b4941e17a139455f07e1ad21ff0ae0fd507c136a6bcf2a37826faa83f76cf04aa97fbc3f163c01075f85c5c3e76686f0b9d90864fb5e4ef6aff7db6bc941e42190b9d87cec19f629c12a435efbe18021fff27379b7bc2e820cd105cb82edcf99e080eaef7c2334b3556def8fff9cbbc18ae09b70be7830bc1a5e172f0657836bc1bea6eef0b7687bb43f5e706f05475bbbe12aa4a0f2d7787ebce0de0a8f06749b0bab5df095505e982594d45d72ef866e87ffc99de08bd051b8283cf99e08fea677c7ffcaede0aff0feb87fdc127e0a7f3077837d4fede0bd33817583be1bea08ed3fb7c7ffc2dfe706f0527994bc8e5d576fa5b782f5c17ee0a3f05bf837d498dd4b6f840082224e2de0ad1076887ddc15ee0b0f34b78223c1d160df53a67821b43dda4b54b4b7c5bb41bea74ceb8b7c2db4ae0671333f37505be107e76fabf37c33749d9e0abd3917539be1cae56cebb37c22cc10e60c73051b8283caa755a6f866e934ac3e760ba7050b9ee9469f644b522249d4ac13794c6fa4379c1bc879d546f8fff87bdc127e1f3f38379b4bad0df652f3997521be16fe7b2eb837c7ffcef5e0bd70697828fc14fe0e7f05bf99d3aef5f33792bd7c7ffc975e17cf061785cbc1b5e4ccea5d7c2004111277fb04f083784dce57daf8fff936bceff56daf8fff936be16da0e3ebad7c7ffc941e086d2cd782db43ebd59af8400822243ffe5aaf04c082b441da209890ffb9a3c4156e582f0b76839dc111e09a53f1956abe3ffe72af05b685d7ae55f1fff05b687f5c1c7e0a4f3bfd9a73ad95f0955045987ffcc15e472f0439831cc146e0a0f066f823fc19d2) (ReplayFast.packedGroup 1 0x1fff458085ba41cae0bb705e785cbc195e0daf37bf62c0611121fff5e80833441312179706db87fdc141e0b0f37bf6f40611121f330fffb280416ca))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| neg 54 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 100 ||| neg 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| neg 54 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 100 ||| neg 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| neg 54 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 100 ||| neg 103 ||| neg 106)) (b8 : f 8 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b54 : f 54 = true) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = true) (b100 : f 100 = true) (b103 : f 103 = true) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 77, 84, 90, 109, 113, 144, 169, 201, 207, 213] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| neg 54 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 100 ||| neg 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 201 ||| 2 ^ 207 ||| 2 ^ 213).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h77, h84, h90, h109, h113, h144, h169, h201, h207, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b38 b42 b45 b54 b56 b72 b84 b100 b103 b106


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x10b020b4005a1fcc1ffd83f301f34379a0bcc03cdc3b981b9a05cd0ce604e6c03983d9a0ecd03660d66f0566016683ff43998199b03fe0dfe82ff407f83bfb837f017f433fa04cc08cd803307d341e9813fbe074c1b4d05a680d3075360d4c054d04a6807f07bf7077e00a6879341c980c9b0d260526809307137831301134109a004c1f8d83e301bf435fa078c1b8dc1718071a1d8d06c602c6c131815fa018c1e8df83a300bf439fa068c0cfd86a300a34391a04fc0c8dc091811fa00fd0fbe0046c1ef83e1a0f0d03860d86f05860186874340ef836fb068605be8143406f83afb8243078341c1a0d7c060d815f025f41418041be017c0c0d02068203000361ff40ff503fa86fd02fd701fa0efa837d40be833eb04fa00fa87bd03bd781bd079f41cfa1af40af580bd073d419ea04f408f5c01e83eea0f7503ba0dbac06e83aea0d740575fc12e80cfa1a7d073a033ac34e814ea0a7d013a013ee1c740c75023a821d001d60fb407b50dda80ed076d7836d016d4336a09b401b583ad071f418fa1ab40ab5c08f8396a0cb5025a005ac1e68366a03340d35f029a049a878d41c680c6b0d1a051a808d43868086b820d000d43faa0fd407d586f5021f400f83f7bc07a83baa0fbd02ea0ceac13a80f7a1bbd0f6a076ae0bbc1ad5056a80b50335604d408d5006a01defc3ea81eaa07550daa05aac3aa81aaa055504aa00aae1e540e55032a8295009561c540455042a002af0ede06de87e541f280f2b0dca05ca80e543b281b2b8265006543d2a069405bd866f06a541528052be1c941f15078a826f006f60d141ebd028a8245004570f0a070a818541d780d7b0d0a050a808507057830501054102a00141fe583f901f9437ca0be403e5c3bc81bca05e50cf200f2c3dc80dca1ae402e5fe1abc08e5055e803907d960f6407650db282d900d970eb206b28159412c802cb0f32073280af40cc834cbc14c804ca1c6506320e5ec08c810ca00650fd207d2e07a41ba505d280e9076960da405a5065e0cd2f8269006943d4a0ea406a586a9012f4154a02a41ca5c1948117a04a504520052c3e481e4a07241b25e00bc0b250192874903496092401250f1287cf03897079e0d12828940448384b039e0d9e830901097e082400250fe283f102cf6033c1d3d069e814f024f7009e03e286f141788078b0f1e071e877141b880c7bc0b88338a09c500e20f62c0d88358a0ac501620e62e0cc404c50462868f003161f440f4503a2051ef86d1008f4168a1c3c1d45815102514028a1e440c3dc1c88087a0645041e0d22c1488048a1c440c45e04440845002287e101e16003c1fdd07ee86e102e1701c20ec2836140b08130b00c20f4283a101a17f0d42054280a143908190b02420442802143e081e0b86c102c14060a0d04050581f7004143c0a1bdc0e05e06041a0505028081070160c0404050402800103fe703fc0dfc80fe41bf013f300fc0f7c82f700f77c3bb81bba05dd077c037cc35f015f202f90e7c0ceee04f808f9007c83de01de61b780b7904ee0ebcf00ee0f6e83b740af012f300bc0f3c839e40cf034f3829e009e438f20c780479821e001e43f701f73f03dc0ddc82ee407703b7306dc036e866e41370037387ae03ae40d721ab80ab980ae072e419700973c117001721f39079c039cc3670167203390e9c069ce053809390d6e82b700b7601381e39031c0e6ef828e008e419ba1c380c39810e020e400721fd804ddc1fb017b203d90eec06ecc0bb033b209d801d9e1ed80ed9036c86b602b6608dc02d9006e813607d6703ac0dac82d643eb806b30eac06ac815602567fc02b03cb20e59032c0d2cc14b01eba02590e2c022ce075c0859002c87e603e661b5c07990dcc82e602d7780e600d741b32059819998266006643aba1e980e99c0d301aba055d04ae054cc1930113200981f19f078c0d8c81464123002bb008c0f0c879741cb81c3381860197434320a18021987060306408301033c00303fd21a5d07f40df4c17d014ba025d02f40cf4e09e801e90f7483ba01ba61ae81c5d062e0674fc09d001d2045d0fb407b4c0ed036d2085d002e05b4e03681d6906b4805a019a61a681c690fce831a03e7781e706e74173a0868039d8767001a43f520fa807a9c37501b3a059d0cce0ed4c1b500b5219a8099df00ce00d487aa41d500d530d540f4e872a41d380d3b86a7012a411520f281b2982ca00ca43a50153bc0a5012520129014e0e4ec19380452049d044e004ee1f1c0c29078e81c707f261b1c0b1d018e07e4fe07c81bc90e8e834701476091c011d0f0e83870187707640364868741438043b0e0e060e8107410380193c00383fda0fed03f60df6c17d807da1ded06f604a4e01481e4907248192069260a481c4904240024f87e203e240f121b880b8980e2076241b1205880989c0bd803121e8907440344c3510151202881c89e0c88048904448022067b61f080f09038486c202c2701840e84827b41a100a1304840084878203827e06081a0900f68282008261c080409000487fc03fc703f80df882fc407e03be306f802f8867c027c787bb07bc41de206f01af182bc03bb405e21cf006edc19e009e208f100780fb8c1ee00ee21b701aedf057601b8875c41ae00ae304b800b8879c41ce00ce3869c00bb439da0a700271833b031c408e010e3c09d800e21fb107d803d8c176011da03b10ed806d8e19b009b100d887ac03ac600ec06b10d580558ff01580e58832c40960116300580f9883cc40e60366387db03db41662076c1d31834c014c412621e300e31e06301b6d0d18828c008c61c300c310418800c07f4707e80de882f443ba01ba305b601b6817406747c3da01da206d10d680568c05a03ada1cd106680268e08d000d10fa883d401d461b500b5101a80ea8f06a806b68154412a002a30f2807288194434a014a3815b025b404a2016c0c5183e401e4437201723f01c80ec8836440b20132300c8074881a443520152380a407244192204900891802407c441e2207101b11e0b1003110288879b039b6066c091100888784069b70708030886844142004230e080608810407f87c1fc014da026d03f00df0c17c007c20ae101700e70e0ce01c6d06368138011b608e0086d00700fb0f07b003b082d8400d83ac30fd606b08158412c002c383eb079840f5a1bac1a6182980098418c0175bf80eb076b408c20860006187e803e840f420dac05adc07403b420da102d00cd0c134003421ea10cd60750f03500d5082a8405403943065004d6806b409401143802807c841e421b200b2180c8074841a400a43e092001210f108388018861a201ead0510808807087061002108208400403f8307e003e086f002f0783ab01ab407821dc00dc1817006704138201c01ec1c1d80355a1cc106600260c1558118202ac0741f80d007504395a0cac04ad822b002b41a8205400941c3e581e5a01410f200720c0c8034820a400241e1c400c41039686cb02cb6032c04410420874b001070fc007c081e043700170301c006c08160034b7c13000302052d04960096c3c581c5a062d0d160516e1e800e81034086a002a0602801c8102400440f07800116874041a000a0304800080878040c00340382800080438020c001c2d8100030b410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97a9bf4c7c7414d127e985858296a77d33e410b644afa62e3a173299f4c31241caa09d3047d82b1c154e1ee71a7485b242f3a0c69044e87cd4176617329d74c5cec158e1f349974c21542e6522e9847985cca79d3173b05534b3a6113a17329a74c2a9c3dce3c010fce4a3a618ba0da70fb3828f45ed30cd3047e85b4a4ed31f450bc38211c1c76173b06838b5a6190e1eb9053c495a61002084905c0833241942096905e84b9a61002084904888344413a12a69840085f4417a20e11052882d44535217d706a78233c10923ba9042d8282c159639a89dd4c9d041a8633a9842487b4c1c661fdb06458272c73531e9106644a6a610ba35c91c6488f24779239e10fdb8383413ea37290f3a8390c1a860ddd054d87a6c14160b0b042d82f6c4e823f409b94c217416ea0b7d0f618b8a410b60a0b059582aac13b62129055c8350c7d91212985a185ee47d912e2993a087c8c7fc236c90baa8376c2f72090b0b55833e268531e9b058582f6a70530c49072a8274c2ef60dfb05738f5226f933549072a49f263e6617329de4c21743da60983157048f2610ba1ed304c18ed826b930a77054887a44729129c9862e87cf42d7a16d29f64cfd045d931695067c4db264e821f231ff085d541bb617db048587c2c2d561f2b10a04e3263ed608eb05058242c10b6169b06ed89d264e8234109da4c21741bba0b7515a085a6a7a9316c90b998d5263de20c5505344e5261002340104244c52616160d0a90a4c200410920e55042e87b4c3ffe178b0fc58212c18960a4b05058242c16161f0b06458302c3d160acb05e5830ac16560aab0fb5837ac1036091b044d82a6c13b6168b04a58372c10560bab0ff587d2c1256171b056d85dac12b6274115288b9443dba0ca3055185a8c3d460c330b6b829dc3cee0acf04af828fc12fe1eff04ae85d7411fe20d1066487b2416d22e710f8a825541aaa1755048f8354c3e460bff062182f0c3ef21779040587e942fea3171049c8b3c4140221f1047a826843d221743050682c6410520b85048485ac243e30801042487ffc13ea09750b5085eb42e1209c905e48243259e3080104248395417020e410448836d413ea0b7504d68203c2dd2080d0ba1824342e5e0ced05e48f2c41c3216c094b8c2dd413e93171840082d8462813e7197e082b4a5ce308011c1882e041c820ae104488212418863fb1066a87f243e460db505e185fd412193fb18424839541b6a09f5040685d0c1572172f109882d442fea0b750486826b43d5a0ced05e48203c17fe16c10b748202c12ca0e191e58c31241caa09d30b828ccc41b3a171d0f8e85b2415f626a1055d82d8c13ce17329998c229c194e0e3b069d8341c177608870f5c82e443cf12131842489c042df20bc3049185fd417aa090d05e485b0414720ad90f9283462706308010fff8280414a20b6112688387457a2299113804af4610021ea10550827d4165a3991042487ffc12461e9105068ab443eaa0dc906a985c242f592ad18fff82f5410520b090bd6826942d6124d185e1859d413ea0c0d0646483461002084904b482924152a095111a88280478a12351840082e0415c2395105e18e64272a3315106da827d262a30b75041687f3417512e51842e87b4c7fc20d831e104a94610020a81066b8d04278a30801042487b4c1992172904b482a5412a23de105c08248468220c330b6b879dc159e095f051f825fc632239918b7c8a6462e860ab898c8c2f0c10020c010624839543ffe1743055c85cbc4e021705062c85d641542091f05d485e94103a0c1d04d687ab4101e0bff0b748202c62220d9d04f685b2411f6173b059d8e84262230c01045382a9c1c76173b051d8e8465702081105204c84614b209389108c34ec3f0d3c11871d828ec14813411842e87b4c7fc20d8315f08804614860e329ff0c21743da61f2304c18ef863de60e3295f0c21743da60d831d304f7861002085d06f482fa411f139e18400821247ec20b81052882d8417a22b2105b48332255c3085d0f698302c1a16088b050582c2c1916085b05ed8266c42c13f61842482b844642276195908332276c3085d0f6982b2c3d9609cb050582c2c1916085b0f4d87f6c42c32741071987bcc14861f231d30c7b0c1bb92a618400833ac2dd60a0b05858302c15960a9b04ed8212c14b6274116908380412020d01057088c845642272107218d2826b4308490fcf8332273431eb904bc4a6863e3a16c898d0cbf042e7121a186248395411d20ae90b6449a862ef608fb071d85cec16ce0da71650cbf042da534a184248332410ba179f06ee87b0c3e460dd5054885f424e4308491d6087b4a5643096904a882f4246430b69044885f425a430801042e8390c4c421e810fdb829dc7e820ddd0f79883024c431ed31de08323c1a9e08cf1e10c350c1c652c218b3d825ec1c76173b057382a9c40433c010bce4ff063ec60a3c97e0c317419060883051e4ef0610020849042e87b4c55820b81052882d8417a2096905b4837543e461e830f618377475830a3306644ab0610020849042e824441a221757066b837441bba0dd51060c7b0c3e453f41842487b4c3e920e3293a0c5bcc1b861f2295a0c242c11d533418bc487e241be22d418fd8829026a8316ed06a687e7272830ae105da82fd262830ae105c04850615720cf89f20c38ec2ef52e4186ee82e0413363a4186458222a54830a0b046d85d4a44830c01062e87f6419fa0a410610832e250830a290fce4c1061c76173b051d825ec14820df10bc44ee061c860ddc95c0c300412f60e0712c087e2418420b3892c0c30041676097b0520827c42f113e818b3d838ec14753681855e82ce24d030c01059d825ec2f121f8904f88b2062f620a409a40c3124140e0907071d822ec2ef60d7b0b6485bc42f1127018602823e2760316951580c370c3df1330186008317416760e0706c38211c1b4e0b39065c833f4147a08bd0fa2835142f620c8505ec8290244030a05043c4f0061caa300104e94d00617020cc9068582c2c3d95300185f987fcc2e65) (ReplayFast.packedGroup 6 0xcc9055c8377457c20a95065485aa416861ef90719835f412e5347599da8f8547f6a0a0b1c5a8290c6d693fb58f69825ac11b60bd50fa985a5465b133b5842e87b4c156636b505058356c11b61f5304c2824f412c53eb58f9082e025d6b27351d724dad61092085d0f6982b2c13b638b50664838cc14ba0ca91b1c4e2d610920acb055582a6c19922be1054a8cce24e6b0801042e87b4c11020c8104c18200410ba0ddd1eec82a6c2d360a8905058242c1542177105b887c8411b616ab0fad8ec047ef1343585058bd52486b080104248395410ba1fff120a827a41bd20be9068b85c5c106e0a8f06278393c1a9e0b4f06678a15464aa3e550b8a85a547eaa0a0b05a5822ac11b616890fa985cc4116209c90fd182c3c4402086513aa4fd563da62f5584ed8f0826eab3d55072a49d561c1e08150b82822643e8a3d558bc387e1c1c760d3b0bbd82b9c198e21a11a3c4f95617aa0b6b058582b6c3ea60e4d1c124c95610921ed304aa837242fca1689178a82d2a50ab084912ca87d4c11b61edb05058322c15960aab06658332415120a950654823e24b2b08490f69892542d120b4b0fa58282c16160acb05558276c16d60cc9054a833e478f20bd4924ac7b4c442a3d1504aa82614562a2f15850582aac13b63e59067c4ac5618d617430ff248c562f6617329e8ac7b4c7c2a0e330b4a8370c17aa0cf9101c825aa7c2b084904ed87f6c14160c8b04b58272c7ac922158f69832cc18c62f650f584905610020849042e87b4c4dca1681068882c442eae0e4906ee8f7646c720a9b0f4d85a2414160b0b07258236c17b61f5307198318c3d6126e596728eb961002085d0f6982e04130623589672c377c1c9a35649272c35ac16d6090b058582d6c3e962c2497b2c21241c96094b05058242c15960d6b1eb2c3324152a0bd49ab2c7b4c74ca1f53046d82b6c14160b0b04ed8296c4ccb27411e104e99610921ed3121288c94474a0a0b05a58216c11b60a8913a085d4c1c661fdb06458272c1992097119d2c35c47b0923a5842487b4c15960c2b05558276c19920e33054a8370c4e820c5b052d8396c12160b0b0f85829ac3e96092b056d85dac151216890ba982f5419523a3904c285be41a720db90ff248c9610921ed311128282c13b60e330b4a89d0414b60e5b058587c2c3e96176b0b448372417a9222585a58356c584b168904588258a484b08b30f694e0963da625c51be289d04116623851ba24df1610920a5b04ad82c2c19161f4b05258b7162d1209c90be84971610923ac513a08216c12b60a0b064582b2c149627609d62c21243da63745050582b2c13b60cc9071982a5456420cb3062582f543e16176a9ba2c7b4c2f162b210be8822cc6751234584008ef2417012d45842e829741cba095d06ae82d746bf222d9054485a24530a3045181c87d4c11b60adb050582c2c13b60b6b106c4a116110a09249822c20042e021e7116024be1614760b3b071d85cec114e1ee7101048e1671720e329ec2c7b4c1c66089306ed8e61612161f5a94c2c9414750931858bbd823ec1c76173b04938389c50313a858424821743da617691f8282d942eca0bd505b582c2c15b62085849e87d4a7e0b0801042488b6446b20a890b4482e043e821f311602832a47c09250584008212412220d110bb48f8163da2084b058582b6c60721f529502c322c12b53205842e824f4128629789602c21247fb20cc89202c5dd4155938058f698370c57c220059a14838ca7ff30aab054d8af842df127f985058216a77f308db0f6d8282c19160acb06658dbe26bf30801042487a0410620c310fa487edc14ee3ab89b7ccfb642d1126f984008330411821689110c85f4279f30d3d042e4b3e62ea6177d046d8282c1b3528f98b4c8388261f3173b0f93483e61c8a0d249fbcc224c2ea52f798400821741aea16a106ee82a2415363d79850582d2a5af30cb104b14d5e61b0a096292bcc228419f1397984b187d4a52f31f53055c8236c14160b2a973cc5d2c3eb60cdb044485d4c12e20d7104494f1e61b860cb307194d1e678021f34923cc21743da617530fa9835f417c60af90b558242c1bb632d895dcc7b4c18160d0b050582c2c11b60bdb136c4e6e610ba1ed30651829dc3ea63b59046d89ae614160c0a9d5ccf76419112ab9855482f5265730b810f388332279730a7d0ba94b2e62ea60e33046d8e2e6141609da945cc7b4c10b60a5b050582c2c13b60adb071982f8c2ea53339865485be246730b8106b887cc4199135398ba9894e610e60e329c9cc5d4c7db2087304e5838cc19161fda9b1cc5a541b8632389d1ccac043fc60ad8991cc21742df20aab0b558282c121608db0b4d8c5626073093d042e480e614160aaa9fecc217415961ecb13ecc282c161608db0f4d8c56247b30bb9055c4f76645b21ed305a58332c14160c8b04ed87b6c4db13ed98424835a43cd20cc8936cc5d4c3ea60be3196cc22cc1c6522d9842e82d2c6232085d06658322c127a1edb0fa94836610921ed306e482f542d2a20109dacc20042ec216e105c048d6610ba0c0b04458282c191608db04cd8c5663ea6093d06ee4f9661b860e32972cc218c1c653659858587a6a4cb30c5d0fba829843dfa0b8c912cc31743d7a3698962cc200412c208e105c04e1662ed2094d04f082a2417ea2f99846587c2c3dd52799849f8275c17fe1ecf05af827fc12ee1ebf1b8c829ba7333176904a6827843e460a89130c8296a6d330dbd0bd949a66167209f9154cc31e42d713299864882e0245331f990bcc82c5259330c5d065c833f41671389984a68278474323c1905fa4fc6616d62f19858582b6a6e33094d1d8c49c6615360ddc9d8cced8455c239e1118cc5e2c14960a0b064582a6c13b6095b13a44c4661bba2119850582a6a7c33169507194b8664fd20ada9b0cc204c1bb92619858587d2a7433176904f08253417a12219960c87d2a783316eb160cc2c2c1095341985058236a483308db1c0cc282c2f5528198ba685b32603308fd0592480662e7608fb0b644bfa62e76)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f10fc78b48e3e1e240305098906413892923872a87b4c13a617890b3d825ec1c76173b057387f9c158e0d430f9a838cc122a09db0b998282c731a0cf29fe1c31241caa09d30fd4831542f12167b04bd838ec2e760ae705538e70e2e661eed06ce4c70e48060a1319ae8236a5d870c01072a831744e820c430f8e8b90c1c1e08150f9a8231c198e0e3b069d828ec3d760d070fe387a9c177608870f5c825e42cf20d9905cc8290417220a3d0578823441a9a26589721c21243da60b4307198276c3fb60a0b0645822ac13960cc90b488379410f1304384248216c18b60a0b048582b2c19560cc90b488880247070a7d06ee4f60e100208db056d85b6c14160b0b0f858d80a43070801042d8296c12b60a0b05858322c18160acb0b758292c64053483842e8302c11160a0b0645833ac133616f5069e837724e07097506fa4ec0e15a20a689581c31742de209250512837f410a53503846d85b6c14161f0b060582a6c3dd631711ace4d80e18160acb042587bac64070b8118b88b1341bea0ca105e84900e154a0a130ba94a00e2d4e0abb0f634800e59320cb90b3c87cf4147927fd97be8300277fb3c01062482b9c13ce0e3b055d859ec2df60afb0b648364413620b290f4e87e226dfb0c49051d82cec1c76173b0b3d8229c11f61f8915ae87e7271fb09bd0fa14a3f63f122fe91a74483f61caa170505174bdf62f820c21053c49df6189209d3059d8be142e760d1d047d87b9c69d22b4d0b644a5f610021ee117ae485f613e60a13173ec5d4c11b60a0b0f5585eac3e0a16c4913ec340c76313c7d86e185f941c65347d842487b4c16ca0b5f04f982f5240fb1f7105098bef61512318d0ba949ef610020d61067082e02677b306d05c048ef67cda3b189edecd1b410012dbd864a838ca6b7b0aab0bd585d6c19f216c505628370c3ee217129b5ec25c4112a0ac49d5ec25343ebd2abd840082e0472922a5d06054b2f610ba303d063e8ef72717b0801042488c8413920b8105b885c226e7b17d10b488d5b2767b0abb05d38bf02667b0a0707038241c1c76173b045d82b9c154e34e9047388d727c7b085d151e85b1410fa0e3d0f814a8f610ba0c7d066c488f62f160c4b050587c2c13b6176b1c1682f52607b080105c0833641c16090b051549f764a721f229deec200410ba0b8106058382c1a160a0b048582c2c10b60a2b05ed83364705a1e7d0f9149b761002085d1c6e85f4415220b81166ec222c1916099b1dc04e37610ba178b05058390c4e313f5d8fb88e9725ebb1f6105c04dd7618160a0b04c54ed7615960cc895aec28a42d91335d9c0c85b1246bb21cd0bce4f57614760b3b17c2838ec2e760b670f738873469d13e5d8b64834745699365d8642838ec130d3a5d8b8985b1254bb0a0b0b4889ab244bb0801042e8396464220ddd1ac682e0250bb094306ee4c17610ba0c0316964fe7619162f9d84cd837726f3b1ed3054d87a6c14160b0b042d82f6c5b3b2741197a4d67610ba3e6d05fa837d41a7a216c90cec20041092085d065a82ad43d6a0b970f9b85c7c13ee1f5f066f85da413c21ef5067585bac14160b0b05658246c10960cc905e8835c413520a2c968ec2c14135d351d85a5884647cd9391d842e87ffc2ee20975072882a241c3a1ed5069687c8c14fa1f12910ec20041092176916f68282c2f160e4b05a5833ac743217d105fa837d4194208c11ca4832a43d621f0896f6c212410ba0c0b056582a6c13b60cc91c168a3b410960a4b05858322c2dd6095b05fa837d43e4624ed869e859f41bb928ed840082124743217d10628832a4170208c10fa082fd45f321f089eb6cec645adb33ad1f364d5b617a217d11590829441922394890b6c79d41bb93e6d842e8380c10060ddc9336c20041536099b05058322c2f16088b1a36c2f442fa20a51194c4a1b62e860e0e9836c31441991206d84c885da42fa12fad8600831743fd20819059c4aeb671720cea99d6c2a6c3d36099b050582c2c1916178b0f658222c73c121ad8b82839527d5b2be906ce4bab662920bda9b56c282c4d5b178b0be84eab618ba09d30b498264c795b1733051e87b9c495b173b06d34e2b613a60a3b059d838ec2e760de70f7388c524e5b091d06ce4ecb614f60e470512838941b260c089696c240c1bb9352d852087e643e89392d8b9d87b9a525b0ae70b994c4b62eee0db10fc4888b444221e7a9316c2db417ed3a2d8f7385ccc154e3c8c9116c300418ba1fe9050c82512485b0db505c04e0b63da616f31df04c0b63ce20b809016c59d417013fcd8b5987d125f9b2f190fa94df361caa09d30bbd82bec1c760abb04638229c13ce1f350bce82854639b0d1d0b994873613a616d3056987acc4d9b0b730b994eb361802093b0fc3829043f8217c104a24d336148e0d670512824942fb208529066c312411f617fb1bf485b224e9b1f350bca85cca569b17ed0b994cd362de216c891a6c300418ba0a23059d825ec1c0e08470fd3829042d3217b1065c8b26416720d89054187f14117a17449626c212416d2096906644e1363e3a179c9426c5cec4d01304d8b3d838ec188d3f8d86008d2042f120b390b3d85a647821338d8400895e42df13d8d842e8260c3da5358d848c834e24b1b2c99051e4e63611b60de30ba94c6363db60c8b06654fa3613da16c89746c282c169616889346c2f643d320b389546c5da45919328d8bce88a36163a16c89e46c5c742f392c8d8400821747e1a0d01044082d7411ba24349f86ce83410020849042e87b4c1306340d068882c441c02170116a2890d43d862479046d8282c13b63ff91306c5a5478413a0d84008217416020c8106ae87d744829340d84008f76415121689117a87cc45a8a2eb50f618aee417020aa10b5087c8459f20be318fa8282c155636f5057c4c7d63da608db0fa9822cc444936f58f6982cac13b60ab9197ac2d0c1c6522f59a3a87b4c640a3b75055982ee447b20b2b0505831ac11b61fe513bac26143ea53b758424821743da63e151fda8282c15960b2b055582a6c1076) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173312d987ecc1c66086d04ed87e3c14160d7105a582a225f770e5504e9821541b2a17330f8787ccc12e22daa96ddc2264400535bb861185cca4b770cf30b994e6ee5ab6273b1239824141c9a36ba975dc24542e6536bb872a88aec160a2cbb1fc98243a4577253304b68ad2a59770849072a85c14160a0e0f04878db6c19920de518218b0ea4e770c4907308241452660811152d828ec16760e3b0b9d836ec3e0e08c70453823ec160e1ee70b648f0042e522b2304b6890ea5877274117214d0ee11321678921dc395446b63fdb0fca880ee15a220cc9fedc212418920e5504e98243c3d7236db06648f36c50da1f350634831541b3a173306f6836cc172209789b6dc7b4c1596363305058cb6e11b608b30fa94f36e1caa1ed304e982da450da0915040a85ccc161e1fb312d9838cc13b60a0b0f4889ab246b70e550b828a1b25ab70c49056487b2458b63c01057387b9c1c76173b0b3d82cec78b62a5b8600820443fc20a409e2dc25b46ae52c5b8424839545736080513f585c14160a0e0f04878fe4c19920b431b194ae6e4e36090f0602894cc12da27eb14cd4966e3dce399b95a68d3a253370c0106248395413a608110ff08290414760b3b071d85cec118e08a70f738826c3e6a0d29068a8fab2413708490b8a8be4c6b260cc8938dce06c6636096d19954cc6e12da0c01040887f8414820a3b049d82cec3e760e3b069d85cec1176167b04638229c1bce0a470f7382e1c17120db11a154e06e2ce221731bb582624120a27eb1df54dfae1a521f3493f5c2534171d3beb86008395413a608110520828ec12760b3b071d834ec2e7608c70453831ec2d0e0b070f738f3ac10aa27c916d54f3ae18920e5504e987cd41a520d15070a8e1aa41d71f530ba98bdae10e632d89bb5c25b44f560e4d0482831241caa09d31e5582c3c4b662dab0f9a830a41a520d15070a87e242cf6097b071d85cec10f60d07054382b9c154e386b8b5c85ccc41960d9d0fb9828243db20df893d5c231c158e0e3b0b9d828ec12f6357296d5c39543da6171506ca87c3c69960ac5050587eac10b608db048587c8c2ea60ddb129c4f2ae1caa09d306d8830543f12167b0f3d825ec1c760d3b0b9d82b9c17ce0ac711154ccae1caa09d30bc4859ec3cf6097b071d834ec2e760987062382b9c17ce0ac705538d0ac182a222b8f9a8972c10aa27c89a15c31241caa09d30587822144b6625cb0bea834a41a2a20cb06ce85ccc3f1e0b731e45824943e1d25cb872a8274c3e6a1715042a836542e661f0f0bf68eb2e69960a0b1965c236c45971f53062187e8c2f6534cb8f6985eac13b616c51865c7f8c1c6520cb86248395413a60d29068a8c7341b392b4b8624839543da609d318f98e42c161e25b31f8585e242cf6097b071d85cec2ef60dfb04c38311c12ce0ae7055385b24110a17290fca8fa2c3f1e0b1d06ce829a43dda08510b9987ecc1c6609db0fed8282c1916178b04e58b13467520dd09f45c7b4c2f9a3c8b0f878249456060de30fd98b2e279171ed305098900c11b60a0b0bd58276c5b7a16c49f85c30041892167110b98cc8c2d92177b047d838ec2e76167b059d8b6ca72170c0106248d02c2ce22173199185b242ef608fb071d85cec2cf60b3b164087e2268170c49072a8274c2f12167b04bd838ec2e76177b057382b1c2d9217290fca87cd4102a0a15070785ccc53e71fb317214c7ce18920e5504d282a94161e1f0f0f6c8ae041b2a34810b9d823ec160e1e87056385b243e6a16f1134c87d447f193773872a85c541b2a31c30f874cdce1caa09a50587830545ce53573860085e243f12217318b9c26c41481217384f88beca7ce70bb10fc44b9ce1caa0aa50f87836543e6a0ac70b9d825ec5e652c73846385ca477d1247386248f00413ce0abb057d89d8c2d912fb38f87837c4154a1f8f0b38827c45a4523b38f9a8f6ce142a173296d9c29046b671fb10fc4496ce18c62133125987d4a63671ed3063a85bd419d616eb050582c2c13b60a5b07198270c3e452cb38fa987e1449670cdb048582eaa51670c010fd085e843ff13f338bd0827e25e6709a5055282c3c3e1e0db111a6827c41b113d33858582acc16d60bd49299c243c1c9a34329499c2934171d31338505836aa426709a5063182794170936338f6985b2c1396090b064585aac3fb62c339e69838ca68670849062487b4c5d263f9316698216c18b60a0b048582b2c155609db05d5833243d9216c9047d85cec79a60e330bf28c10c1c1e32d3192982c3c18c60b849969c269464a60b0e9e69c370c5d912cd38424831243da6274117218383c7eaa0a0b06d5825b458a616c90bbd823ec1c76173b0b3d87e242e620d43071987f6c191609cb06648c94c161e09a50f728361264a70e55040a8226466012c53842487b4c3d920cc91429c272c60a70c8b0fed8f0827f270a9517c9c7b4c12a208f9055585aac1416090b042d8376c4cc935938f6982b2c13960a0b06458216c3fb626649749c30041892172905648dd8c2d5a20931e0082b9c3dce0e3b0b9d859ec167639629049c21243da625e3042d8316c1cb60a0b048587c2c15960aab04ed82eac2ed60cc916268c84c161e09a50f7282e147bc60c631f0c4c84e1caa31a31bf189c047bc60851055287c3c172a16f1134085cec419937e3872a85c543e2a1f350f878a134158d3de38f6982f5478fa0cf892f1c9d043e3a1ed31faa8282c2f160b8f0f568350c3f1e0e3319d487bc47f861fdb0bc48322c12f609cb0b9d8b134419a085106e84dd8e4cc6276386008f00415ce1ee7071d85cec2cf60b3b04b68e58e2f1229638fc482bc45a812163860085e243f120af116404998e10920c49072a825b46946085b052d8396c14160b0b0f8582b2c13b60adb0bb583324589a36a30587821c43f12097b0b9d82b1c63461f3514d1c31a47f8531a3872a85b94102a304307074da8e3da609a50f7287d4c2ea60bd50631829cc1c6534a38f9189d0419862e43070787c747f862ec305878269452462b238b388cc8e3de2) (ReplayFast.packedGroup 6 0xe54944fc212412aa1ee51a65833241416097105a58236c4eea0888918fc39544a3e0a0b1a8fcd32c423d251f872a8236c2ea61fe3108fc5e943e1d3e1f84248395413b60ddb0fed8282c12160c8b06d587eac139617a5043287c3c161e36bd06c2822c4199137ef872a896cc10ca0b0e95f7cf7bc718d33ef8b99831543e693def86248395416f23c2f106383984755e296f1cb785b945ede17530ff185f8c3e1e1f8f06ca87cd4118e0e3b0bbd837ec2d920809058e8ec0a5edf084906248395411b63bf905058372415962d7706648b1cc3e69396f93f58e1ba52df1ed307198276c1bb61fdb05058242c19160b4b046d87eac13961f530ba98fb64611d386f8f69896bc7db231f705058276c1c662df705ea82dac2ed60b0b0f8582b6c1cb6392692d7c7b4c159609cb05058322c10b608db0fed8d4e43e453aaf872a87b4c1ba625b30587890bc685e0a0b0565859ac7db20b4307078205411322c2f1d97c21241caa0adb0f6d8efe416160c8b0b9882dac19960bd5054485c5415521f351baa82654118e094504628d972785f0d431c174b0be484a1f529a17ccb6c3da5242f855987b4a705f08490624839543da6310f0b72823544e1e1f8d1fa78282c159609db16bb838cc3e6a08c7071d85dec2d9217290664837943dca0dc9070782c3c670e0e610b448efe43e9617530585821cc14b61f229fa7c212418920e550f6982d2c10b608db0f9187d4c2ea608730fd18378c1c660ddb0fed8242c19161fab0fad8272c611e0e6117c787cd4118e0e3b0bbd85b242e520cc906f287b944dcd2f8f8424831241caa1f951bb983654568e2dab0b6487e3c11260a9d0b3885dec3ef608fb1b5e838ec1a76173b066485e1c2e4e0d870f72832b4190a0b0f066682d12611f0849111282a24199236bd19d249c3e7d4e0a0b06358236c3ea60e4d1a8b85d0c1cc23e67111287f92621f39770bb48212418920e550f69893dc3f1a3c5707308c7dc14160acb04ed8b5dc1c661f350463838ec2ef616c90b94833245bee0bd505b5893945f992df78f69829cc3ce61753170c87c8a63ef08490f6982d2c12d6085b046d82a2417aa1f230ba982aa4198a087319fd493de10921ed31abb8fa9c14160b4b04b58236c15120bd50ba982aa4198a0a7319fd4b5de454e0e549abbc39841c9a35169cbbc31241caa1ed304e985f545c6e33e90b9d8361c1c8e38b71f6c8fadc141609db071987ecc7b6e0b0f050a85ccc15ce09e7071d82aec114e0afb14d085e727b6f0849062489d5c3dda1f9d0453838ec2ef621569f5bc2d2c12d608db05ea87d4c7e8e3cb6995bcdaf4498e1f0e9e5bc2124444a0a89055483322716f0c490f6982b2c13960a0b06458236c3fb6175307198378c3fc617e30f8787e3c3db20e25059282214101237cd0b644b8de3da61f8d166382c3c5fae3ed90f348ab1c159609cb17fd8282c19161753042d87f6c4fb92fd78424831241caa1ed30ba18383c122a2757050582d2c1b56096b042d8361417aa1f230458879cc1c660ddb0fed8242c19161fab04e5833242e5236bd055485b243e1e0a890f6c8398443f527578424831243da609d305658276c1c661fb30b998279c15760afb10abc5b242e520cc90458836141756090b06b58336c6d453c579dc387b4c161e2f9705058216c11b633171c9c87c8a5f2f0e550f6982b2c13b60e330fd98ca9c1802084906248274c118e0cc70f63838ec1a760abb0bbd8289c15ce1fbb069385a9c2d9217330b9487bb419920d9d045882c745966174d0fd1827342d9a0a2105384cc5e10920c49072a8e05c3da535178424831241caa1ed319f485cec1b0e27271cb38879c2e860e0f19c382c3c4b662ac71f538282c702f0dab04b58236c1b0a0bd50ba9822c42e2a0a730f9a838cc118e1fdb071d8322c2ef609cb0b6485ca4199121e7846a8ab9c4b660be51373c2c3c670e0e0e9573c21243da6174307078ce1c161e1ee51f538282c10b608db0f9187d4c2ea609850439838cc1bb61fdb04858322c5cf209cb06644e59e64ce08d51f338ee1c161d3e6792d98fa9c14160b4b046d89dd42d113267842487b4c2e860e0f19c382c3c4b663ea7050582d2c1b56096b042d8236c1b0a1f230ba9822c410e60e330fed8322c13963ed906648aae415113ea7872a87b4c13b60e330fd98d29c654f1f351153c5c541b2a34cb0f874d29e13a608c70f63838ec15760ae70b5385ccc3dda1f9c9393c39542dca17d51fa38d31c161e088512d985d0c624d39278ba9821cc3e4531278624839543da609d30707824542ed235c705058276c1c661fb30b9982b9c2dce09e7071d834ec157608a7057d85e742d920b1d043487e3c699a3c8b0f874d71e10921ed30bc5825ac10b60bd10be882f543e461ea90f398cea2558f3ed9068482b2c62660d849663c3954698f081514364931e3db20e249c63c243c7e8e2a8c9863cdd1c3da520c794998e11a7e8f09e105c74bd1e3d723b469ba3c2aac13b62c329da3cb6ec18b92b4786248395413a617150bea87e5410aa0d950b6487c3c2ef60afb071d82aec1bce09e70b9987ccc7595224784ed8f11e4ff21f229623c2af411fa0a3c9223cc4cc13b538478bb482e3c13c2377b1bc38be1e551a090e9bc3c2de44c0e3b8799c38a1b2570f3f1905ea4ce1e18920e55062e8274c102a0899178387e5410aa0d950b6485dec11f60afb071d85cec15760a070bc38361c1b4e09e7164c832142e660a3d0b71835125e0f0e55062e87cd46eaa08c70563838ec2e7609870f538381c16722c99065c87b64147a0c85045e835124c0f1ed30587896cc10da1f8f103e8bfec3ea617530bf1838cc67f609db04c28ba325ff70849046d8efe4141608b11dae4cfee3da60e3304ed8376c1416090b04b5879ac132a0bd490fdc31742ef61f7b047d838ec1a76173b050385a1c148e0d8706d382ce4110a0a99063c83894147a0afd06fc4ddee18920e550f698274c2e5216c91fc985dec15f6090f071d82aec118e09e717dd87cd42e860e0f040a82454161e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc49072a83174a42216c90bbd87dec11f60cfb057d838ec1a76173b045d82aec2cf608c70b4382cec2e0e09e70bc487cd4ac225911040c830641bf20d8d04fc5644618020e55062e8274c148228b30fd085e842f0609f90b5c824546b755611860089e641a1e09f312c082904115e0df127f054846b7c227990687827cc9a42173b0bfd9ff842f12167b071d8261c188e096704429df84113a0b1d15819bf82ffc316f10f789bf86115e4fe1ae70836baefc30c010bc4829a42cf608d11e0856f86d5c24d210b9d87a1c2f8e0c27055387b9c182e6da126f0c300418920c5d04e987c741b3a16ed0f769b3843fea17330b7882bc42f521ef10611829042f1a0cf3049d827f418a60d3b06b35ab86139e09f3367085bc43de2088f0427973866a062402b670c5e2412f6173b101d5538618020c49062e87e242cf61e7b04bd838ec1a76173b051d85dec1bf60a8705e387f1c144e0b270f538259c15ce1fe7069382b1c154e16c92ab09a58410320c19068782b4413f1556186248395418d23fc30fca87ebad2c30c01072a8274c3e6a79a105d985bb4153a6da10b9987fd4f742279904f9951843de237c90f4682344155a0a4106f187e4c1c8208af1ec182a942ea554618600831742e9a0daf1a818900c115e16f110668363411a20cf305208378c2f260953051e87e8c2f6a0dccbdd0c317415a2203b06118e0a42f1a1ff90b78833cc17fa0c52b6d0c317413a61783042187ebc15a217f8bcd0c7c741b3959a184f682ec43f12167b0f3d825ec1c760d3b0b9d8289c3df60dc706938399c154e1f9d31508317413a609a305d182732c5437ca1139685d32f9430c01062e827343d9a0dbd2c5082ca410420b0d0fda562861caa09d304d98305413c550a186ee82b0c3e4540a1842e87b4c138616c32060838caee430a65072a55c861ab20ddcb390c22e419327b218fd082902b6430c1b048d93302964333e90b9d8381c5f596321862e9148413a57d21862482d9cb2423be8a690c30041676097b1cb1594863d2217d0a290c268c1b460cd2ac90c31243ece0ce70b9d82aec154e0b7b0bce821a42f116e2197e0832e29c4328410fc45d8861cca0e54ab10c7b4c12860b4325e08891c1c656a2184ed82f6c14160b0b06758342c76b20df4ae10d2f043e456c21872a8274c1b2a1693122f590863ee20dc4a210c2174e0421f530ba98298c6c317021842e8280c3ffa0ddca010dd30417ad7fc1871d8281c5f596fc184008efe415122ffb06588c0b28f8317e30ff187fbab7830e55068a961029783085d0f69997041c6609db05ed8282c161608db0f4d88e0c2ea565c1842e87b4c1586087306ee9ab042ea571c18f6982aac13b60e3306e185a542df16ec18f6982a6c13b64340ab60c200410920831051885e12b58309a50ba95ab0668320a9aa560c21243ffe0e1d0454836a417a97cc184789730610921f29155c53306169a092cba60c200410920831061882222f183179d0fce82c747cb948c1842e87b4c153609db2aa05030614860ddcbfa0c7ffc1ba20d2306269dd06143a0972aba0c29d414396741842e8276c17b60a0b05858236c3d361f5330a085d4a8683654107195f50613a60ae70ff3896ea9a83277d058e8be12aa832e5906ee5950610ba1f530ba98298c17c60ddca4a0c32543fc62a411a655850614c60c1306ee5f90610020849072a821743da61ee906f482fa42fd20d170beb8263c1a9e0b5d046e8c97c3d9278410bd2821943e1e0b0f1b2f896ccca017841971f9a102b08317ed0bd95a1061caa6d010587827b4120a6f812ac097e061c2a286cb7c0c2124121e363318638fdfc7db20cc905058a27c1696085b046d87d4c2ea609850444835c47b0a0e4d13a0556061caa0c5d0f698274ce6021f3504638331c158e0e3b069d85cec130e0c470f5382b9c17ce0e070442902041c661fb30b998cb2c14160acb1b2f8fb643e1e1ed91c2f828941bc616710ba987b6c19160ccb05448398416722c47045c50206109209db06ed87f6c1416090b06458236c3f5609cb0ba9833241bc632b6b980c21241caa1ed306ca8b3fcd2021f0eb680c3954150a0c15048297802ca030a0b046d85d4c3fc6690187198376c3fb6090b064587eac13962a5eaf00c300410920e550f698ddfc7efe090f1dff838cc52de09db06ed87f6c1cc20a0b04858322c12d608db0fd58272c2ea63ed906648378c17aa36bd0b8a87c3c3e6a2f070f6c8231c11321699169f4effe10920e5504e987ecc59fe1f3504638331c1c760d3b057382f9c2e6617ed19658282c15963ed9066487a54570e22ca967fc39545afe0d95050587c3c11b61fe30ba94fdfe6c663ed91e8a4ddfe11aa0955139f87ecc4afe2d7f05058ac525aff2d7718638243a4aff0849072a8317413a61f3504638331c3d8e0e3b069d82aec1a0e0a87062387a9c15ce0be70b5385ccc2fda32cb050582b2c179634cb1863833243e1e090f0f6c88b2c19b60adb048582c2c14d60a5b0ff2826e42d7209f906fc8214419861f23062187e342f660b9d0b7182074147a0ba9057e859c41649373f862185eca4e7f1ed307198276c14160d5b046d8e5e25a7f0e3b051d8341c150e0c47052085ae47e660b24971fc39543da60dd30f99896cc161e0c151217821241caa0c5d04e9824147cbe1f0f1aaf89d7c14160acb0b358fb6419923f5f05ea85c54152a1f3504878231c3db20e3b068382a1c3d4e0ae70b998937c11321e990b5c828f410460df8926fcbc1c1cc23b2f0fa987e8c5abd3f5f85b582c2c15b63b5e93afc236c76bf0b430fa98383c3f46089916afc31c43e89355f872a8274c2f0e3755071d85e5452593e5f9b2f8282c685d365f842482b2c2f562a5f9b5e8332264bf0905102f4897e1caa09d3056387b9c48bf2ebb0f9a4e17e1b0e0e4704428389240bf0e550f698afbc6fde3a9f046a825545d3e0a0b128f838cc3fb617a504328322c3e1e0b0f04e58a27a5d3f1ed304ed88c7c1c653a9f9f0f839543da60e33128f8282c713e0c95108f4e27e6a3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85ca3d4c3174174a0aa504d2916a43dee0def04b7828f4469a17d904f8828929b530c5d0fde828f49e5245a985d282a94134a1ef706f7825bc4d1a234cb0d4c20041092085d2464824441a220b110b8882c5c2f2e17570fab82b5c1c02170107248275c13e66329052e992a4a5126e893dd882742c9530e5506f093ca42daa0d550faa82a94134a0dd10b4b82a5c2f1677290fc553ca61a864e08bb94c282c12163ff90415832ac192e171906ca821e4e0e21f16b194c395410ba4a293444837741536169b05058242c3f9608ab042d828ac2d561f2337a4835543eaa0aa506d2826942d2e0ad9054b85c6411f20879064b935c43e2d4a29842e8378413c2442906ee82a6c1416178b042d837443e4616d537a4510a610ba1ed3069e82cf41486093d396493b241ba20b55046a85b54b0921f531b1c8236c19b60adb0b6d8282c12160b0b0f858352c18561f6b060d8246c12960bab05b58296c3dd60cd90f9185bd410e6167305ba82d3415620e2d0422885f4f9814ec98bc58212c14160b0b0fb58276c2dd60adb38f885bd2e5931ed324188c6cc12a61f530b6a82a941ba253f10bc58270c18e60a0b040d82a32d193096d048b523269b1217df069f827ccec92754927a493522de93342f25e053d2610ba317105b082b841c160d0b04458d20c7b06090b05858322c11d60bdb04cd9c7c41bb94d49ac4482172ea93085d052e9e524a5125988bca4cc5c410ba1ed306058342c89120a0b0585829f4158608db05ed9a7c2ec934831252485b0c14ea710922449a92662e20df4a524d2124e8921ed32e248270c93223c20ae24dc424cb120c0d0b7a5d12618ea444922448c5c2889309c32a4496126a4124608b424c2f6c1c654849b3c48270cbf12085d06fa9a224ffe15f89863a93e22df1308c104e853e26dfe25289055291822cf130801042e9c42489121f2305fa837d410b61675050582e0415360bb506ee5362610ba1ed304c19bdc2cb1308010b7a85d04cde15989842e87b4cdd1271090f91837d418b60a5b04be99422dd13085d0f69859f414fa0ac306fa838cc3dd608b30f8585b6c12a5528984ed82f6c85130a0b0585833ac10b61e9b3a44d05c43e45548985529bfc2c91309150bd95122618166d09068556226be126889842e8290c1a7a093d05fa977c4e2117f09842e97c261bba0a9b0f4d8282c1616085b06ad8236c17b61f2306a187b4c1c664bc104398269412c60952b684c282c1616085b05ed9b822ca13090b058582d6c15b609532d60927c2e2130ceb0b758282c161609db052d9b826705a1f22a704ca2e4b841760986ee92f04788e0a9aa304c21743da60e331a178282c153640c0a904c217413b627d905ed5f02618920e550f768285451fa1f3505ca98a842d9178098f91960261a864870b404c21743da6167d056185bd4575a0e32bff8c377442320ceab7f8c21743da653f106ee85a6c3d36090b058587d6c17b6089334f854fc610ba0a43049e8f61412a55df18f69833ac3dd60a0b0f858276c2db60e3304398254ad3e332d904a9527c611660962b8f8c21743da60a5d0521824f416ea0e330bf18254aede316c304e197dc2cde308010f918216c14160c0b040d82e041a420c8cb178c30041caa0c5d0fc4859ec3cf6097b071d834ec2e760a3b0f5385aec128e0ac70520828f43e6a2299071057dc693220e32b7b8cdc649fa26e7135d885d0c1caa757105d2832943d4a09cf06ff85ffc4f321f2f058f87bbc9ae30d9538385d5c61caa0a0f047b8303c3fee17770fbb960c4134a0d953838833da82e3085d05fa893b41be96e718424827cc3daa0dd51c168283c13b60bdb0fed9a88413c20a0b05858322cb462178b05a58342c13962dc512b4591c610020bf52038823046d5a0a9aa438c2b0c1c657071872a8205411322f06a038c200410ba0bf506fa8e50411820ddd0be8859f4f7630a4b150287c8ad76374b105079cec6b8620ae136d88282c15962c4d32d85b6c619d6085b1a178e504b84165b1842e87b4c153666b105fa85bac3dd60b0b0f858296c2db61f230ba987d4c10e60a7d246059ac61002085d1e7c823041bba17d104258292c16160c8b0b758256c1bea167d0f915d2c610020849042e87b4c2ed209e12d188860c3e464d312b188282c1816166b054d8276c5bda0b8105249f4c41a7a2f7906ee837d4158616eb0719826547a657d3184008e2643e423858a698c2174d2620bf506fa834f42cfa2f79136e5a4c619d616eb0f758282c16161f0b06058b7b4109608cb1c5e85f42ac63178b067585f441c1a0bf4ad18c9be417ea0ceb0b758282c16162ded3e18c212c46415c31842e87b4c7b0621830fa987c8c1166093d25e0560c6174a0aa5057b520c611b60adb050582c2c153609db052d902843e454fd186248395418ba096d2cd093b44187a17ff0637827cceba216c90fca9b3842de21ef137688347aeba30c010bbd823ec1c76173b0b3d82cec2f121f890fd88960414820d1f06f89bb46b9c2087ea768d8d44cda21f4f259059b46d5a24d210b9d82a9c70996ad18600831241caa09d30b648dbf42ef61f7b047d82bec1c760d3b0b9d82aec2cf608a70b438279c2f121f890fce85e743f621eed0520958443f4217a135a885ccc10aa1f7314595ad4618ba09d30bc18210c17f163518600831241caa0c5d04e99538410e21fb1244885c542faa55610b6485dec3ef608fb057d838ec1a76173b055d859ec140e08a706f385a1c104e0b3b06d38279c2f1216712b08821541b2a2fad0520824841be21fa10bd082184c0a20d9d0f7685ccc2f061f830bc65814618ba09d3054e8263417f208430b9987cccbd221eef058f831fc3e4a4b91a0c8828f43f7a0c39042e87b4c93220e3306898390c1bba169b0485828ac3f560cd906e25264610ba0bdb058587a6c7701419185718896463095e918f69827cc952235031201859bc134a5ac1221091f0440094a918f6987fbc2ede0aa533a0896bc1c662c4d0ff196b0415b63d83058582b841522084b0be8522461802) (ReplayFast.packedGroup 6 0x4c45071285e54b88b17333fe082b9a988b0c470723838ec2e76167b208287e22b08b0e55379c826942e1e2fad1a408305462597f858bc48c1341a496f858fff9bfe4b60a0aff2abc9e414183e5985062487ffc2de20bf106df8204cde7209a5047789a042e7608fb056387b9c8d0a16c8acc2c31242f12167b04bd838ec2e76177b04c38311c15ce0ac7384285b24f10a4685872a821743da609d30fff83774be720a9b04d28282c11de085b060a87c8c3e6a08730bca979e2f10b085d053e825f4e21258f8b842c39543da609d30fff82e54124a1f35044282854102a1733049787ecc65e95b05842e87b4cb20a730586ee82a6c1416085b237487c8aba0b173b056387b9c4e997505bd3487afaaa0b7a690bf7594162de209f13f3c5e416154a45b8ac82de9a4a20a0c130f5f5c41613320a40a882de9a4ec0a1ebea082c274c11f60ac70f73968142e6576058f698204c17c60e330f9990812b40b0c49072a85bc42f2a16c9061487cd2840b0e5504e985fbc167e0bf10bc4859ec12f60e3b0b9d82c9c15ce0aa70b99834742f2a179d055685a34fa816ff98729955e492f261f8abfcc300418921fa1057885b2414520c292efc85cec1c0e0da73efccbf0411715df9872a8274c158e0aa70f7387cd445d20d9cbcfcd27e4ee7159f98fc4945e42f1149f9844182b4ae3f30af128fcc2ec42d9161f9860082174d6f21fbd053e825f4ee721f23388485cec11f64f79387c87e242f126cf90520827c42fde169735245b3e618920e4104d885b242de217ef0b4b8860ab1f31fff06ab9a9243e7d70f9862e859ec16f60e3b055d87a9c19ce4738a7bcc317414760cbb071d82aec16ce0ba7239c5ade610ba1ed306ee82a6c2d360a0b04858216c3eb61f23043987c4aaaf3085d04459122419160a7d17ce5a5e62de24878a4bcc7b4cd4f23c20a8bcc300418920df12c3c5f9e690f20a40af3cc9f241c656e79842e8276c17b60a0b05858216c3d3623830f915a9e61a26091335dc5c9e618020c49057387b9c13ce0e3b0b9d82aec2cf60b3b057d87e242f125879852087bc490f309b10b645c1e618020b6704738339c1c7608bb055d828ec3d4e090705bd82904dc420c210fc45aee610ba1ed306ee936e4153608731e235f6e61892177b11468e0a29b73085d06ee85c4c730a169aa2dcc304cbe7179b9a4dc83122b3730e51052885f0a93730a3b059d838ec2e76167b047d87e242f120bb10f7885b22ad730a91048659ae610020ae106fa82fd43e1a6f88a55cc200410921fff0418830c414620e310ba487f5c136e0bb7043b859dc12021f0106a49cce4156d70b98732825daa1730aa504d2824dc4d020e36af9cdeba43da56f39840985f8cb0917739862e8369c3ece4739851e82b4c117a0cd2b59cc38ec3d4d4b398bb483742e6730e55042e87b4ccfd209770405967641bba0a9b0b4d87a6c1416090b058585e2c16960dab06758216c17161fab068d8326c3eb60c3b05ed87c8cec421e6d3bac9d0e41bc608730f89838cc156608b32d6c838dc3e4a1784ba1cc7b4cdfb216d506aa8f0843da6167313a08270c1c5a17511da485bd41c1a7f40b7ecc39543da60d430ba1838cc700a0c370fd9879cc2ce60a370f62838b4126e4b190f5b5776618ba0e0706d387d9caeb22fc1051e8264c15a559d9872a87ef41cca7358b8ecc312416ce1f670673838ec2e760abb0bbd82a9c16f60d9d0bc4827b466995ad98671821c419a61f89067382aec16f542d985e28355413895cd986c982fc4155a17892a6cc2c9cc9b30e3b0b3d513661caa0d950f6c8ae042e760b070f4382b1c13f21f350b5c8385469022698bbacd6d6417ad5759862e9b8845f820bbd0b6956d6613c217690f8452d6679d20d9cb9acc21743da60d43328c9c4243e46085b062d8296c1416090b0585830ac16560aab0bd58206c1236089b06cd8276c1076082b05d582d6c3e960e330fd9956643d6e0a6d39cc82f5cb732093706c99e164e8b2097d04f0837d2e8b3097324f485d0cd0b20c36bc2cc355416aa4020b42cc37d42efa0be1062c8398c16324f99071b87a943f094f99844c8338c16720cd30483822ec11cd5b9986528325412261ec4b9ccc7ffc9b320937064a8244c12e6170d050e53666118a45992e4c556663cea0e130496516663da60a750b7a9466418e60c0d04465466618ba177d0496831643d6e0d9305f885e242cf60b7b071d82aec130e0c470f538339c1a4a0a3d06698238c11095c998ba1830dc15726f192f8c821d43cea49e90f5b825cc123a0d9305f885c54155a30f9112f57c6686320df4b78cc395410ba1ed306be8384c14e60cf90f5b828dc96330bf106ca85e245fd2225ea18cc7ffc2efa092d050e825cc2d2a0de1046c594661caa085d062e87b4c198616c30f6182b0c2cfa1e7d053e9a024146e0e3304ed8376ca5120a0b048585e2c17161fab068d85d44125a1eb7048e829b49fd209c5049b836541b2657e905f885e242cf60b7b071d82aec3d4e7d410673828f41ac60cd2a7f4c5b541c1a0dd0abf4c278417ad67e9bf8493ca4f7d31ed304d2977a411b60adb050582c2c13b60a5b3c04577a63da67ee90459947a41c660ac30f918316c12160b5b04b1527a63ffe1e752ba0547a613b60a0b06ad8258afdd3085d0f698254c14fa0be32b74c7c8ccdd33435042d51ba610e63c20bd74d61241ba667a8b574c274c12da0871134095da43f1142e9872a8310c12860c37040a8226464a6173b05838321c158e16790f9a836543d7150e9842e87b4cacd2584906e999ea479f27569104255da62e76167b0f3d823ec13f60ac7055387b9c1c760d3b0b998289c1b8e0d2707339f022ead31ed3046d82b6c2db64831050582c2c3e161f6b048d8296c3dd61f230b7a859cc10e60e2d05ba559a610ba0a5d2794519a62d1a0cf2bd34c31241caa085d04e9986a411ca0ce5057287a3c193e085f062f8357c2ebe1f3504f98231c158e0e3b0b9d8311c3d4e0e0723d49bea414ba4da8b7d4c7b4cb0920dd3072199ea6ec12))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5d04e98288c12f20a7906d98e3f285eb7ed50fc6824141002085d227a832d4156a7fb4a27ac21743da65d75065187a8c14660cd7053b82f4c3ea60c43046d8336c15b60a0b048582c2c18160acb05358212c2e86172f35da87f94d6697d758ba185cbabaeb5e750f4b834dc2f3e79752efc97ad445957975872a8274c2fda0bed0b99821543d7258753f3ac5d0c3f9d5e75a0da8217413a652750bf685ccc3f6617732c248297495727a693b1a549d6bbf262758f998390c83a97c758fff825dc16be0bff057f824fcfdaa1f8d04829d412b0eb0c49062e8288c2fda092922da8e3f414f17fb584f6977e4188617b30fd187d4c2db61f0b0f7585bd43ebd6bb58400830048b6a0b290f888364414820921162682e042fa20d4105a08b2ca8b6b0c49072a8274c2fda09290b99825e410aa1eb8a0dac7edcf4d208beaf5ac236c15b616db050582c2c3e160c0b054d8296c3dd61f23054f8c5c482e162b58fff85dfc11fe0bb706cf87b7c120a4735046d82b6c14160b0b054d8296c3e460e43072a8274c3ffe41d515f087ccc65d217aeab9ac318c14c641d4a39ac7d4c2ea60a6332aa5acd611b60adb050582c2c15960b6b162682f52ba6b0ad504d2879bc1c6e7a6905b7594d6ede21ed2a29ac31241caa0c29070a87e242d72167b071d8341a826b0e553f1ad0b54f5aa1f353f6a8f9caec6b09d32a1a9a0d4ea0a173b055387b9c986a17330f9990754154a09a52a829aba416dd4c358b8e9d0d613da0d9caa1ac3124bfaa16c9047d85cecd06b7505281a9c0d61a8641d4a81ac2a94134a5505134082dbabfab0e553a8294f543e6641d5055282694aa0a0b6f27aa82e54142a3ae8a9eac3954f6aa17d52daa87b4c13a61ee7060b927542e660a9d0fd9833cc198656e8a4eac274c154e1ee716748367283ab4e092f9c5fb5613a6167b04bd8b0841c76173b047982b9c73357ad5862482b1c3d8e173b055d825ec2d4e4e20a16ac312418520d29147e5b35613da5df8a66ac31241caa50d50b9d825ec2f121fa9043487cd450060d9ca86ac31241caa0ac7055387cd418d20d9ca7aac2cec12f6178910b185bc42cdd7b55b5aa96d562e764d20b5aac395413a60ac70f738cfbac6ab0c493b9c9c3e42e761f890514977e2eaab0c010fd082822caab0c5d04e987ffc1bc67721373c998542fba1fdd05c18210c16661f570fbf951541c3e790524bc519562dda79a0bd2ac3004189208c70563838ec2e760a3b0bbd825ecb8ab1f890bc487ec4e3f20a40aa2ac31241caa085d0462825b4a92a0e5304059ade414fa097d06be87c8c10b60a0b056582aac1836091b2aca85cec11f60ac73c4a839542faa769520ca859c417e216f122ca85efaab2b097b1ad9896028b2b0c49047d82a9c2d920d2906ce82074169a0a2ca0cac5e242cf60e3b04c38311c508976958624839544d020c150b9d823ec2d9216f10bc4859ec16f60e3b055d8311c19ce092505228334aa92b0dff2f8a9e9a4197d78958f9a85c54172a0d950b6487ebc3d921ef904a88d682be2b0e550f69830d4146a5515040982f8c2f7e0e3305f885e242cf61e7b071d834ec130e0c47044382494ec2a0884aa8ac21743da60ddd2f9c82a6c134a0a0b05778216c4d021f230b9d821cc190e0e333b0ac2d0c68760b2eb30ac3954f94a0c35051a94694a4294a158fc490b942f11521586248395413a61fff3ff287db411da0a7f2ee28202c16fe7905040f98a94102609bf05f885e24a9b20cacbff2c30041caa0c5d0fff9f79410320a1904a78202c780209cf0b739e4141a76088f052383892fbcb0e5529d29839410160bf31e0082b9c2dce1ee704f3838ec1a76173b055d859ec148e0d67059d8361c15f61f890bc4945e485ca72e524bc82c7ad5cb216306d885b22e5cb79053e728204c3fdd42e5b7d283122f9cb085d0f6983774be720a9b04d28282c10b61f230439838cc168675a5134099692c1cb085d0f6987ffcf4ca0aff3c828307ce60a0c01062e87b4c13a61fff0fde8204c17c60dbf071982fc43e6617890b3d879ec1c760d3b051d8261c188e0b270f5382b9c3f0e09250592828f42e66088506b982ab418c21ee304388d4b2f4cb0c49072a8274c3ffe0e530bf9837cc2e660ae70f738279c1c76173b055d859ec140e0b3b06d382bec3f12178928bc836fc9f4a0b13060f9be96d2f22580a7d2c7b4c3ffe6b79353c838cc1686092f06009b8845f826720a9d2c7ffcfb4a096d2b125f696c54a081304b687ffc944975a58be78c94c2cdd65a5860082214179e385f158182f6477fa0a40a8d2c395418ba09d30fff85e8c19fe080b0bff9e4141a3e096d31528204c10fe0bf10bc48c134124962a5842e9cc143da57ca5842e831743da609d30fff9a494187a0ba30699833fcf24a73052d9298c842ffe790504098347c10fe0bf10bc4859ec1c760b27048e832b2b64b0c01062482d9c19ce0e3b055d828ec2ef60b7b0fc485e24a2f2087f0589994141a3d792585b69e9a42d7d69258fff93714bb8a6e25058b8253c16da4d890bc75b8963ffe60253312958961ada0afeb312c7ffcf20a0c1f39128204c944b0c6d06df5c8961caa085d0f698274c3ffe0ddd2f9c82a6c134a0a0b04778216c3e460873071987ccc168643c50497580961caa1ed304e9859b416da75053d349e4142fde0b3f0bf192b141c660b6f0f9982d0c145e43c5840a9741464a55dc58fff825b414fd4dc586248274c3ffe62c50bb687db4149e0a7f06ce82a9c2e76097b0fb385e24e58a081f05f889a04137e1f6f256282dfcd6f21fbd3b9c52b16134a6f38b962de414f3f20b7eb162c300418ba1ed337c28206414321f8137228223cf20a6a79071987cccfe8a178906bd822ec120e2facbfa2c312410ba09d332a283774d7720a9b0be68282c10b61f2306618beb4140e0e3b043d82b9c3fce0a090b9987ea410d20cf2b2a2c31241626084f0f788beb4140e0907071d822ec2ef60d7b1f3985b22dc8b0e550f698274c118a7f8505f88213cb08a6b790709838cc3e66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8153f3a5677610ba1ed30b6e8328c15460c3305198335c14ee175d0fe99db76157e0953046d82b6c2db60a0b058587c2c181652dd856585e6c10960a5b0f758241473c23d830f9199ae42f8544dd872a87b6416722b810b9d82c1c3d0e0ac706fc8aa643e695f5d8fc990652debb1743069753d76f6aa1eed266a55d761caa175312018378c13de17430b7887f3c102a4194b1aed6bd44ffa0b90beaec7b4c3d925f9d0b7987bcc13e609d5302e9c174869a097705af82ffc13fe1ecf04eb824fc1c6609db050582c6c3d7e0e5537b89f8d43ffe725d0be685eb2e4bb0bb104f69afb43f11425d938182e02f8bb0801042e837a42fd20b0f0f8782b14fd9a0d84bc2ec7edc1c6e56c112238fd02e0bb1fff21a682bfac0bb1f8d209a9e932ff3b17630b9957e7618920e5504e99bfb42faa0c290694830541c2a0d150714914d43f12167b0f3d825ec1af60b7b071d834ec2e7608bb055d828ec150e0a270f5382b9c2d760d2705538241c19ce17330fd995a72ed3b6c1d0f6755a763ffe6f1d106585dfc11fe0d5705db8393c1b3e1edf049787cfc140a0a4d0600831743ffe0c9d1d8c85ebc18467d410bfc82e4c19a20a3d0520826642f6a0e20b78ec7ffc2e9a761d0bbf823fc1aae0bb707278367c3dbe0dbf0497823bc3e7e0a050526831743ffe7e1d0f5682bfc139a1f63051e8324c15a60cfd0fbe837e4803a17aebf0ec7ffc9c3a744d057f53876134a5620bb0ec5c741b39561d84d291cd2cc3b08010424830c43f6e09770400821241c621f01055b838dc134a50e8b60ec200410ba09e906f482fa42fd217d706a7894cad03b1f8f059f87a7c3f7e1eb73d34500763ffe51ed1d8c87eb2dfdb712d2f569e7b4ebda0bb104f687e2451fa6bed8b3d879ec1c760d3b051387bec1b8e0d27073385d34f94175ed8fff82bfc1b7e1ead0f9f5e7b61caa4ead2eb6907b48dda1f34a8f6c2c6c909a171aa0f6c2b1cc75a173b04d8825ec3f1176ed8f69838cc700a2246a376c395413a648ed049982154e75a09b10fc4825ec2e766cd50fff85dfc11fe0d5705db8393c1b3e1edf33b687cfa91db656d04d887e243cf60d7b069d822ec3df60d2705f38241cf6d9676d8bd7830146e317b6d86008317413a6173332b687fb4165257ad0fe089632badb0ae7393c838ec1be2556d8b3d85e22cadb0c0104e99fab42f12167b0f3d825ec1c760d3b0b9d828ec15ce0d2705f382a9c148217330490989b4a45a1fff047f87b7cf8da0afeb136c7ffca45a177ebe36c7ffc98da522d0727531b63ffe646d29168367ac8db0c5d0fff948b41aae0bb70f9f82ec43fda57ad051e87ef42e1a09050526889f4965957ad912c82b8c179947ad842e87b4c19460aa306a952eb613860e32b9d6c274c2ee65dacb1d6c3004118e30410563576b618020e5504e99fab42f12167b04bd838ec2e760a3b059382b1c14821f35047989012fd5b412d060057ab6a25a6f2d395653ab63d4e0da705d3838ec2e760abb0b3d823ec197659f8b956d22b4f45a5cad3c56984b4bc595cad862e992b4e39a0d6337668334ac95b594d387c8f9caf15b0ce7055d82dec7ce548ad872a9e9543e6a0bb10fc4859ecd672564cb796c312414526a4cbb96c5b041516168b05058242c15961f8b381652cb6a65a31712e9654cb659ba085cb196c3004148270792da6574b610020b811c6e82a444dba09d104b48b1342ea2692d8b65924b612160b8ab896d0d34bf19512d84d89a932c25b0b633d16504b61be279b90520578b65ed20c5cb716c28ec19760e3b055d8281c16ce634cbd16c274c2e660bb10573993643f11522d8bf689cb2c45b09d306d887e242cf61e7b071d834ec130e0ae70fc3832142e66176305a2520b67f3a088ab816cb1342fa1502d872a8220c979a08bb06bd85b1c11ce1f890bc487cd415a6173104129f7343e1d4bcd860087cec120e0a410fec822e2fb9b0d7b047387e2415a616d306d88378c3f460b0f216c87c94bd9a17aab8e6c28f43d4e0e3b0b3d8f9cafd9b381906d557b3662661f84b766d6534539217b31c568379c17ce17e7071d834ec2e76177b04b3879ec942a454d0fc45733618920e5504e9824ccc6aa177305b987cd4158e1ec70b9d82aec12f616a70fc4828a41b395f4d87038369cda994f4d8f9a9dd36118e0ac7071d85cec3d4e5d4cada6c28ec19760e3b055d8281cc69b0ba73a2650d3617626a4cbea6d35343da55d4d87039b5363ece744ca6a6c342c89120b0b04e19a1228a9b178928bc8294ab29b0c0105b38339c1c760abb051d8259c16f60a410bc4837c413e20a52ab26c2decd09a0abb06735e9363ffe0a4d0f9f5a9363f124a4d8b3d835ec16f60e3b045d82aec3d4e090706739d13618ba2fc12bac82b4c11720dfd051e5a136ff1a09d2a426c282c16160a9b04ed8296c68217f8d8bb98f9c2bf1b0e55042e831743ffe0bb10fc4859ec3cf6097b06bd838ec1a76173b045d828ec1a0e09870f5382b9c17761efb044387e1c18ce0be705638241c3e6a171537fa82b54d11a0aa504d29e2342efe08ff07278367c3dbe0c1f0477836543d7217af1da3824bc1c9a379d324687a64147a1fbd142e59236167217c504a25e236fdaa1f8d24465a2363d9e7c74a446c3954154a09a504f682ca4aa1a470d048f85bbc1b2a1eb91da39f5d28e1b0e55042e91034921a0cdd0fdb8287c19de7a6906ca83534a41a1eb91da385e42aa1b0e5504f7879bc1b2a1eb91da39f9d2921b0e55270682fbc1ade0d950f5c8ed1cdc1b174304175383616520d4d3a069e9a4a41a5d35072a85e44aa0a0d9517a354836180217810fe082dbc759a0c850be282ce2e81b4ab9071b9903685d20936a206c200410ba09e906f482fa42fd20d170beb8323c1a9e337312995bfd61002085d0fff977d413d20de905f485fa41a2e17d706478393c1a9e08cf1cdd87b3abbeb1fff3e3a90bd42efe08ff05db8367c3dbe090507268274cc56a41f5313a85cca83eb0e550fff87ecc2f2a08552c248307c2f5e0c130fac8b9f2b5eb) (ReplayFast.packedGroup 6 0xc492690947e2da270e072689c369ce899751385258e37419160ac304ad87c8ab227274113fc9c70292270801042e837a417d230c6a089d2934cfc61788af09c217415961ecb050582c2c10b61e9b28505e84e100217d106e8834842ea1721386c99dce2a4270801042482d543d2a0cc90488834441ba174138bb485c22a8270c950f625904e2e760b3b152d5e04e1b2a0a24ac09c274c154e1ee70b9987bb44e59601386248274c11f60aa70f7385b24569a0d9cabf1c5fb42d9167e3862485bc440325dd8adf1c241487c67d63072192ae4f1c60e54a1f1c395410ba4ee3057982cd410163c01255c825dc3dce5d6d052e85cec3d6e50b92c249bce479f217533ab482ada9dc70e55042e8390cb9c6097704f992ae4160a1705051b830dc6f3a0ddd3df499d8ab9c70e53072a9938c3daa78e3255c5938e1caa68e33c71c5c142e860c36b471d2ae4949a16f30f7983354705a1f8904ed821c41416785d06ad8398acec70e5504f9907549572170505a1830dae6c709e129b1c2f5cbac64d633eb1c7b54ccc55d638f8485b5419114d6385a587d2c11960a0b058587c2c15360a5b0f759d222e2c70a4d055b5458e189209d3047d82a9c3dce34e90bce87bb413da6a62b331c3754705a09db1ebc90082d4c72ce90b645298e12b20b80b931c317413a609930b499f18e147a0d630b995b18e10920a9f055b8215c199164638bb48b164151178638600831742fb20bd93831dc41414795063862e85a643d327fa3a5e6828f2bf470e4d37d1da88c12ee0b5f05ff827fc3d9e09d7049f87afccf860c010624839548e467ca30b6485dec3ef608fb067d82bec1c760d3b0b9d822ec1576167b05038231c18f61687059d85c1c13ce1f890bc487cd43f62258105209d5542f4262a32c8889e62c5470c05134c829baf9474d210b9d87a1c2f8e0c27055387b9c182e090504e989e643e3a4de106ce87ec42dda1eed0fc487fd42e66167b071d8259cf74147238624839542faa29a30600831241caa0c5d04e985b242ef608fb057d838ec2e760abb0b3d8379c16760da704f387e243f620a410490824144f323b19042a85ccc2e1a1eed20c892cb43f7a0a3cb511c27cccf867c23064782a7caf861e9ebe11c200410ba7fc304f4837a417d217e9068b85f5c1a9e08cf05c787e3c3d5a39bb056a88aeaff87557d27e182414d5854fc38faf87ab419bd57c38f56955f2cf870c49072a8274c9d5a5d6d3cdc9adf42cf61e7b04bd835ec1c760d3b0b9d822ec2ef60dfb040382c9c3fce0bbb04a382b1c154e33e9048385b243de20b1d1fe1836743e6a0a690b7687bb4d9061732b561c3004189258032ec185b242ef61f7b047d833ec15f60e3b069d85cec11760abb06dd859ec3e0e08c704538219c1bce16870ba382cec1b4e170704f387e242f126b7d043887ec42ce255fd26fe89604148209211aa08395490860ab7042b82cfc16de17ef05099a90c2e2a17d53d1e8395418ba09d3232182de410aa17330f9987bb4972146438f5c82954c6ba761cb521c39543e6a16e52c88826bc47921f1516269acd417aa0d530bb58318c14c61f0b1c028396c3e4548438f568295c3d6e0e550b8694e0c2faa0e55062e8274c44fa4b2d06d787ef410aa0a3d0b9987bb483215383872a87cd4b222227d06d75760e1caa09d30b94934842e7617bb0bfd8351c154e1ee7060b8cfa48caa4f5d0b7285f549e064ead3cdc87bc4163a6b7d0534836742cf60d7b0f76838ec11761733040382c9c120e6c83aa4182054beba4b7caa41c2c5410e24882a241c317417260cf30b7e82ab291070d8d046887a343f220cf3045682e4c3e9a62f0a781c21743da655fd26fe9cbf444be1fb3330182adc167e78030f918390c1a8638050719994d4135e09db06ed82f6cdcf2499105058242c1616167d101d825ac1a360c9b050d859c495820b4d05965980e3da61ead052b87adc1a860e3304ed82f6c3fb60a0b05858322c2f160d0b04e58b13462e233a90be85e00ecdd21ed2ac01c3124134a0aa522fe85b249a42173b05539eff42dda7d3d06ce82dbc163a1ead0bb75eff61caa4f5d0bea9fbf444be081505b7859bc3d5a16f12fae85dba9bfb0abf0f5687efaabfb08bf0f5682efa8bfb177b047d838ec2e76167b0fc4821c43f6225810b375fbf61caa4d2127ae85cec2faa17bb0bfd8351c154e1ee719f490bf4e5fb62fd0f569e8f2c5fb1743071750bf613a679b90f7882c74d6fa0d9d0534859ec3cf61eed071d834ec2e660b1504c385aec3f0e08713bf087e441b1a677d0fc99f502cefb0c85147c85a64159a1744b5beccd0418014b7d862e9b384efc20d8d04689f50417260a3d041c88a641671557dacee954f48cf9457d8400821743da60cb5055a85c7c1bbe1f5f0b7a9c42419d61eeb050587c2c13b616db1075519f61002085d0f69922f490fa0cb5055a85c7c1bbe16f5067587bac14161f0b04ed85b6c3ea6175304828bdace211487dab5e87a5c1a6e179f04829f9d418020c493ade85b242ef608fb071d85cec2cf60b3b0fc485e243f620a4112c0837c413de1e9f2f5a8900aeb7b0e55269093d742e7617d50bfd8305c67d2225f2f5a822742ea6575d06f19a07419e60d8d1be455af618920e553c5e821c43f12167b071d85dec2d924f5d040a82004109209053d349bd7418620e310f80943a2f17b0905330e9e9a2d17b0a0b2d90522f6153e08bf0faf82adcb67a0b6f048291cd415b60b0b052d87c8c1c860d4325e056cf6189208710fc4859ec1c76177b269e85b22fa7b0e5524ea8285499a94d3d872a918f49eb9553d86248395415aa09a5055294f74b47a1f5f055b940d416de17ef0b9d823ec158e16c905ca87cd48c7b08153d1ec5d0c145d5a3d8400831241caa085d0f6996f74196a0ab506ef835bc17de16f51a4089a0419d616eb388485cec14160b0b0661823ec158e09db052d85b24172a1f35226e820542d5e2d9d041756f76f4d21fb7330e99034957153dd8624839543cde09ef134085cec11f60ac70b6482e543e6a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe0b0b858222c1416090b0f858322c2f160e4b0fe5836ac19d6085b046d82e2c3f560d1b064d8386c13360ddd201585d0c3e460b190b618af842cfa0a7d0f3e838742ea216f5070682d3415620dd104b6830b42daa1e9f0ba985b141b0a091d2eb693ab416be09ef2e499c764ede5402b8579827ccffe60b5eb7e5d872c8f960af304f99a82c16bd47cb8ba19472cd416085d05af98d2c17ea0df506da97ad42ea61f5304be8377415360a0b072587f2c1b560d5b055882c646af151cbaac58f002c3970e550ba187f3c9596080b1e0082d7c3dce09a50b9d879bc16762a5b192952b2ed4160c49072a8274c16be09a50552879bc13de0815044c9f82c54b60a3b059d838ec2e761f070bc38231c11f60b070f7387cd41b2a0b950bca87ae42d9217330b3c836c47f994b4b842e879d4905a52f2b1a5c217419d616eb0f758282c16161f0b054d8296c2db60ddd1e5c87c8ad297096d24a5d8dcc4d02514b9c968f002c297080104249222c3fa208310618838c41c2e1fd7059b822dc136e08770b3b87c04f8960e092125c2414e6c57c4b872a82f5c2dd20a65048298fcc1cc22a5b059d85cec3dce3c012025827ccac160976a025d5bccc3660bf504da9c82c12ee0d430706907542daa17d0adc5cf00415ce1ee704f3838ec2e760abb0b3d82bec83156d8b860094d4c18b9758b87219c0d2ab170ae70f738279c1c76173b055d859ec16760afb30c5ca96c8317096d3d895fa2e1c76173b0f5382b9c3ece76f2ab45c24741159668b86248395413a608e5067287cd295170a893e4585a22a5170c012e2a8312285171ed93c095f22e100208490458832c46571748b86d38bf048ba5648bb71696c4cbc15788b8400821242ee22338a445c2004120a71f318b899c2cade6640b05fa837d41b6a0ca105c059c2e1baa382d04ed87f6c14160c8b0bc5833ac139617d106fa87a4415222568a685c39543da609d306218350c1c661fb3112f9d64c2e6617d5054e82d8c2f657e0b84b698dcabc170c0106248a96c93e67872ab05c28ec19760e3b055d82d9ce8156a0bb4059282e54b6720b851d82cec19760e3b0b9d82aec16ce1ee73a05c2e9cede5540bb8f98c5c2c81753f3162682b2c85121ecab405c300418920b6d24f99ffcc12621f88bff9c30049de60c48b7f9c3754705a09db05ed8282c1616178b06858c5c417a14bf385b382e9ca6e553f3b0d982f42c7e7096d2df150fcebbe60a433ea6577ce76b245f2b6f9c33ace2120a0b054d8276c814145f3840082fd41bea0bb51016527ce16da4a4cb8f9c350c3da60d0b29969122416160ac3342453bce16da5472bb79c79b4cb6556f3842e87b4c19d67109050582a6c13b672f38721956caa5e708011dac9097285e708011dac82fd41bea09b506da8bde4170164f3beae97e8a89e70a7517205e3ce93aa16c8ac79c200410921fff054085a0414220911068882c4411920a17058b8265c2f2e0e5706ab87d5c15ae17010482955caa6e72fc123e958dcefaba6a22a1b9c39541a3a08550549833ca9ae74b592fa65d5ce3dda6488aab9d2accc766517306ea8e0b413b60a0b0bc583742a2e74a732f398215ce0e668c8af39c395410ae667305329c1cc122d6673b8398245c81267d5d26399be8a94e70e55058285c14192e1f1705a19644c128676eca639c300418925473b71696c4c949a7873beae85e2452c616c8a439df574df457073842e8e86413c2178b04258292cc3660a0b05858322c135a1f6b054d8276c2dd6095b0f9190284fb6563b3873091acc8b657db3a6d9829741a7a2970a6d9c21743da655b3ac0483772cb672fc12de9516ce3da62e690bc58282c13b671b386a19d44c1c6561b38bc58212c14960a0b05858322c153616eb04ad9d2228d67382d04ed8282c2f162e68a559c39542cd216e90b9a820d41c6a0d3510d08245c2ef61f7b047d82bec1ba20e3b069d85cec1576178b04258292c140e0b67040b8369c13ce0a0b05858322c1536179b04ed85bac15b6095b1c1689d243e460cc32050984cc13ae2fc1289983984926616ad20b88215a926726a12ee982b4aa2674a332fa6584ce10ba1ed305d2958cc1bba0a7d056195f4aac67085d0f6982974127a17c304398354a9467085d0b5685a74d8660ddd069e8e26410ad6c33842e831743da609d30fde829f415860a3d071987ccc168608b30b9987c5c12a60cf3054c8275c11a60cb8abe9c38cc11660d52a3e9c2b4c97a616d2ade9c2b4cbba616d2a5e9c317413a60a930f499f18a87a70b3b152d97d32bba70c5d04e987d8c16c655d3851e8324c2e6545d3862e8369c3ece0ad30b6987a4c7f8151d3872a8274cee9a1f35068a85ccc15ce4b130f7355b4ef0c608b8b369c2fbc1002085d065a82ad4172e0c810fae9f34c120a64d2be69c39543e4a0ca506b7827dc182a622cb269d654c2ffa774d37169f54c18020e55062e8274c16ce08e7071d822ec168e1ea705738241c2e6608b9065c834543e6a0a5529a9c27641bb27062a1a9c266414797d5384e985b4c16c61733057387b9c1c76173b05039344ab2a71f5f0ba19494cc2a67d5d04fb5854e10921ed304f0827d419d671090505821cc1b860acb061585eac19920cd904b883712a4a708490f698378413ea0ceb057585bac13d6710905058242c16160c8b043982b2c2f560a6b042582dac1a560cc9162682f4417aa0d39065487f942d0a5412adc9c966c13a56b938f4287c1297270c4904e985b2415f60abb04f385ccc16c61eed0b665d64ee3260e54aac9c2d9c19ce0e3b055d828ec2ef60b7b2cfc5c64ec0261f95112f5864e127257210400824e46b1a4a62a749c390cbc25769384e9823ec15f6173b055d8a3a413ce7f9ca549c5cecc025729393a089fe492256293849b82fbc763217eeae49c395410163c010f7782b9c3dce09e7071d85cec1576167b059d82becc12743130fc45024e78020ae70f738279c1c76173b055d859ec15f67b13be8987e22b627177b047d92c4e1c76173b050382d9c9a254313b57283122fa27) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f4bd23d491c3ebd5a47844c82054d8b6515ab923c282c17355247a80387b4ca70e6c471a1a85e2ad88f1ed305e885f443d22343504248395412d60ceb0bf587bd413ea17fd39c3912ec19927afb0b5787aa4d9f60bd5042a85b943e6a08c73f4582b1ae70f28530f6954e1e3da61fb306e99f41c17a217d10f88826443d22082f2c438282c12d60ceb0bf587bd413ea17fd367d85ca4f5f616cb048582e2c19360c3b0ba882de42d2a0dc305ea85b9418866c870b9d82c1c190e39a0b643c7ffc3ece43d30569827dc1bc609ad3ba05621e10920acb061585eaceb7652130664833642e520ca9218385cec1b4e1f6721e98bf0415a66cfb06f1886741b8a0d9305f750c1ed4f6225ebe83c5e2c3f16084b05058242c16160acb0ff585bacf5f61ef504fa85ff4d9f55107872a824fc13e60d0322be85d0c13ea0bad27e1820bc19d616eb3884827dc123a1705050582c2cc6e60d8b056585e6c10962a5b05e8912ec167617510be185cec2e521fb330095401e1caa1ed506aa937ec127e0d0305d282694154a1743205d827dc1ade0bef041793f0c17e2170531b9821c454b63e8105c4537ee3da660fb0bc587e2c10960a0b048582c2c159609db0ff585bac3dea09f50bfe9ebec78420e550fd99b3ec8df7170537065ebee109217290f8e833243d22090d067683674114e7e8b05535b3eed1f609f721e985cec11f6720b152d927cca51568fb84d68337c123a4a9322e9583ee1caa17d10f88826443d22082f0b82975ec13ee0ca50f5282fbc1ade0899040a9b16cc6f74e5b0b9d82c1c5ad15d7b872a87b4c13a643d30b9d823ec160e0c87056387b9cb0f61fb306e985ccc44be09153b3d87ae418860978bb3dc31241caa0d950fca85b24941666d2b53dc21241caa0acb048d912ec199216af0654826a4eb260d95048e82fbc19be0d130596561ee10920c49072a87b4c1a860e330fed8322c139644bb066485abc2e5216c90621838541af21f35044c836541ade1f2505f750eee11320815362d576ee745a09d2b6ddc2a9c791a6ababaddc21243da644bb0bc587e2c18960a0b048587c2c165609db0ff585dac1c66169505ea88f64e3820951066487a443f92090cb55dd6e4c67d14abb845382a9c1c76173b0bbd9f2ee12f6418aae5dc200410920bd10be882a443d2233bca25dc2124564239a90be85a2eef34216c8a45dc7ffc191e171f2c758367a81770801042e87ffcc5b608b5065a82ad43d6a09dd0fcb87cdc196e0d8f0b8f8227c15be1edf05ef830fc16020c8106ae87d7417ea0ceb057585bac3dd609eb05058242c16161f0b06458362c15960c2b0bd58246c13b6094b041582d6c10960a5b046585b6c1a56382d0482821241caa1ed3388485d0c1a86082f071987ecc13861e7313a0859cc10e616af06168341419be091d162682f442fa217510f4885ca419527adb066c9c76c2e4a4ddb049f977c4b5820962a6edc395410160a6d2ced827dc3d4a44eaacedc39542dd24a9321e95c76e1caa457d264d83714127e09f705f78202c14da0e650b749d3ac87a57adba56d824e4a4a616d8a56dc22942d4a16d9327558b6e1002085d0fff9f3ac3dd209e906f482fa42fd217170beb820dc191e0a8f04c78313c1c9e0b4f066782d7411ba235b072a82414ddd67f1b04059416cff36286d382d832943d4a1f0f058782264102a515b0f6c9b16c4342177b047d838ec2e760a0706d38c682a2b74e5b0b9d82c1c190e5e5b8f5c8310c2cf14e5b86008317416760e0706d39b8845f82173905ec85f6414820a3d0f608270411c62768b62dc39543db20d950f9a8231c158e0e3b0b9d87a9c1c0e31a0b82ddbe6c1ca9505b86ea8e0b4f0d609dabfcdc3954ef366f9b85bb85ba4d415779b8bb48a1b4d736090f06a19e1ac92256b9b8f36985ac43424e9b0b9d82b1c3dce17e728cd8350c1caa1ed30fd9821541c661f3504ed85b94141635c6a8cdc395413a61733048a82d8c3dda373ea74dc369c3ece2fc10b699174c15a61f6305b187e3c1bc63aad0f8787dc4151242d9364dce06416954c9b842487b4c17ea38991c2c833ace2120d4306548282c1b1609db25d685d42fe370e550f67827ccda361669041a886842dd217430fbd823ec16ee0d3b0b9d82e945f0e0a4706c39386ada370e552df5830d4780216e70f73834ec2e760a47059d8361cafd639bb05bb85da42e862f87270dc2de4d0360a8506a18a5bc92821f0f0f6c87b4c52de386f3a0d85d4c1bc608730592859c47331741b84248336c77f2090b06e4829ac3fc9681b8587822144b66296f24a087c3c3db2385f05128378c2ce22fbcabf5c2e9450da0b77152d8cb4ab7d70c49072a98bacd5d60ba504d282a9450da0b77058787c3c102a2a5b051d82cec1c76173b0463823ec3e6a0d9505ca8243c2d921ec9104d5bbae1caa1725071a824d4ec421ecf04f98299485d56aebb17582e9416ee440d115d58bae737642ebbf2082ddaf9d71fff2c7582edc1b3e488aba75c5cec1b2a225eb275c7c641c7144eb8f589758af1d72a5b34a5563ae10920e550f69830e4c2960d6505b285d943eca0d97069b85cdc2d1e1f1f04cf87e7c1cbe094905a485f4c106609052eb585c14fce95d6b872183954fe5609e10bb4919ac2e4a1ed505d2961ac16be173528b5c8684c2d7177b047d82bec1c76173b055d82d9c1b4e09e73b79519ae1002646b067585bac3dd60a0b058587c2c1816084b04658e8642fa20a8905488fad2c8d742f32235c302cf0d70a0b2b18561ae1caa4d630ba187f3cb1560ba5065287a9416be09ef0f378202c102a089930d5837d4c8e24b4b043a87a7c14da091d06c98338c19a60b670bb387d9c1c760d3b0b9d82c9c3f0e0aa70f9687d14199a0d9cb0d5c200410ba0ceb0b758282c16160c0b048d8226c1536175b04258296c1bba3a190be887ef43e220a91062182e041af2391d064387a7c2e760a6d3909562ae17aa096b05b58282c16160c0b0b7590bcafe570e55042e87ffc2dee16e905329bf2c1cc2317105b082b841816) (ReplayFast.packedGroup 6 0xe6128db830c41c621f490feb822dc3f6e0a770f8096f8aa36f3d8d2f5b85bdc13c20a9eaf5bd3adcfb2e080ea75bc2414952e56b7b8f98b162cd6f0905040082124f96e0831061887d243f6e0a7729b182adaf96f085d0f698f634dfae0ca30551828cc159e0a3f0bae87f4c101e17693b9b87b54942e0a0b060582afc882e4c36bb9bdd8dc18160e0b06858282c12160b0b0bc58216c11b64a170fcd87b2c2fa20bd10f918254c194a1ea52cdc82ffc123e16ef289b912ec2f855137872a82d441aa2086f3f1382c14cfae172ebb1bc2afc1caa44170ba185cbc2e0a4c3705d2832943d4a0bff048f9691c2ddd5c37844c82054a2b54c3784009285c2d120a89050598b5c1596084b30cb82c2c170216eb0b50837d2ffaf382d1c5c9285adfaf5dd70b6a87b54adae47d6b3ebd0eec1ca947d78f699c7cc87ae0a0b0bc5972eca7af09cb27498c14a87af0acb04ed9685abbaf4a970bb495b5c9c2d75d785b38239c1c7608bb0f538241ce1cd69d784b582dac2ed60a0b058587c2c18161f4b062593b5e151262d70b4455b5e91760a9eb36bc21243da617651a3e56b5eefce74d70bcf8297cd9ae16f6b16bc20042fa20bd10fa08fad2d9af0a9f04f09a99ae9af080104249fd5c10620c310fdb829dc17ae0ab7286bc2534849560d785d28f76411117f57b3cb82b542daa1ed52eab8203c2fee4a96a3abc2b1c154e34e90bce831241caa09d3355d8cfa411e637eaaeabc2e94194a1ea5302b9e55c147e519705ff5e55e92ae17df352b8237a92af615704ff9a95c3d7d6157bf2b9c45c19dd7e57b52b82dbc2fde665717e09c15cf4ad665786d385cecf4af1743107e9b6ead4af0801042482534c816371930d99358c443a17d1052488c84139273672dac87c841702175124968382ae0af173b0fb39be5ac0af2c5904f08f634157e5c96b7cbc5b4c15a608e30bb18eab2cf2f085d0f6991a5c19460aa3051f8203c120a17692ecb9f65e13c20abeaecbc3934942e0a0b060582b2c932e0bff05a982b6c16167016a4cbd105c95165197b88b85bbac32f0849137c8e26470b20bf5065485bac19920b0b3e1851a5e10ba1ed304c198a5c952f6e6705fb5ca5e1c9a758aa94bcb134b9756297b64b82414f92f2c592e4bc3934e3e56c9784829785a992f08010424827cc551a3dd9223385a2415121f410f989b45c14160acb0664832a43da21f8b04258312c12160b0b0f85829ac16b60adb0bb587d4cb98224250ff28250c5af16d17842485e2c942e1ed10626832a42ea2692d06645a45ebb761f1d2bf15c45ea2c60ce30b9d8369c3ece2ca0af0bc5da41c9a4e17a50b8282c18160acb04ed8e0b4b42f1ed338d9972ea942f0801042485e2c169617d105e885a24151209c90fa087c8419523948a20bc2d2c3e960a0b05859205e159670178425972eaa02f08e30bb19574a802f0e55058287ababfcf174306e75bf9e19763b3d1eae5df9e2e9e0acf0bbb9af9c13c2178eadf3c308c1bf16be7aab385e3a97cf0e55053294f9e1caa0e65050750f9ec326085cbef3c28ec16760cbb071d85cec15760b670f7382e9c5f8216d3393182b4ae3cf0a89364d87b12c3cf0d5505528369419f2338d056c53b9e1caa0c5d051187cd4118e0ac70b63838ec2e7608bb051d8311c3d4e1fa7198088d34a0c61e993c31827c460320a82bc73c2cec1c0e0da738735239eab8e1f34b873c22e4db160cb8b073c2cec1c0e0da73efc9e18cdc414f67a14583952eecf0c0106d082e84164947678f368273af6cf1e6d06eb56d9e1b420a40b5b3c7e8410714b67b19085ffae6cf0801042e82134dbe6566721f9913cc1be94d6784b682fdaeacf0a4d2c795559e162e6a66b2b3c245c16da09d6bcb3c25dc16da0bd6b4b3d859c10ba088b15dc8fe72c2cf085d06058282c11b62084b733c2934b1d54e67872a836541c49566784269b7ccb8cd46679256823eaf4cf0e55073293d32d4cf0a4d205d5299e16760e0706d39b8845f826d8b045c5719e109a167506fa5319e189209d305369e302c8cf788b05445119e3da65da72f1387d4cca820c6307199bb0417b61fdb050582c2c19160b4b06858272c951547a78526963ccb1d55ba7842e85b743dba0cd7053b91eb4bb4e080ebed3d5cd43ea55da7846d87b6c5ff60a0b0645879a418160ccb37e05669e189209d3047d82a9c4342176d0fb682672fd4f085d0f698236c15b60a0b058582a6c13b60a5b397987c8ad54f0a0b06058b162e54f0e550b74829942f1142a7842482f4456420a5106649949c4642702111a25129e2f162319050582a6ce04148a78f6597c9c479150a784e987a3c149e16cf2e2257c9e6cb27020b793c20041702375d0bf055c9e3da632f5042e87c8c1586285cb593c2f6c3fb60b0b06458342c13966d26be93c5f4417a26d278400821242d220c9119de5949e100208490f4d8266c16160c8b0f658222c1992232105c05f89e19222abcaf13c2a6c3d36099b050582c2c19160b4b0f658222c95156a27840090f1c10b9722786008395418ba097b06038381c1b4e1f6736899dce42f120a3d0b6982c14177a1f390fd08309410716027b8108f9b43d7d7fc7862e8274c3ec60b631e565df1e13a616d3056982d8c4d997bc786248274c1a3a0b1d0b9985b2416c65bc0a1e3c32d4156a16b50f5a832043eba6ec6aae3c395413a617f306f985ccab38f0b3b0b9d87b9c78025162a8e3d3a6c8ba641c784d687e3afd8f0e5506329824add8f42c70bb48b13413ee0acb0505833ac3ebe52c704fa52b1e189208fb3c7954b1e1a064a0b049f50b1ef18e46fb072a5731e127e0d0331b95331e174a0d0322be5531e13a60aa70f738e70af18f170d206385ab43ebe554704f0825b413ed40c78faf830e4ae8e0e6128039f91ca20d5747ada3824fcba8e5007288356d1e949a5b1337168300418927e4704f09715413ed5d478faf827841a06487304fb5551e3ebe40bb0f7a8340c2dd6093f0585829b416da084b329088672fc8f170d3d238e0b413b60a0b067587d7c1646))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x669f27e19cd3cc6e61fd5255d9b7bacd3f0e550f69915f42dea0aa504d2833ace212629306b78282c1b86494b04ed838cc2e0a0b4304175127e3ffe177f047f82edc7ada17aeb84fc7ffcfe3e09b7270f82edafe3f1fff318f8ceb4ce3e167f270f85dface3f1fff358f88ef4b23e531eb58fc7ffcea3e3b19298fd387c11fd631f8fff85ebc175e4e1eae8fc7ffc2efe08ff20175d47e2cfe097f1d8c82eba8a3f711f27568bf02b23f167f04bf8b5b4175d711faeb693ab4ab2647d2a08fce78462e22c4d3e938373a9c3f0e55290f8265c3eae71cf06818275c97ce080b2505947baa43f4c1f06b282cdc151e085f04af900ba983f682f3ed79cd3cf3de57ef06818380c10064be728f78217417fe09ff04bb87b3c1bba099b1d208c5c2afdf45ef3b9083954957664f30fea937bcdbde7def11ad962bcfa9d7def842e87b749e5d6defbc77839529bdf0e55042e82b74f1de7b2ea2f7d27bc1ca979ef872a959bcadde49ef84b2947bae3df0c0b3a67547bee416616b3e5d85cec3dce646f35be82034a4dd56ef9ec68395414ca4abb3677963bc16be0d0331b99f53c3faa170520779a73ad9df0e55279782ffc1a0663730fea9e3be2e0a40eeac77c3954ecde64f30fea85c14a85e40ef86008317413a65d6d27569ab3cf372167b0f3d825ec1c760d3b0b9d82c9c3fce16bb05dd9458c9cde58130499834749d9e0d9d3197823443d1a09ed0f7882904ad161f91224187ec43e9a43530710539be2dda272cbb37c340cb05d566f86a78233c1caa406f0fc782034e95e09652937c3004e416616b3e5d85cec3dce486f31978e58cc8df167b05bd838ec15761ea725d7521be3e3a171d3f17974bc3f11406fa7d78340c3d9e4be733d753ebe1caa73af04b299ebebada4ead356782dec15764baf86739dbcae75f0e550f678299446b66372bed7c3984e55e75af26d7dd73c780175af872a8299454b60a3b049d82cec9a820e3b069d85cec2cf608a705fd85c9c11f65813048e83674c65e1ef11be482e243d1a0ccd30e75cabe1caa44af06a78233c3f1e74af040582594941574af8f678340c3d5a6a66a257c395414ca68aeac57da73ca85d68afa057982bc16be69cf3a17582be8e5e0e54a057c3954ae5e6b2f239793cbe17fe79cf3a1755cbe1caa7b2f2397c202c94157b2f84ff9673ce85d6b2f872a94cbc1016542ea997d282ca85d632f8624823ec154e6eceae97c274c2cf61e7b04bd838ec1a76173b051382b9c1a4e51630ba6944be2e660a9d05b182732fc5f0c49062e82ec43f6216c90bbd823ec15f60e3b0b9d82aec138e092705b38389c13ce77c70ba692e4c197a1fb4ba17c340cfa9d542fac178340cb1d665cf2017560be12ee402eb417c5a0c10ee0b4f0fcf87bfc805f4ccf1f3682a6c3d36099b050582c2c1916178b0f658222cd79f3171294b52f3e14160b0b064585e2c3d96088b294b5773e13a6734f0b999d73ec8261ee6aae7c3984d44d65cf8f5b87ab412ed79cfa6fe82ffab39f55fd04ff5a73e16be1ead0f4f5c73e2eae0cd72c795873e18921e8905d888a3411596ecf9f46836729d9f09d30b999f6e41a3a7434a367c23ec154e1ee726335ab3ef3726b7ca567c31243ece0ce73e9085cec15760aa705bd93882999f540b39475d33e3d962c4d39bb5933eb7ce3db2a267c308c86e578cf8400821743cfa0b7d05ac91224e21209f5056082e02be9f086f15308852456422a68aba7dc7cc4f7a728ea3a7d5adce51d7b4fbab983952b69f2c5931fb5ad3eada60cb8a5a7c9ef4a52d734f872a824d4b715634f859d9452cfa1d7d4f872a9e63c15e60935059a8f00410160bf30ff982b9c3dce09e7071d85cec1576167b059d82bec1c9a085d0f699893c19460aa30619828cc14ee175d0fe99db7417fd624f840082124ff1e08310618838c43e921fd7045b87edc3e025be304bb9413c54b60bd6a827c5da4c1ad604f864c82a64ff457f8f9ec682414971e168f0f8f82d7cc31616f70bb482e94e8ee66d6a5c7dca3c1cc2488b38f99fa9c58b250a7046f92a5c3f1243130f5f9587416dd798fbcbb83824ec1e0e4d374799a3c3fae168f0ba79222c2f1d6e8f845b87c7c2fbe488b046f59a3e7b1a090523d382adcb11e4a8f854f9ca3ee3e6648f06ea8e0b413b61fdb05058322c2f1609cb2e5d5923e3da647d729eb8b132b11f0e613b9092c3cc91664f2a847c5c84de4d608f968e83952811f6fe7152d5fc3e9e1e1f88af87c5c142e861f2ea787cbf042da60ad33c879c89c11c60c933b499fb1a961f1743107e5cc3e69d2179d348b83122861f3d8d23d35f43e18920a3b1b7e8be141c7608692ab65943e160a0dcea287c27cce761790f86008395418ba6d130b828bf04e44e0ad305ee837f43e720c21042c5d83e10ba1ed3065182a8c3d460c330519829dc159e0a3f0bae87f4c120a79f70b9285b543daa0e4d26fb98fdc12a60bff062e8274cddee2a5b051d82cec19767de7071d85cec1576091f05b387b9c174e1f2517e085bbc2da65017056958fde11b60adb050582c2c18164816a6fbc39541cc26ef705ff98ddcc6e579f7bb7b839848aee0abf072a82b847b060a6505a982ffcddef0e5531bb9922aedef08013b9083934157e64f7162682da412d20acb050585e2c19d60bf506fa836d41c1a3949065082742c9ef446b040090ddc17fe73770585821ac2dd60bf506fa821d41b6a0b81390587a842d420975152d90b643f7e091f048e97362e6ef084b0f65972eac6ef17053eba50dde13e60b53046d82b6c2db60a0b058587c2ca5b9457784a682afaf2ef085d0f6998edc2e4a6a770651828cc14ee080f072a8399410ca0bff0b77827cc3ea65ba735538236ad4ef090507268f6341caa6477069b85bdc2ed27477073299b5ae8ef096b35539a75ac8ef57b7203b9a1dc13e653e6b43bd4f9c1caa0865067b9fa9cfb4d40778bb49bedcbf6f7c9723eb5bedeffae2c5917568e0b2af6f080104248395410620c3105eb9f58c2ed260d7385c58ede100208492d6b87e34cd6e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d3051d82cec1c76173b046387b9c780223b2eda0c25b4fa9d9b41862e82cec12f60e0707238369c469abd4135a7827c417b208fd164c883e41b11bd41862e82cec1c0e0da711a69ad3c147a0bd91b406d5061a067a3ceaa0c5e2c3d96088b4f20695061802475731a785cec12f60c0707038369cf1ce72a70fc4822e4d69e7f9ee8a0c2de4a0fe0e550552826942fde0b6f06ca820549dcd9e41873082414a52dae41b27983984120a4a8efb20dc73c1a0609d6eb20f41043fa20b376320699069c3e0bd6e320e710584821ea704d38369c1c760d3b0b9d8271c124e0b6706f385c9c102e08fb0f73ae40384832fc16e2087b9d7883173b3a45771061a9ad440ce20c229c154e0e3b0b9d87a9c15ce1f6729b975106d3fe537305b385d9c3ece08e7071d834ec2e7608bb040382c9c3fce17a706338241d7d01d041ba4585cec11f60ac705538299c3dce17e7060ba920416ce17670473838ec1a7608bb051d8201c164e1ea7069385e9c120ec5810bfeab604142e1737065b831dc3cee16b71f3682a6c3d36099b050582c2c1916178b0f658222c120a6bced6c0ffa041aca09975cc07d60610ba0ddd0f819c91c1535e5819f36a96064232178ae2c0dc73dd3020d655cc0c227c12be8c010b4f7a60703020c0106248274c12620d310598a86041a3a512ed0c0d531c15260cacc0c0cbf05fd030d4d5f40c30041caa0c5d04e98288cb026091d3b7f824cc15260d9d3197827b418aa0cf306c685a343f8620cd0f96828f410121ff1046687d341482083904cc85ce42f7a170504617f20613b60ddb05ed8282c12160b0b0715828ac3d360d39049c88974c3fe16d8d240c274d8802af010b4f8215c3ebe0abf045f82a7cd3fe880105fbafc042e6609d30482bfc042ffac8010b697fc06ad6eb000df80c2a4c15a617fd048291d3b5e030801042ea2c04196a0ab50b5a87ad4172e171f044f8377c107e0c810fae9a7fd100209f70482bc003160308010424a34041a2209970bab8335ce39e69ff4400af4067cda0917054d8282c2f16cd0184828e8631a03be0106b294dcc3d4e09a7071d834ec138e09270b93ae406180209d3530085ccca98e0b630f769df1cf78e0cd3064185cb42d9a09cd0686828843f69be01fe0085ff45f8209a705d3834ec15761727065dbc805180258135300c395415260d1d066983674c65e08cd062a919a43e59ca0186249fb7c2d91f20184afa2004fa9e080f0482827842ed2597f2fa77f00615a616d30f4982a4d9802095f3fe37300748028c01872a8217ccd16090505828f5b4155da401d4008274b88030a170b9b832dc18ee1e770b5bba006120a402ed400c5ccd90031eb313966200654b6451ef800c5da4858db001855b92a3ba0030c4905738279c1c760abb045382bec65195fff855b825349c3d4ffface38a96aefff1f97065b85c7c1bbe3abd26d79573ad7ff094d201752ffe120a1769276b54ffe434263ff8bbd823ec15f60e3b0b9d82aec16ce0da704f391f4a8bff094d3cffc25b49c3d59ff9c969a7fe14760cbb071d82aec97e561ff8400821743d420b5904fa85cf41bb976ff860b9133ca98d66ff840082e043d621f210f845abfe1a066a66a57fdc79c2d8a0b71151e58bfee6fe0e54a17fc39541b2a1ed9227f85cec11f621a133eb963fa89ff0da72fbf9839ab1ff0e5504e982c1c3d0e0ac70f7385ae4c99e1f34afbfc300418ba09bb07038391c2e720dc10f4c83044147a09933bb35cdfe102a0899272d58dfe18460cf2a1bfd00bcbf6e17fd056982d9c11ce0e3b045d87a9c120e697eacbfd133cb025697f8ba1883f419720cbf05179813c18b97e7f9e698f082bcff4e7f381097eda9cff0a9b0f4d8266c14160b0b064585e2c3d96088b223f5c9fe2eaa0cd50f6a8e0b4447a0bdb0fed82c2c19160d0b04e5911fe58b25cbabc3fc3934120a687fa7cf85afa90ff0849202f83322a0ff09af0517832fc2e7e08df062b85afcf1ce173b047d82b1c3dce3c010b869f6fc9b7e178b050582a6ceb7d7dbf8f6582c2c3d3675bea6dfde6fceb7f70210f5f92934dc5a528abcdfc200410920c49072a82a6c2d361e9b04cd8282c12160b0b064582e6c171617cb051587eac17b6088b2e5d922fc2da209410f4882e0419920b210b9485b241c2a1f350b8a821541752081d3009522fe10020849042e87b4c1ba27a130428834843d520ca9226c8a8f42fde0dc5043e838f41a8630cb0f8154cfe16f22d6d249f826e49cbe7021054d87a6c914e44a7050582c2c12d60bdb31af524fee47e178b22538282c15366e3f05b69809adc7f080d072a832fc2e7e08df062b85afc3d7e080b388f949bae47f7fdf38109229c854e0a9b0b4d87a6c13360a0b048582c2c1916096b0bf585aac2e560beb05ed8222cfabd403fb6af87b4affbf6fdf05b687afadfbf1ebf06248395413a6080b046f94f7c2eda1f6d0f3f835fc9ae553df86248274cbdbe0cbf062b97d34949a5b130b9d9ca9c3f121f471ad998cb415e209f12bfc85b2412667edf852a9474abdbf0c010f6b92d9c16ce08e70673838ec11760abb051d8241c16f635b3045c9ec84e54d7cdf872a82c142e0a78df0f6582c2c3d363e6d25875e37ebfce4e5f06819c084894e42a7054d85a6c3d36099b05058242c16160c8b04b585fac2d56172b05f582f6c11167d5f31afda97c94be0bd4beafc7b4c15726d5f93068200410920bd520af8254416a20a51066485fd417021fc90ba095ae282bf080106e889c041522508ea72fc5d0c165e0c2f0f978225c16da579f05175a97ee8be1ed2a52fc21241bca0cc904a89317a84bf0c49072a87da419d216c8a62fc7ee41ba1745f8b4a8cbd2a8bf0acb0f658272c14160b0b06458216c3d361fdb381095c9a80bf1e913d095fe7e44826b66afcfc3954160a4a66a7cfc228c2dfe402eabcfd2e7c11461677061f85bfc7ada0c6ea5cfc20041caa085d0fff9c27c196a0ab5056f87b7c1bbe083f0b579a67c1a06719f049f5a67e1caa519f38cfc202ca3dd519f872a824fc13e6) (ReplayFast.packedGroup 6 0x16c90bf687b246cbe0a0b0bc582d2c2fa21f11059485cc4123a41c70b4473c461802e8e10f6c82214144a0da11d9679c4616f2ec110b7287d5412aa516b4308a444416eeb3110f878a1b43cdab510d988c21243da635bd050585e2c2fa22b210be4833242d96363304858374c3f561f5b1fae82b136a2395116a88c5ceca38d95118424831241caa08fb05838321c158e0a670f7387ae43e6a0b956b0885b243e661ec96b706444616da43d30b9d823ec160e0c87053387b9dc0421eb91436b58443e6630c71b19a0783ac230c492efc9ad542d920bed2c3a6184618920e6104f082ddc16da43d324f996c4cdc5a7a670b9d87e242f1290110fd487d1c2ce216c96500826c4a05a5cccf608c5d0c1c1ec0110730beb8413c20b7705b690f4c93e65b13371685cec3f1217893f63b4f842e6216710587a40443e1e1f253e2e640461802411304f88c5cb80239de128b582125bbc29ae159f085c543e2a0a950f878332597c20b0f0458836141b560bab05058242c1a96174b3a0985a24135a0cf0e5f0c3954102a3ae9317f6cf86447a44bae9f0c39542e2a1f15701087c3c1c2a41133ef38a96bbbc30d431b1967787b3c2e1e105658282c2f1617d10f88a6b841caa0ca50f5287c3c161e0815044c98debb3c30e550b748868416ee08fb065287a942e761f0f317f82c3bc3c3bee10f998c31d03c30a0b0bc5912eb7dc30e5504e9a6b84194a1ea50f8782c3c102a5d05317f75b86618e36330505833242f162b20c370c241555c1fae1872a85ba413c20b76cd70c2dddd5c30b6d270f6ab861caad8e10732825343cdabce0e970c395485fe1ed906ca99f5c5f8224ad2c7f6f387f1c2176904f09a99c135a1f8f3a4585cec123a76ff31978243c54c2172910a48a9a3f1c34e1f05bb6e386fd9a42d8ec70c395531c30e3528b57a3863db244fed470c20041caa085d0fff8394c13e60d0354b087ba413d20de905f485fa41a2e17170beb820dc191e0a8f04c78313c1c9e0d4f05a78233c199e0b5d046ebcd841c6a0d350b7482ddc120a094d66507cd8746c20b7705d282eb4120a87c0d1b0c39541c12090504a6a7085c182172504d282c3d4ac28f21061a82fcd6e82a0c1152d9da734ac30e550b8282c141c1e090f05a19ca4c7f262e42d4b0c395410ba1ed30fffac98411460ca30551828cc19ae16d7053b879dc159e0a3f04bf823fd2cc2080f0b7482414129ade20cb30c2e94175a39b923d68236c15b61edb050582c2c19160c0b04258332c129a4bfed930cf635e8c2ac616e30a09841caea060c130c7ffdc8c20d575030771863ffe099f72308367b58c31fff04dbb9184176df46185d68253413c2b421357f791861caadba14c3085ba4122e0bd70b7ba818330c3090578308245c17ae16f735ff7c18780c2dfa10fe88285c2e6ea0618526ba00380c30a11070b8365c149a4cceefd0e9e84eace8fa1045b87c7cd7fd8fa1dbd085a3c8bfdb7a1b5ff87f5ce2c6bba123d369e8615ae1677072f82934d0fdbba18b569387bb7430e55055b8215c17ee0cbf0b5b85e3c11be16bf0b4f8315c153e16e90482b6684961e95a146d085c95b68216ad6ad063687298216ad3b90b56869ffe64f2cad0c7e3560020e613b90993cdc34216ad4a607668678021ee70b9d82cec54b6734ec4d0c2a94134a2a5b0bf7a6d0416dde1a18552826942fde0b6f6b508395c136e0c4f056f859fc12fe0b7f0b9f8340c999dd6a1872ab5085684294217450859a42dd2f2a1055b82afc117e0b8f0faf979fc17edf2a18400821741a06f4a104f4837a417d217e90beb8353c119e0b5d046e82ddd99430bad04f09fc6be943085d625085b7414ee080f05d2ae0838943f8a17a10827dbf1433d8d373382eb417ae4ccef450c200410ba3d8d4b908360413d20de905f485fa42fae08cf05ae82374171e0d03479083824174a0bad6d6063c8616ee9c21357583984da359721e89082adc157e1f5f699085ab5d642ff01572082fdbd64370210f4d82c2c3d96f5211626979fba6438921381082a6c3d36099b050582c2c19161ecb04458b135ea420ba5162c9285bea430e5505fbad504102a08995c9085cec16762a5b4da06e4861caa0b07064382b1c3e6a0d952f2d6248783827d4f05d29359ba243085d0f698340dac4216dd065182a8c14eede21d6108254c11b60adb1ec18282c16160ae138f7758861002085d6510832d4156a16b50f5a87cdc19021f5d75e085b54858dca21c11083824174a0bad5c60a4886100208490418830c4a1ad8221a66782f5dd84216ad2fff670862d5a521ef610c25b4cd1dac218b5682eb518434e1f04077d086175a4cc6da10fd90410add42184f9a5086127e09d705ff827fc3d9e582f0f5f6e0868f5a08db135c96d3bd0430b6f0bf785adc2f1e169f0ba183954b86e0a2ef010c395411f60ac70f739097c91cdbfc1a1e9967fd10019fc18fff87cfd5f830a4d2e8f73f061c9a17692fdb7df061c9a574edbe0c20041b5a3dd934b39918c58b2d0c0c3e0f6f058381fbc18bb483934bcfddbc1872a834d59381ebc1872a87ffc116a0b970fcb87cdc196e0d8f044f82b7c3dbe0bdf061fb37042dd209f70faf82eb5a981cdc1872a87d7c757ad4c105d685ab413ee99c13b909573cc6e64b9f06829b83333830e55049a9dffce69dc9c1c660b47042ed2235b5b607470709820801042e87ba5d181c1c1de60838242ed2eec1041b832dce52deec1ea60a3b04eace0856c760edb043dd2dac0db60c20047bb269673ea79918c58b2b8c10436b4304167ddac184008395410ba09e906f482fa42fd2098f05ae82374fc820b8f049a8253413c26d1ade60f33043dd20b1706c7ae3042f1dccc1da60a3306e39e094d042b6d3072982d4c19d5e915f32983c4c1041bae3042d6dc4c1ec60a1306fa9e4d675c60c25348a1dd8c1840082175d18309e906f482fa42fd2098f706082ddba1831771264b82e03c183ff41072a683061caa0e095fa0bfd0614ca39badfa0c39542e4a0aa504d287c3c161e0d953c75add061caa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c210bf782254c841faf1842e87b4c2e86a4f146788b1641c160d0b048582c2c2d56172b05ed82ae41c860ddd7e78c31f4fcfdbcf18730a43c4135e728f0bfea93c519e317d105e88ac8415221e9105288e52349e3178b05058276dd1e2173b0f7385f9df8e1e8f1862e8369c3ece16d30fb1828f43f7ae370c878c2de49cfe727f394785ff42e860a2f43a89c82cc2d6085d0f69a45c546e20a0b04ed8390c1a860ddd071987ef43f667fc70b6982d9c2ece1f67071d834ec2e760ae705f39342c8eade3718721bd60346e308490624839542f160b4b04b582e6c2fa20bd12e5d87a441c16170b36318242c3e1617290f548314419520a2b0fd5826ac2d920bd53a0983854d7263e3d5e2885fbb22e3080106008217415961ecb050582c2c2f160d0b0be882f4415220b81049083144148209c105e08390c1a860ddd19d487ef43f66adb13fe385b4b54e30bf75fe0820349416526ed938c2a6c3d36099b050582c2c1916d540c138f590498cdfc718f698274c18860e430ba18350deb020a2f071987ef43f6617333fe39ed3b48e3094d4238711c616f29fd0c238e46c577623d8d53d8aa1c57b61e871c2d8834e350e35f4d0b9d91d5dac8209e16ed89f53c7cda0a9b0f4d8266c14160b0b064585e2c16961ecb04459af3c100208490418830c5aea25d62d3d8c200410920d115e809c73b77630e6143a8a2ec42eae71cf72c08b9a3176383b16ed88f634100208497400820c418628f50c1d8c5fdc17ae6bfeded8c2f5c805dddb184d682efc3d6ee800d6d8c317416ce1767071d834ec144e1ea7069385d3579620a3cc2d8de33df901f9b1842487a5c1a6e168f0f8f85e7c12920a9f04a6a0ac5c36291b187049e7fbc36316f70bb4a7ac5956209ad0f4faaac5f6a19eb18f52879bce22eaab104d69f53c7cda0a9b04cd8282c1916178b072582d2c1116cd010be882a44cdfdaab1eb2087a7b95637d4f1f3682a6c13360a0b064585e2c1696088b276b60ac613c2fcb1bcff85bdb79631f6306e6772c736620e617598ad2c42e3e0b5f547082a7b696388b1049f87b3c13ae0977069f827fc17fe09050f5f825347ada0a6f061ca40c3116308016858836058861d0b1842eb02c42dbaa8e1055f702c610babf31066ebb0c37e638e317b98a3cc41002168154708215b1e6309054b987dcc610020981547082adb2e630e4d35139ca3ce0420a9b0f4d92f3c1335db31b23385a2336638b317598c363c139ea8e10bc762cc728628e310482b74c4127e09d704ff82ffc16be1ebf5e98c2534b05ddd3184f9b14c52a62a8e1045f8215c156e0abf054fa08c32a63083f1d5ebd0843ebdc531dc988eaf5086209f6dc98ea384117e0857055b82afc153e0bf7723085ff4160670215aa0a95043d3609b90fc682c2dc3421ecb1626b4504a67e09aec718c22d411bea8e1069f758c63ffa7021054d85a6c3d36099b05058242c16160c8b04b585fac145616ab0b9582fac17b6088b055c900fc1c4661e6c118c2415f781fc3187269c73c9672a58138107b0c751c208bed618e81842f1dcc31fbe08c17415361e9b7c188266b2863080106c087b3d8863a8e105c7610c6b98e1f5efc18c282c16160c8b0bc587b2c11164b4ee418c20041b028b5105c76c0c751c28b50e818ea38580619031872ab00c41cca8030e018e7f450063097704eb82ffc13fea060cfe8c39543ffef7d10b9a945ad36a1f7d18400821241caadb510405a4f441a221757066b82414129a71cf1f3682a6c1416178b66808245ccace4e1ec9e8cf63410ba1ed3526882a8c2d461ea3053b85d74120a094d52e885ab51842b5d184d687efce916d04163a869747c9a20e0904f085da5e9a21e6d250b9f53c141617fd0565830ac2f56091b4b688247c95fe0895139087b251da21fbf4e2098ffda082d001263363b463ee2092d216c825d419b196d1872a8274c3db20d9563c8a8b442d26099330b59ff1c2da60b670fb3838ec2e760ae70553aa5442e65a2d1856982d9c11ce0e3b045d8261c188e0907273385ce4188a0884fa68c32943d4a091f697085bbbc9a3eae1040769346100208495030820c418620a310f8082414129ad75147a882f5cf2ce7d4f0bfe8f9b55d22bb510b4d82b4c126e090b06f1828ac3f562a3d216c63d461c125b591a8ea4883aea316ad5320826b50ea21eb6e3a8c5cec8ead8751eb20bed4778824756dda8f05441ca9db518fffa6d461aae0bb70482abf0396a31ea5254562d4610020e55042e87ffc3dd209e906f482fa42fd20d170b8b85f5c106e0a8f04c78313c1c9e0d4f05a78233c199e0881046e87b3c101686e10bfe83994120a235b68a86a54618920e5504e983454176668bae8a8c253502a216690bb4a6b8382a30d9570c860547ce22090f28b5a4945ef220e6104f097e7c16ee173b05b6aba4493e608fb0b6982b4cdc5a1f893f6385e243f460de30b9882c3c2ce290110fc2ae3843e1d9251872aae145b8a20b77065287c3d78a30d9563c8771461caa09d305b690f4d5d2216d30b9d87b9dc0420d95042a87c3c2e661f250bb182c3b70a30e550beaaa1441c12eae0d428c31241caa09d305bb832943d4a1f0f058782055d1c20a15060a8383c2e7608fb0f7385b242e66172914f97de461caa9e9106cab864416ee1e6d61c871e4618020e550f9a9b16c118e0ac7071d85cec14760987062397e7dd1c2088506e096d9c9ecdc391860083954fbceb9910f9a9e99cd8b608c70563837041c76173b05208261c188ee8e1678885fc4110a4f66dcc8c31252322616b28e385b242e760c170f8e9531c2d26637ec8c8d7e041ca9e19185b6aba44fbce0ad3152d85a4ca3a64112cf48c7c3d6d229ae0d748c2d9c1c760a3b152d9d75b6d23286d072a879b5292217d5070a82455aa220c49047d85f1c184e0c17112f92b1c2d92089d5a4885bb4edfe1ff5101d8308c15a21f8f0bc6859c419e6087505448378cd17a0b4ada48c26b4edfe1f8eca48c31241caa09d328e385cec11f609fb056387b9c3e6a08550fca85ccceb26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb03105c765aa70d521f57043bb1aa740c20cbec354c7ffd35520d5705dba7f03355392a9072b826dc2dbe0d7f695485ab5e651d2a9d030a60a3255308496c5485d24166e08b70b3ba72a5ee620976ce54c39541ca6080b5a5485ab512520ab6da54c2adc1caa094d7a14a12a531c2ac88c254c395417ae16e95c44762a7e1528cc1503083175f652083d63947c2a62d5a90a9056bbcca3215387295d94782a613e680a8d054c5c5d0251c0a985d2a02a61ca6a729547087ffc3e7e173f6dd08f634171e08010424be32412220d117e1869ca61ca6ebc0e394c39358c518729a3d3a7f03f65308df4c146eca63ffe1f3f046f832fc2e7e16b70b5fa0ca3e65347a7046f832fc2e7e178f042b824150653e8290b56ab4a4153ea8e10f3682d7b5a530905218782adc117e0857749485da410da0b3f0f36aa32413e60ba55be0764a65f82466710d07a4a64c5aa8c904f9b9183125308010424820c418628f513cb3784a63cdaa8c8d094c23dc160ac030c094c30043ffe08410620828441c2e0d9705ab8235c2dae9628db14c315d51c27b66cb14c24141c9ae8016314fa8a42d6e0cbf062bbf0a42d5a9228f514c27cc3d7e16b7062b879b5d852dc294264648a79f8282295464aa3849acd8229ac75898b3f85316bf4c146f0a63ffe1f3eee14c79fc1afe9828f614c7ffc173e0c5f06afbe0a3e8530e554a1483995ec91942986ebb6323c8530cb77b24824fb88530e550729b9323f0530b3705478227d3053173f7414c5a7d0992aec90fc683955701283c965e4a7f2410161ff305f9b632504625dcf05fb67f261caad7c9072983995d812608f4664a2a23af930e556c64ae32417eee46105329c085ae12b271107e9f37ca8be2c4ce5e4c39542cd21735071a85ba443420bf730b5979fdb19183c9872a85c9563921735041a834d42dd208e910d082fdc3ef608fb7f8082e943d4a0ca5069d85cec2ffad8c961f885fbc148e0d872fa6b3c44135db1c9c8e492c3dae1191c9872a82cd410163c016c6487b9c174a173b05fb82ced1341aec9eb64a08c41caad8c90732b5323ad930e5548a4830e41caaccc90729b918417ee0a650bfe9c08415361e9b04cd8282c16160c8b0bc587b2c11160e4d1626972ec2e860e616b18883f5499209aee664d2f9da9918cc98bb483934bcfee808ea64c39551192e4c98405bd9234993d70928a59e39b099309f350647e32613e68230dc64e08c5b19317ff069f837fd1191a8c98f5fb2326149a9420c464c7afd7a62b0c98402830141c0a903105376832615e61755066a87b541baa382d111e8276c17b60a0b0585838ac19d60d0b0f4db2d241bfe17ff072683954e4fe0a0f0b7492f9cbe1edcb0e5a4ecd241c9a402f065f6cd26f0fea14956a4a8185fa920e550732b8523fa930e55071a8237dec921f8d7f806b527e292854925f3a5824129a31711b8c9bfcc2fa26b277f84615261caa0e35069a85ba41bee094d1b8cab925a06208f6f8a4c39541ccae14948a4c5ba417ede149a587a5823429317231f36839541cca4b0f4b0485ba4e4fe0bf6d724ca5f4127243e774387d927f4920a11070b85c5c1b2e1f97046ba818418adfa49872ab26252c128c496824834dc191e171f0bcf82c142e0a0caf0fe782a7c129a82b17e5885da44cda3e6d3ea7826b52b121e9ec624c200410920a810b40834442eae6fe774248245c10aeb84984a6b3405cb0271cef424d023c10ae4acf04a6bbe242ffa71cee824f20c50712b38953c482fdc811e6fe72567bbe25be122fc0f7c4cccf5af12173b055387b9c46ba34e8ebc4c25ec3ff60da73f8769e2610ba094d5dc4833750311bb89872aaae2413eeeb89aae7b622357133d6d072a82c15831208f6d9c4c395417ae0b05204782adc129a579ec1c4c200410921769258782535cb1209810418830c43f6e8f516ed8a5627788246cef2c4cf6341002085d5030832d4156a16b50f5a832043eba42c6e4c4c8684b34e0afb0b9d82aec1b4e1f6704f3996cb8313408f2bcf606261caa08d70bfb85ba5ae120b05384f6ba261caa3e6d073289a841536099b40448282c19161705058285e2c11161fcf1ede832bbd5130e550b7bb2a262dd291b0c544c395417ee09650b7492c3d54e1e2898400821243fa2083106188385c3f6e8f516320b76c359130e556a4487f441c2e0e65524475227091276217c44a9226fa9ed6416ed86122618eee800fc44c235c999db889870ba9903b1130b052bcf6622611aee800f444c5da413c209ad1b9e9285c10960a0b05858302c15961f4b6d986022643429608ff84c86b4ca1e0e54ef84c7a9c1b4e0e3b0b9d8229c11f6730efb84c39541c6a53feeb84c21743da6dcb10729a58242dba1edd055185a8c18660cd7053b8257417a60abf04a6b8c252362080ef184c5da413c20c396238ad74410de7d4f467885e2c3f16084b05058242c16160c0b0565837ac1236082b0ff587c6c3e9616eb65a885bbde2121fbf6b209c45be2130801042487ffd1c120c75067a825d42fea174305c083464152256b93b9682f2415d98e098400824b42ee2242d0f7a658261002085d4e04bb024116a0cb5055a85ad43d6a0b970f9b8363c2e3e0ddf064087d74120a080d072690b1cab9e176904fbaff04a4dd9c098647b20c3d81309057cd8a90242f2e08b70befb9024149a08def204d00bc11bda409ec0482c5c3faef8098ba7ab0c370130e4d66187602748e20e4d7df87a02610ba1ed30bb49c9fd9f82174347f8a33c458b20e0b06858242c161616ab0b9582f6c1c860ab97e78bd6031fe3085d0bc58282c16560ab90721bd60418fa0d4318637efc610ae0ab7045faa9c41c121769061ca0fc4194a1ea50bf782dbd87e2d2e104d770fc616f2e820c1f8ef3c4be9a5b133ba685cec154e1ee70bf3a09c5fe020b3f0bfe939fce4fe437f06f185c35f5e209af70f885d0c145ef1f105058276df8e1f1f1d1b88272c19161fdb7e38787c658b208e104b08302c1c160d0b165e8282c12160b0b0bc582e2c3f561ecb243f85d0c145e) (ReplayFast.packedGroup 5 0x1f975b1482d5b92331fff508c832dc2f6e16b75470879b41aeda119c08c879fd67d181198fffbb86413be1fdf071fbcfa3dc331fff690cad8641146f3e9047f6d8663ffefa190bbf833fc1aae0b9f0f6fb2063f4339fe94d0c8357de7d19a19d50c879b51431aa19848285afdfbd18a19d47085ffd6192fde8e90cc7ffc17be1f7f065faa3843cda0dfefe0ceefa55832168305ef87bfd8d51ac19c60c8293d67d18c19ea0c8363c159ef808ea0ce9064196e1e774754690663ffebfe90bbf823fc19fe0b5705cf87b7c13bec8198482b7aa5a03217035e147406778520e555470825345ada449f0582a40c37fd397e977f4a7fa6187ef3e8f7f4c3175e7d2083d045185bfc120aa0617e1465fa63f2e16d70f6b8241418ae094d41f46efa63ffe0a11050b82c5c1aae1f57056bbcfa6120afde8d9f4c24143ffe095706db829fc1afefde8c1f4e622511d1fde9faf48395c136e0c4f056f859fc12fea0610b9f7d7a6100295e906c0b5aa32bd30e55042e87b4d11d216dd055185a8c18660cd7053b8257c147e095d05e982afd51c20bff0405a07a5bed2080ec0f4c38241caa0c390732acba43f1aaae904d6945ac13c217690f3683955ae1266b7058285c1410de172f1b9eba2243d4ad4e8d574c7efc14dad6416c94bdc2365d3094d04f085da4a2d6fce90fdf829b52b11fce984d6bd3a43d4a4a1705058302c1596441725457d3a62dde1e6d388b753a62f161f8b04258282c12160b0b0605837ac1236082b0ff587c6c2dd6f108c474c200410929f690b40834442f2e1757042bae1241caa09176fb4c253595119f699ec6bdda4166e089f503085a7beed30e557bd4b51a5bcd2b9696f54aa3847cda1703054d87a6c13364be7050582c2c1916178b0f658222ddad20d3f06fb8202c16da16e97604825347ada4016f6b4f23241caa080b04a6839550ad216e905b6b5c24160a1705208f615a61caa3d6d50946e5a610020e55042e822d4196a0ab504fbb1ea42dd20d03049f92f9c10160b6d6b849dffc757ad888ef34c20041caa085d0704a8184116a0cb5055ab1ea42ffa0d03049f8202c1ccada6904f0bc9a3b4d316ad057a826b5c8520cdf7b84b5903e4d33abd0bb487bd42dd60b0b042585f45d8d2219d0536bdc25a082e428f634c39542d22082f0f36985ac2e0a8088ea34c200410920e5504c0820c4186208b77b98b7aa412ee17fd1f368202c15360a0b073282d2dbf521e6d621487e34b6b2ddb17b84b8a23bf530e5505eb9e59c2dd2c4290fc69387bef530ab7046f87d7dd0524d677c64b84a38f530e550fafb36a4127e09f37054b02a4154a09a50b92827dc17de0d6f0b74ab6a4186a0b3505f98f0056e821ee7152d85ced3681ada984a6b58839b530e5507298202c3cda0e5504a6ae6a413ee16e904b2bae25ae11b9a9872a85da413c209f5067585bac14160b0b05658212c40da44bb041785abc1a0a0e6530b5a0223bd53a0a95b5487f44142e08374754c5adc129a8488db54e5aa5ad53))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99f06cf85e7c3f3e0a5f072f82a7d51c20b5f0405824141caac3191f36839941536099b05058322c2f160b4b0445945ac129a3171468cbaa242ed24bff0f52879bc3cda0ce3574470c661caa0e6504a6ab46413c216f70b74a0ac35a33516b3533a34662d5af6495558826b5d51195198fffbf065b2320d8f04a785e3d51c24766ec8cc7ffd9232) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb4990f7485c5c106e0c8f072782d3c199ef3e8da4cc21243ffe98990fe887d241c2e1fd705db821dc2ceef3e8cc4cc39543ffe951906b287a5c1b2e17370b4785c7c3e3e) (ReplayFast.packedGroup 0 0x3ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| neg 54 ||| neg 56 ||| pos 72 ||| neg 84 ||| pos 100 ||| neg 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| neg 54 ||| neg 56 ||| pos 72 ||| neg 84 ||| pos 100 ||| neg 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| neg 54 ||| neg 56 ||| pos 72 ||| neg 84 ||| pos 100 ||| neg 103 ||| neg 106)) (b8 : f 8 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b54 : f 54 = true) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 77, 84, 90, 109, 113, 144, 169, 200, 207, 213] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| neg 54 ||| neg 56 ||| pos 72 ||| neg 84 ||| pos 100 ||| neg 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 200 ||| 2 ^ 207 ||| 2 ^ 213).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h77, h84, h90, h109, h113, h144, h169, h200, h207, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b38 b42 b45 b54 b56 b72 b84 b100 b103 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
