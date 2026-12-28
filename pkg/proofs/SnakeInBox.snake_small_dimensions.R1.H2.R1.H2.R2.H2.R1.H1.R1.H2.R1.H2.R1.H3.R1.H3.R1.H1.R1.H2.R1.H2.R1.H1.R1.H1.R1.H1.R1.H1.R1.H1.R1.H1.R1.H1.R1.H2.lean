import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(35,false,true),(22,true,false),(31,true,true),(31,false,true),(7,false,true),(55,true,true),(37,true,true),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,false,false),(22,true,false),(31,true,true),(31,false,true),(7,false,true),(55,true,true),(37,true,true),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 4496351235) (leaf 1275158531))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 7147429601283) (.fork (leaf 37933755179011) (leaf 20342374440963)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517))))) (.fork (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 83022725570691))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40134925950981)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (leaf 42333143932933) (.fork (leaf 86321394720901) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 119691183188135269071143044) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 113811198828687) (.fork (leaf 1187857) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863)))))) (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782210711))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 48929945346069) (.fork (leaf 18143619768329) (leaf 48930482233367))) (.fork (leaf 18143619751945) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 2080595979)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 14698127515) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 87046200935750735069642768))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 125906229436549)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 22542605918217) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 95119232770189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303739076749) (leaf 129363770408741611182047396)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))) (.fork (leaf 29140480991253) (.fork (leaf 33538661720085) (leaf 64325524299813)))))) (.fork (.fork (.fork (.fork (leaf 64325524299797) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702859460757))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680279))) (.fork (leaf 65425170161715) (.fork (leaf 34638307581975) (leaf 65425170161703)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 135802505322647)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 132990990575935767857922200))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 4362592317) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 118211393167559) (leaf 127007486189767)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1646665)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 128106595131529) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 51132727140421) (.fork (leaf 59929625501773) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 121509793800333))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109791426989342860) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131406606491847)) (.fork (leaf 122609439662223) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265))) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 51133264076869) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330785989) (leaf 134705007206597)) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 135804250415303))) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (leaf 103972048137830297584173128) (.fork (leaf 103972048137830297584074776) (leaf 123709622509781))) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 1794139) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022))) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (leaf 141302345490653) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 6778806339) (leaf 6913024067)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 876496006111077417330701516834) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 135805726941411) (leaf 135805190037703)))))) (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 1908841)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835899593))) (.fork (leaf 147498100659037338362216616) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627415068771) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 148707174052606756505026764))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 70926084153425))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))) (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 139104664461525) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 2039929) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599027) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))))) (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245))))) (.fork (.fork (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358985975) (leaf 141304358985967)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4210959) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 4227365)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4210987) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4227417) (.fork (leaf 4325721) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4211055))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4505989) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4489643) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4424121) (leaf 4473273))) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4489693) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4424193) (.fork (leaf 1204235) (leaf 1138707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 1794059)))))) (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 1990675) (leaf 1204339)))))) (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 12550602776) (leaf 13087473688))) (.fork (leaf 116558433779736) (.fork (leaf 14698086424) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))) (.fork (leaf 11543273516) (.fork (leaf 123156845821996) (leaf 15771992108)))))) (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 123156980039726)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 15772074038) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 1597499) (leaf 1531971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 14228611156)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (.fork (leaf 16644530296) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))) (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 14698578004) (leaf 123159530176596))) (.fork (leaf 15772319828) (.fork (leaf 16309190740) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 1925211))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16644989048) (leaf 97))) (.fork (leaf 1275125763) (.fork (leaf 2348965891) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 9866109059) (.fork (leaf 1089541) (leaf 20341569134595))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011)))))) (.fork (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 39033266823171))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 78624276406403)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 40133852209159) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 40133852209157) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 118482109776551452418818180) (.fork (leaf 14844413698051) (leaf 1155085))) (.fork (leaf 42332338626565) (.fork (leaf 42334217707533) (leaf 42334217674757)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 1171471)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 81604190059559036492267526) (leaf 81605370723245044590043146))) (.fork (leaf 113811198697607) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 97316511015049))) (.fork (leaf 114908697059465) (.fork (leaf 97316510998665) (leaf 114908697043081)))) (.fork (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 45631544647683))) (.fork (leaf 98416693764227) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))))) (.fork (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 117108525670533)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782145159) (leaf 48930482233365))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84122774184073) (leaf 119309428007063))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 1946378259))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))) (.fork (leaf 10671595675) (.fork (leaf 103914386186389) (leaf 103914386186381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 1318945) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 54428711542787) (leaf 127005338427527))) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876))) (.fork (leaf 105015105904783) (.fork (leaf 131404458745999) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 134702859460787) (leaf 134702322573477))) (.fork (leaf 134702322573461) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))))) (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 135801968320663)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 35737953558553) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592313))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 12953559225) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 117111747289221) (leaf 136617030286625992909299906)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)) (.fork (leaf 1630279) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 127008023044231) (.fork (leaf 40136939708425) (leaf 48933703852103))) (.fork (leaf 48933703852101) (.fork (leaf 48933166948361) (leaf 48933703852041)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 59928551710789)) (.fork (leaf 59928820162629) (.fork (leaf 59929625468997) (leaf 51132458639373)))) (.fork (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344827939109294114897932))) (.fork (leaf 121509793849485) (.fork (leaf 139035177109791426989342916) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 114912858267791)))) (.fork (.fork (leaf 122609573945487) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (leaf 131405532717199) (.fork (leaf 62127843434569) (leaf 62127843385361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085573325) (leaf 102158438020456222074355730)) (.fork (leaf 1744981) (.fork (leaf 48933972254741) (leaf 134705007206611)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 141452438435198677238186132) (leaf 119311441649815))) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426767385) (leaf 103972048137830297584173080))) (.fork (leaf 119311441764505) (.fork (leaf 136903762043033) (leaf 123709622493337)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003407855771) (leaf 123709890928845)))))) (.fork (.fork (.fork (.fork (leaf 140202699514015) (.fork (leaf 123710025212121) (leaf 123710025212113))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 7181475939) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 7718396003))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 16309379299) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 130307497681061) (leaf 61029808365639)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 62129454243913) (leaf 62129454227529))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 147497805479605312215908520)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 1941613) (leaf 139104127590605)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 62129856897103) (leaf 69826572574799))) (.fork (leaf 140203773452495) (.fork (leaf 111225898279995991999184976) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 2007157))) (.fork (leaf 112434528969722038816768052) (.fork (leaf 136905641074869) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))) (.fork (leaf 140204310323415) (.fork (leaf 151729562424653919393988790) (leaf 66528440393785)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 152333840858011647692439736)) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833435))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 139105067180253)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4260111) (leaf 4227345))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 4276501) (.fork (leaf 4260127) (leaf 4325665)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4358441) (leaf 4292907))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4292941) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276569))) (.fork (leaf 4227421) (.fork (leaf 4358513) (leaf 4440453)))))) (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4489629)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4440485) (leaf 4473255))) (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 4555183))))) (.fork (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4473269))) (.fork (leaf 4424125) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4538831) (.fork (leaf 4522451) (leaf 4473301)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4489727))) (.fork (leaf 11543863340) (.fork (leaf 483339) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 745483) (leaf 11543085075))) (.fork (leaf 11677319187) (.fork (leaf 483347) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 745491) (leaf 942099))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 10201096216)) (.fork (leaf 109961363914776) (.fork (leaf 10201292824) (leaf 10201489432)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 745507) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 116559775957036)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))) (.fork (leaf 11543666732) (.fork (leaf 136350985551916) (leaf 100067235512366))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 109962840309806)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677818926)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 12080078900) (leaf 13087703092))) (.fork (leaf 109963242962996) (.fork (leaf 12080341044) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 12080537652) (leaf 12214296630))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 116560447045686)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 12214755382) (.fork (leaf 548923) (leaf 13422362683)))))) (.fork (.fork (.fork (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 876603))) (.fork (leaf 942139) (.fork (leaf 16643981371) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 745539) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14227824724)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 14228021332) (leaf 876635))) (.fork (leaf 942171) (.fork (leaf 16643981403) (leaf 16643981427))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x69d029d404ea1c740c75811d021d400e83f6b83ed01ed43768176b01da0eda836d016d7866d026d4036a1eb40eb581ad06ad41568056b872d032d40968116b005a0f9a83cd01cd7c3668166a03350e9a069ac0a68326a09340135c3c681c6a06341a35828d008d43868186bc0868106a00341fd583f501f5437a817ab80f5077541ba80bab0cea04ea807507b57e0ed406d50d6a82b500b561cd40cd5026a046ae00d41f5507aa03aac36a816aa03541d55e0d5405550caa8255005561e540e55032a0d2ae0a5402550e2a062ac08a810aa00541f95f07ca03ca86e541728072b0eca06ca81650665704ca00ca87a503a5606941a95054a014af0e4a064a81250225600941f15078a038ae1b140b15018a0e8ac1a280a2a19140915fc02283c2a0e15030a0d0ac1428042a1c140c15c0828102a00141fe583f901f9437c817cbc07c83bca0de502f20cf2c13c803ca1ee40ee5c0dc835ca0ae402e587390339409c811cbe00e41f6507b281d906d960b6403650eb206b2e0564196504b200b2c3cc81cca06641a65e0a6402650e320632c08c810ca00641fa5c1f480f4a1ba40ba580e9076941b480b4bf0cd204d2806943d481d4b03520d5282a900a970e52065281290229600a41f2507920392f0d92059280c9074960d2405250c920492e01241e2507120312c3448144a02241c25f061202128209400483f8b07e203e286f102f1701e20ee283710171619c409c500e20f62f0762036286b102b1602c41cc506620262e08c400c50fa207a2c0e88368a0b440345fe1d440d4502a286510251601441e4507220322e1a440a4501220e22c1888088a08440045e1f840f8503c286e102e1603841d8506c202c2e1984098500c20f42c1d080d0a1a840a85f01420e42832140908110b00420f8283c101c170d82058280c1074160d0405050c820482f00820f028381018161a040a0501020e02e0c04040504020002c3ff01ff207f81bf9f82fe00fe43bf20df805f9867e027e403f03df383be01be435f015f3017c0e7c833e013e7863e023e401f21f780f7981de06de416f006f3875e035e40af032f304bc00bc879e039e7c0cf034f20a79013c0e3cc18f008f208780079c3f701f7207b81bb982ee00ee43b701b73c0b70337209b801b987ae03ae40d70357382ae00ae439701973025c045c802e07ce7f079c039c86ce4167006730e9c069c814e064e7049c009c878e038e606381a39051c011cf0e1c061c810e4107000730fec07ec81f606f6705ec01ec87760376605d819d904ec00ecf87b603b640db21ad80ad980b60736419b009b38236003643eb01eb303ac0dac82d600d678756035640ab032b304ac00ac879603967032c0d2c8296009661c580c59022c042cfc00b03f320f9903cc0dccc173007321d980d99c0b3033320998019987a603a640d303533c153005321c980c9981260226401303e3383c601c6436301633018c0e8c834601467c3230123201190f0c070cc0c3034320a180219c3830183204180819800607fa41fd00fd3c37d017d203e81de9837a017a433d013d3807a07ba41dd00dd30d74057480ba073a7fc19d009d208e900740fb4c1ed00ed21b680b69c06d03ad20d680569865a025a402d03cd3c1cd00cd21a6905340134c38d018d204680869c00d03f520fa807a986ea02ea407503b53e0da805a90cd4826a006a61ea80ea903540d54e0aa802a90e540654c0950115200a81f29e0f2807290d940594c06503a520d280529c3250125201281e29838a018a434501453f01140e14830a40850105300140fe483f201f270de405e480f2077260dc805c90ce404e4f00e40f6483b240d9035930564016487320332702640464803207d260f4807490da405a4f80d2075241a92054819498252005243c901c93819206924149004930e240624811202127801207e241f100f130dc405c480e20762706c402c486620262601881e8907440344fe1a880a8901448722032260488088900440f84e0f0807090d840584c06103a120d080509e19080909008487820382606081a0905040104e1c080c0902040404c00103fe20ff007f1f0df805f880fc43be01be302f80cf8827c007c70f78077881bc06bc60af002f10e780678f02780c78823c003c61f700f7103b80db8e0b7003710eb806b8c0ae032e209700171f879c039c40ce21a700a71809c071c418e008e3821c001c43f601f6303d80dd882ec00ec7876c036c40b60336304d800d887ac03ac703580d5882ac00ac61cb00cb102580458f802c07cc41e6207301b3182cc00cc43a601a63814c064c4126002630f180718818c068c7828c008c43860186302180418800c07f4707e803e886f402f4603d01dd106e802e8ff0ce804e8807443da01da303680d6882b400b470e68066881340234600d01f5107a803a8f0da805a880d443aa01aa302a80ca88254005470f2807288194069460a5002510e280628f81140214400a21f900f9181e406e44172007238764036440b20332304c800c887a403a4781a406a44152005230e48064881240224700480f8883c401c461b100b1101880e88fc1a200a22191104880088c3c201c2206101a11c142004221c100c1181040204400203fc3c1fc00fc21be105f001f0c3bc01bc205e019e1c13c003c21ee00ee181b806b8415c005c3e1ce00ce102708238003861f600f6103b00db0e0b6003610eb006b0c0ac032c209600161e1e600e6103300d30c14c004c21c600c61c08c010c200601fa183e801e8437401743f80e8076841b4205a019a18268006843d401d4381a806a84154005430e500650812802287802807c841e4207201b2182c800c843a401a43814806484124002430f100710818806887c144004421c2106100210c104000421fc00fc1c0f8037820bc003c18770037040b803383c138003821ec00ec181b006b04158005838730033040980118300600fa083d001d07e1b400b4101a08750035060540194104a000a0e1e400e4103200d20c148004821c400c41e0440084100200fc0c1f000f021b800b81c07003b020d80058186600260403003d03e0e8006810d4082a000a061c800c8102400440e00801f0107800380c3600160203001d01e0d0005010c800480c02003c020e000601c3400140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9c9294c3a4c1dda092d1b1485f6c7c5308171d1483d4a6c5309e71314c280c11253a2985538c4c25453080b04c04c8a614ba3829051e4f0a618020a5d077482fa41df1382986008297418c621c9076d82b6c50e208c1065882c6417f20f0704438376c10760ee7071d8324c1b7a082090e4c2c2414ba0b07045382b9c10ba0c9305e482ef417f13cc9860082c2414ba0ee904f482fa43fc60a85064383a1c1db617db05838bd0417920ef891a4c3a4c1b4e0fa7076d85f6c114e081717a08fe241f393e498600829743ffe0b5507aa823541b3e1fdf071f82cfc15ba0bdd1a0483bcc431208b905774fe261dda342097c4c2c241d260b49065483c7410a20f53067682c425b130a9304b98f1024b130edb04e3837d253130b091b1083a4a43132d091e4482bbc1eca328915d8824b453e1328984968cbc245130a1d04fa4f22616120cc3072883cec15760edb041d839ec138e0f67042382d241b4a0a5507b28339411860bf49684c2c2411ca0991072883cec1db60afb04e385f9c6ce208a906fa4e8264e620aba9504c254457220b749104ce2041d6a2c098bed8351a68132df1076d839ec2fce2c0119f885f6c19760f870577822e457620e5099f8c330c1a8e0a671cf84b7c619860e4706338e7c6120609b494f8c2e1c108e0c47076d820ec14760e7b055d8269c5e0132f18749839ec1ef60edb051d82e1c114e0a17052a83e74174a2f71870e83d4a6ee331a107ce49dc67ae20a551098822141f460f129eb8c3a4c174a0af907a98378c1e25297187498324c11260a331738c7ecc1ea536718749839441d520abb078e820ec1ea6084705d28295248e3090919508e20250e30c01058482b6c1cf62fb1846083044169127b185488394277630eed07a94aec616120e9107b282d241b4a0a549ad8c5eec1db60c869cd8c2c2415b60bdb076d85f6c1e763a009b58cee041c1126b1862e82a4c16060f03076148ac612320d589e58c2c2417b62dd10bed82c741af62f41047682d227e63098b06044bcc6115a17d5075a49cc610760ea69d98c391c1d692b31857688e8266630a1d0716830d459a238809a98c21746c820f529c98c3e74123a0b489898c34741f392131858483a4c11ca0ce505a483d4c1ef60a3b050b488c61db617e69e18c3e0c1b252c3185498344c1b360b9b05f987fcc14b608db0be98364a6fa33851060449f4670a208089de8c24cc1ea52bd1854982f4c1e4a0e8d05184b74615b60bdb076d85f6c114e08171ac04874618160bcb06ac4bb461a260abd05cd87fcc18352ad18fff82234186d22d187288ee44138d2cd190288273269a31ff305b5493461a220da504144a34611160d9b10f08344a7ea30bf3068d4bd461b360c5b05f98242c1896084b16a848d465ec23ae116a8cc38418113551862e83cf41a7a0d131bd082f0a42a30c0117a085f6c17b608c10708825441e760abb076d820ec2fce0ea713a04e1461f162851850585f2c1ab120518bed8249a7f230a9104604be4617b608c09bc8c2fcc1395279187a482e2277230edb079d4ae46658208ba99c8c300416123a91076d83cec12a20e5107088264415223e9185a4823041af626918bed82f6a75230b09073d82bec16920b1d1648c26441d513491876c83a9249230a9306f98202c17e60c0b06cd8a84412b635609388c317452220a7d04898366c18b60bf304858312c109621109488cbd8475c221119870820227c230d9307b183aca6c230e29068a4984613020db105c44a84618ba0d1b06cd83b0c14fa09129a08c2fcc14b5241185498346c1e360bf306058296c1f360d9307b18244a77c30a9306f98202c17e60c0b068d8366c12b60ec3048982ccc1b2521e1859183c8c14612ee186898db86127a0f5c9370c344416913ae185498262c1716084b05f98302c12160a5b078d8316c5ac130e18684836a413520b8897b0c2a4c1896094b05f98242c1a360d9b05ad8b5861d86356184898344c1ec6296186698364a62c30e2306c9485861a120c5d04c58366c10120d1306d482c8c17120f5d07258d186181617ea9230c29743f7a087d04994c18617e60df304c04fe861eba0bf306f54de867c420f9a93d0c2fcc1b353ba1852e827f41dfa09f491d0c2aec6b82083b0676896861d4e085c9cd0c2d241e52085098d0c217419da34209f50c2c24195208a9042883824197632a18bed821ea454308a107284f2861d260e7b07bd83b6c14760b8704538285c14aa085d07ce833b445813b21858482aa479820a5506768311c10ba0a3b04d34e4865d020f5c9490c35641786212185e58f88618160f1a9710cea041691362185a4839ec1ef60edb051d8229c142e0f9d1a10c34741ea52421858483a4c1af60f8705538205c5e820b4907ce82aa41e3a0a5511e0c38cc1ea53dc18bed83e1c14a935c1858483a4c1e760abb076d820ec1cf617e7075382d241ea60f1d07ce4cb061bb60ec69160c31cc1ea53cc1858483a4c1e3a0aa907a9829542fce0edb05c34fd061e3a0f5297a0c2a9c102e274196008217276830a5d07d38279c147a0f13067e8324a6a830edb0503495061a120d15071482fc2628308a7076d8289a7c8317eb06058256a6c8317e71320c3b6c114d3a4184008d0041a11324186058202a44830ddb07834f1061ae60d929620c34243ffe0c5f05df82e2250830b1d05a44c106143a0f9c9020c2c7415da0b4897c0c2c2410d20e6905a44ee062f76087b076d85f6c2fce0aa71ac0cb0041f392581868482a4c15120e8906c9486061ae6098305e14ba061b060bc29b40c3cc4118126818ff982c6a75030edb073d4aa061eba0981040d8f20612160e0a9640c2fcc1b3609129240c2f2410b93881840b8b00461030cbb06bd82a9c5e030951072882c241f3a085d065485f2416913d01876d82b6a5a0309450401835624a030f2505c28345252030c0105ed821ec1c120909073889806166208c09d00c35ec1ca2320184c882d2244030b490448823025803300107494d00613020b8904058302c1c953001847982bcc1ea5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0b070d8296c1e36085b06898244c11c631c506c94b556792a0d1306cd82e6c18b60bf30ff98242c1be60c4b0455837ac14b635c505a58306c109630e1182a82794154a2684982ac20041a120c5d05498865419c608e307ae8364c13060abd14128b0c41bca0ac9060482b0462b12195840082a4c63720f0504b285ec41b26098106b689792792b080105498b854122631b906cd82e6c18b609e505f28259417e61ff30485837cc11560a5b1ae282d2c10960f0506c985ec415a625e504c04b8561a120c5d05498338c11c6332518708e7941b260ed305698388c1eba0deb05f582fcc3fe6098b06a58272c1956293905c4897947fd20de5052c497964e4a08009cf2c296c17e609cb10f2c2ce414b13ee5862e82a4c434a0b39052c8272c179617cb05f98302c14160deb052d83c6c10b60d1304898cd941b262765859983d8c6dc20ec299b2c317415260cd307118abe41d852565862e82a4c15720e2b0495834ac17e60c0b050582eac1a360d9b07258256c3fd60d1304898c384674a0d93047182ccc1ec621a507ae824f416720ec299d2c317415260ed306698388c5d4a21a507ae82ce4542121a5858f82d14103d2ea5840282ce41a2926a585d885fc2754b30a51c524aa961a4622849952c2aec614a083b047689682694b37b9048e8b742714b308113488d512614b0abb1ae0820ec1eda25a09b92c3b6c7521272586e88272419820c089992c317415260e4b04a58302c121617eb05ad8c49662c20f5c9092c31741a260913079183d8c1eb93a2584b28238c590226849112c2fcc3fe635c5079582c9417a20d789412c388c13062ed11618821d46aa137c587918338c1eb93bc5873c85fc4181209b106d08ccc25b8b08e304894d7161a120c4b04558a4e4171131c58669887161d863ec586068350a5d8b2ac505844db16488a0a929362c244c6f420dc29562c2e1c188e0edb051d839ec134e39309262c3d4c718b0f6d042e4a31616123ca105a482b94764224f89ba2cfd441b8527459c028296a768b0bf30ff982eac1b563d4585b2834525a8b0bcb052c4d51618020e51153c8324411813145857283a4414aa20f907284d91611460c3112824e9161cf60f7b076d828ec114e0a171bb883a4a488b0d1b06cd82f0c19a60d129022c2d841cc208c097c2c205c77622f4093c2c7f2414a93b8585498272c179617cb05f98302c14160a5b078d8216c1b860bc306898244c166629609342c2a4c11560a5b068288a1611c60d929e42c28ac4d020bc29a42c30041d260d2d1bdc823041c620909193c85eec77020eed076d838744b51230584d2829527a0b0d2314028a4141a2525058689823e4520b0b9b0ff983caa420b0c0105848394412a20c9107488bec2540b0e0904848881618020e5104a8832841b8208c09c02c2fcc1655280585228348c1e4a0b789ffcc3e0c17852ff9855d89cc410b927f98600834341ca2095105488304411812df98600838241212087113004a7e615260a4505928344c12260d150691822cc1b252af9853e83d7265f30d931f2083d7279f30e51051c8d3e66a820f3a927cc3e7414aa09a7051d8311a41f30847041d82aea5ef30a5d05da88de41d7a0a3c95bcc8de414793379845483e7246f30a5d075a82bf417693579842d8344a4af30b09056d82f6c1db617db0bdd8229c1af60909132c8217254f30a1104a84c9e6121232a117a04f1e6119a0eb4963cc2c2415b60bdb076d85f6c1e760d7b04a88bee612220b489bdcc2c241d260bdb16e885f6c1c3a0d7b040b8bd0477620b489cdcc200418c22cd898dcc244c1b360bf30715822ac15720d049d5cc32e41f2d2ab9958c8241265732269133448ae62f76087b053d83b6c2fb60a3b06d385f9c154e0be716b44bce6188609d89b9cc39f41eb9273987238351c168e0edb0bed820ec1b4e17e705538379c5ad1293985d8839941209213986258392c17e60c0b04e585fac4cd20d58991cc210c15b1223984ad8b622787317f30ff983b2a68730d4304c183b0a70733a991b8c4a0e61be6080b070582fcc1816090b068d8256c10362d891c9048f66170e0f87062383b6c2fb60a3b06d385f9c13ce09a716b44bb6614620bf09b6cc297418763a59051d8380c14060867051e4b3661f4209809a6cc300416120a5d074983ba417d20f8f05d6882a416920e7b07bd83b6c14760b0704538285c13f20f9d07d18bdc262b3080106f989064184209809b2cc22e41d9d265985e482d2274b30adb05ed8b7441db617db05738205c52e22f409c2cc256410020d0905498272c1b9617cb05f987fcc14160df3062587f2c14b60a2b07c58260417120b5906c985ec410860bf104648276275330801062e82a641d32098106f98382c17e6090b04e58206c4cd239e89f8cc22e419720e6e9b8cc20047fd2266914f44ac6611560cab05f987fcc13960beb133482562723308010bd882ec413023a4106f9836a47ed1261986f98202c17e60c0b04c58392c42212c1984ac8de4448330e2b045582ae41209301985a48387477613fe9840082fac3fd6081b0ff98282c12160cab06958382c4dd135e9845c82b3a4bd308b9042b4e7a66cd20d5894f4c256413960bf306f9838ac115626e984c082ae42f6209049974c2c245cd20b49073d83dec1db60a3b045382b9c142e37689fb4c2fcc2fa23f309bb4c24b41d260f9d070e83d4c1f461fe307894b5a614ba09ad042e83e7452e2316985018380c14793e698631828f25cd3092d1a344d9a618320f5c9334c31742ffa35a89534c242c10360f5c9134c242c10353c69840c8260258d30b3d07ae4d1a61a1a2da89234c2fcc1895386999208256a50d3095906c98d04413953fa98bed83e9a5f530e93056d82f6c1db617db070b8205c77a13da98646833325b533cc91cd44d6a63ffa0f5c92d4c5f9c1ea539a9860083a4c7c9223491c148c8a42fc6252917a0821742fb608a705ed8ed041db608c107d185f9c76520f529054c3e3c126209091e14889043f753b2986588304410520cfb06ed8329c1a3a) (ReplayFast.packedGroup 6 0x95d06ae88a8c142a30e106258292c12960bf30ff98242c1a360d9b07658246c16b60d1304898366411c60d930669887146d8922a385498908c434a0b391d118228c1a460adf12918b48c76460d931e568396a76470a93045983664122627a105654b48e1a2a322305d54948e1a4a0e7904b78df441b4208ad0446833bc4c4732a51c524e88e1a260d9b1911c2fcc56d92223855d8287410760ea707ce4908e2ff20b3910218344c1b360b9b07cd8216c18b60bf30ff98302c1416090b062587f2c11560a5b0645828ac11d61fab0be58212c1a120a931680833bc16b20da104468c50c1b2609650471834544a8617f106c682ec415be0b89061683d24114a34a518528d51412dd2543867882c142f72256498a1c342448860d15191c83994180a096f05c485fc41e9217d1056f838b475492443868482a9417122bd113524810e1a120a9306778ddf44aca33fd13818244c140a0e0516418364c14b60e5b05f987fcc13160aab05d58346c123617f1068a833241d4a0c43108e4b20e15260cd30769834541756086b05f98282c1c36089b108e49c0e1a120a9306cd82e6c1f36085b05f987fcc18160a0b062587f2c14b60a2b0fd583c6c2f960b5906c98b40411a60cd3049183b4c1b420bc3056f834546472080d04568399412de38a513c88d70267fb0d0905498264c12ca08e304898366c17360f9b042d82fcc3fe60c0b05058312c115608eb054d87eac2f960b0504d1834545a020bb10678826341d920b889bbec2ee411462dd504e282b7c5a020d8706d085f6c111a08ad18404a5f6673a0d1306cd82e6c1f36085b062d82fcc3fe60c0b05058242c1be60c4b0565838ac11560deb070d8296c19b60a2b079583aac3f560f1b0be58212c4b7a0b391358496f610020a93131e894f4467a0eb9059c8ccf4132e0ad70680885b416f236451402827941bae0d93168083684111a08ad062e8215c1b320e7d06be886b2667b336d167648cf610020d0905a883d442fe1253d8ff28f8f4411a0b7705a2825da7c7b0eb9187082de442d9263d8bfc8b5741d320c5d07ae838f416720801068482a4c5a020a9906d08218413020ee104f08265c15ae0889042b8ab4456ba3f5d04c98259449ba0d151a6e83e5c1d4a0bb904e28261c1b0e0edb0bed82b6c197635449a6ec2e0c1db124dd8ff2837c41de20cf9055c82c127ebb0a9306c98260c1d8608f506a14ad7614ba0a9304718c1741b252d5d84008342418ba0a5d054982d441ea208d10fdb827dc3fe217f106d082f94160a0e99047183d741b260e3d04468c1761c5a098318408bb442fb60ad506a383e9c56f1339d84008342415260b3911f682d441ea208d106878d07412ee0b4505bb83a64743a17f105f28b87417e60d1b06cd8244c11c6331d06c98334c66ca36c5076182fac3fe6091b1f624cc7618ba0e5b04ad87fcc1816091b0bf583d74127a211d87618fb1417852e1d84558fa3411c60b049d0ec262c10960bf304858fa3418b62dc49a0ec2a4c1a462ff506bc87f942fe2098b042582fcc12160deb052d8316c77a923ed84008d2b463da26b11d4683c6c144221d098f6c20045cda216d19b68b3b461c20e4b109c8302c1442086115144b3b6100228ed0510824844fa128ed84008adb417e609cb16808218413023c3906cc4adb615960d9899b6c200418ba0d7d12488266412260981042d8218450a1216d84ab82d1414ad2e6d84008317414ba08a3069183c8c55ea2d0106d08288410c22aad063e839f44822249106e182604101a0997056b8375c115a30810bed8351c1f4e0a3d05ea8c6b6186a0eb490d6c34541d660d250ff683e5c676a0f9c9556c31741eba0beb1e56c7fcc1d960d989a56c2a641d323a8d1f968348c1e462f0c9f96c20041a123ecd05f287f941b5209a91b1682fcc13962d0104308e9041dc209e104cb82b5c485a08569b16c38ac11563e8d055c8238c12260b05042d83bc450a1242d858483a4c13960c2b1680833641b420f971568838b4714a0f3b055d83b6c10760e7b0bf383a9c539b0f9d042e88736123a30189f66c20041a120c5d05498f1341dc209e1070082224669a091307028238c140a3e8d05f98262c175617f1068a8a3441da632f899a6c317415260d9b05cd83e6c17e61ff30605837ac7d1a0a2b075587eac1eba099304b283454127a34909e26c20045f1a091306cd8216c17e60a0b06f985f2c51192f8d840082a4c1c0a08e305028fa3417e6098b05d5820241a2a086107698260470d20d929f46c317415260deb052d8c492751b0801071b89ac41a360f1b05f98302c1be60bcb1446c260410c22d009046c2004581a0d089786c317415262db506c98259411c6091306cd83e6c17e60c0b0455827ac1bd60cdb0fd583c6c1eba0e7d07598370c701a0d1504d489032581b0b510468835e2481b1fff1ffa4e0363ffe1fb9058282ec47feb0c0d060e4bfd615260b2b079582fcc3fe60deb052d82e6c77a92df58400834245cea0a8107a8823441a1e3d75059c8a3d472ea21e5157ac2a4c139617cb05f98282c1bd60a5b042d8ef5251eb3d051f728296413960bcb05f98302c11560deb078d8cd941e093d7586898216c141617cb10f24e5d67dca0a591d128272c68222580973ac200415262f350640838dc6d6a0b39052c8272c179617cb05f98302c14160deb052d83c6c10b60d1304898cd94450933b59d048e292476b0b6d076a829d25b6b0c5d052d8256c17e60c0b06cd85fac1a2637c504894dad615263ee5059c82964139617cb05f98282c1c560deb052d8216c1d7221251e828364a5e6b2b35059c82964424226b0959ac3424152636d51eea82ce414b209cb05e585f2c770a0bf306058282c101a0c4b07158296c3f560f8b042d8c3841d720d1304898a7e47a0a0b6305c48364c1aca3bc5068a4ef56424a0d9295eac2d2467ab0f9d1320839ea7bab21e516eac2a4c139617cb05f98282c14b6085b1f6ac344c554a09129b6ac3174152625651f728b5541aba0b39052c8272c179617cb1dc282fcc1816))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3adb852e8cdac79b63cab05da4f36e1802237919b585f541b6a0b3504604c36e7b3609090704834c462d5375b99b58324a4eb70b090749835ec154e081717a083e741eda08ed1f4d4e56e7b360b09115c89ce473360909070485f6c1af60aa717a083e7417922c5b845482d2268b70bb506da824d41a6a305b851e87f5411813f9b87498e66c2fb60d7b05538205c5e8221cd07ce4f66e18020d610470823024b3717db1ccdc3e9c13ce30ea98cdc2bb419da3e9b9fa082d225d37336b06da4da6e108609d8934dc300418ba0a5d05ed8351c1f4e09e719b58c3ac1b6a0bb505628295c463621e5070c83d7418fa2b1b851e87f546e15231b862e83a6410b20f5d0651833e272370a9904c04a46e180236d9108dc258457d53e1b8400837cc15960a5b04c08b62410620c091be88362c17160f8b0ff98302c141608eb054d83c6c2f9627eb84ac820c467d52beb87b08230267d70801062e82804143222b104e0836641cfa0ec306e18a82c1d460c7505c649bae10020c3106048df4413160a1918304b3ae14320e191275c260471d7099907ae4a3ae58f237d29875c297466d6378b17b5c324c1b6a0bb504fe821f41479336b98b48297246d7080105d0821841301356b851e8368c1ea5396b84468a7c252d70e3d051e4c5ae18020b0907988decc11820b4904d0839ec1d6a0edb06268954a58d70c01052e82304134221aa9435c29741c720a7306fe83e625f570d0f04bb8ea4c4e8a258095d5c39ec469533ab8400831744b2639b907ae825641ab2099914c94c6ae6d5617e690d5c36d41d6a2eab86de820d26d570e0d076d8954a75570c3506664aaae48c20a6306a648aae1cc60df89e55c2f5414792cab9e95828f269572839062e492ae10020c5d070c82864550120ab86d383e9c10ce0edb0bed828ec2f760d7b061d8ad2a7a570da307018324a6a570bc3073a8d3441635292b862e82a4c1bd60a5b066d8f8441eb9262b86f68353274570c3506da4a8ae1d260e7b07bd83b6c147608a7050b83e7410ba0d1d11e0480ae43e62e8a9fe5c2c24163a0e0d07ce8229c154e0edb0bed8271c10f617f507948382273972df9049882d22639717e7040b8285c1db617db051d85eec17b60f7b15a548b2e15ce0be7076d828ec15b60e7b053d8ad2a61970b890732894027e970da510544bd2e1dda0e0d17a049d2e18e20e711aa54ad2e12120e0911a5c3004161209711dc54d52e671608c092a5c29ec7c960a3b050182f9c11253e4b852e85eec14f60edb051d8369c17ce0a3d07018224a58970a5d056d830ec1db60a3b05738219c62d2089297c5c22347101378b84f3898a46d153b8b8460829c467170e3105a448e2e16120e930446891c447a633731f1983d4c14e20e1d15ea4ba2e42160a929b45c29741f4e09e7051e8224c137a0f129e45c2974186a0a1d075a836d41f3a0dbd0453828f45e170edb06d34dc2e1c6a08c09385c3834143a230a9585c26841181330b876d85eea461733d50584828746d62097105388d2141691310b8722836da4217360b04c98fbcc18b9360b947989bca4c17095b06c94e82e7926085c9505c2a4c19a609d305c64f02e1be6080b05f98302c1a36223905e14c02e1a1a3c9307ce4ffce1be6080b05f98302c1a36095b1cf94cfce1cd6096b05f98302c14b60f1b1cf9cb6241b8529f386868f24c512521f392088a0ca7de70f5d1a298dd141bd526f3862e82a4c1b2636c505f9837ac7d1a0f5d06898de84430128f3862e8296c12b60bf306058346c1b3617eb177082f0a66e730811950838227ae70cd304d14b5ce1a1a3f529ab9c2ccc15c5257386a282114109d2973862e8296c12b60bf306058346c2fd639209d39c29741d261fc306118393278e70f5d1639c250c1b853473874c83d7248e7258904534e1ce13420bf49439c29747b660e929039c2c2415ce35b317104dece18020bdb043d83824121208711b404f6ce3f86082307894d6ce161209e705f385f6c14760aa7053d83e7411520e089359cffe41b253ab392408242255673b911d484cace2f6a0df49159c2c2414ba1fdd041e82ffc1e9e0ef305d68c2042fb60bdb043d83824121222051f1983cec15760edb041d839ec1d4e337905a44c4ce1e520b489099c2d0c17e93e338584837244625363386008394454f23f909519c3a4c157635c1041d838cc4b413433856d839ec440138339fd08346a5067345306e14c0ce1e860a389019c229c7a022b5297e9c2ef413f137d395a98d51410ba0f3b1d408994a47a717e7050b83b6c14760f3b045383dec5e0131d38456826b41b7d3ed384568393a5da7099706eb83e5c45a608ad16008988a45a717e7040b8285c1db617db051d83cec17b60f7b10824fd4e1b220e51079d83b6c2fce3e5295a9c229c1d4e0edb041d839ec1576210492a9c229c10b9395386848279412ca0d6518c94f94e1d260f5307a18f78a4ca70b09074983bb41c66314505a44f14e1a3a0f430bfa4d14e18ba0a9315c98364c14b6095b05f98302c1b3617eb157c8244a57270c5d05498250c16660f5d13098244a4b2739b9070c8356253270a1904c04c64e1d720b8905e883de25d27085d07ce83db468413a9384008342416a208d107bc4f24e1d4e2093041d82a4415760e509449c2874185a0f9c9049c229c1d4e0edb041d82aec1ca2095104c88a1c246270bc917fc825425a270b09069882d241cf60edb14c48229c71893e1387b18364a5c270da7076d8319a4c2727a106f54e84e18ba0a5b04ad82fcc18160d1b0bf58b1a41d853813858485f9c102e0a17076d85f6c14760f3b05ed83dec67c70e5113fc8c8027bc70d91074983944143a0f3b055d83b6c107609c70bf38245c1d4e1ff5160083d4c1f3a0b4d0772829ca69c70d09054987f141d7128e38684828a46c2120e386ed87f9a7ec70c5d04258eb8412160a7d062d8244a66c70c5d05498262c1716084b05f98302c12160deb078d8316c4eca09129b31c200418ba0a9316fa8a5f41caa095506aa8335c1dee092f041f824041602) (ReplayFast.packedGroup 6 0x981066082d6419b23f189967cd53c7e3122cf91b58bd3c12b12ccf846283b141aae3d3b054b4a33e118a0ec5068f8f4ec189d2f4f95a7835626e9f088d115949d3e1432391a9da7c22346ccd2b4f840082024181209210760826026a9f0c5d0621830646e7209c298a7c200468760c5c9f27c3b14158a08c505c78273c179e0b39072c8f13e1396222506e54d13e15920a309227c2b6c17b60edb0bed8229c1af6397a97c7c25f41eb9378f874983434531d3b8f876d85f6c10760adb043d82aec5409358f8609828f24b1f22d106fa4e63e44620f3a94c7cf14c4989318f85538e5ea431f0a1d05664fa3e551e0b6e9747c2c241d260825061282952551f0c071b9d83e9412221fd89647c20241812248f84008342417a21fd113084823e13ea264104e34bc3e18020b09056883b443fee0d8f05b483434195a0a1d07798a24c62820acc9887ccf6c190d210f9e0583e0c1526080b1a558ffcc1816094313054883e17860d83177b4b03e10020d090fff83c0411020c81057083b8413c20de104c483c5c132e0b57056b85f5c186e0937045b838041a020889064482ce46ded2ef7955383d726def219706d08c0dc16d23f7706e6826b41d6e0b7304a2880ac4b6e08d316b98215a7eef2077073982dcc102a0c1516c483adc14b6095b05f98302c13960b2b0bf5834344bd238810bed82f6c1a8e0fa71b3383b14158a08c5064b8295c12ae3adb06eb830c44d35207797db8fede10aa3f5697dbc3434796e2db7075b89ce4733617db12f48be2a5b6f094512f4886da4b6f202b121b83e5c1e72085690dbc8adc710217db06a38cadc5d160c7d13ed4cade2f9a2536915bc9c2c192d3cb7862e83614132a223707ae837ac17e60b0b0635835ac726e0eb717458d4dc1f220a61131b85f341da9353785e6894de53e60dd69c9bce2042fb60d4707d38cdac176a0ad5131bc215c4066085d0736829d2446f0c7d1c4085f6c1a8e27da921bc32946d3608431e424c0de1c7a3fd6901bc88ec12113fd785b48cb5c1b9a09ad075b82dcc10ae08b906c18ab4417860b1b078d87fcc18160a2b07cd8bd5c128a0d1305918bb4c10ad32d786c18ab446eae0bc3058d87fcc14562f571d5c8d55c7eaf323b16004bd5e18320ed89babc39cc102a2d891aab8296c75720bf30615827626aaf0a5d1c4085f6c17b60d4707d3828f45b2e0b73040a830545b120eb7052d8256c17e60c0b059585fac6cce0ac5046283b1414ae0957064b838645a8a3cdb06eb830c446352d9785e182c6c3fe60b6b11bc82b541ce92197904b836141f0a094507228255c1d6e0c970779835a4175a0d0d12f48d2941ae2380719b94825e18ba3417073982dcc5b120eb7052d8256c17e60c0b04e5835ac2fd6095906ac82da4782e0f5d074c8215c12ae08b9046283434135a36669e0bc3174167a29069a0bc3cd416d22ad1138383174152625e915338f19c53ce09cb05e582fcc18160deb052d83c6c1eba3aa705e14a79e18020c5d04ac8356419323167075b826b46cce0f1505628231414ae09570ff483a641f2e085707ae837ac17e60d1b06e18390c1b220e3905038381c1db60ddb079d8276c423638a498b3c31745d160e7d06be89b126ccf291b139c8966c61012a6786e68aa1c68ce3c6796008a21c10ad3467858483e4455a225e91b1383c547a4e0f9712d382fcc13960d1b04ac8370c19320e4318838215a4b4f0c5d0549837ac14b60f5d195382f2c18160f1b1d53c370c554f09431e184ca9e18ba1fff04ac839f41d320dc304ab82c6c118a0f450ff983adc192e0f83053582dac1dd617cd11da4f49e18ba084314c3825641ab21fe9046c885b45c8e0e991c194d89e18ba0a93062183e0c1f2e2fc704e582f2c17e60c0b06f58296c1e360f5d16398364a5f8f0c5d054983a4c12b20d591fa382fcc19960d1b06cd834641b860e7d14b98215c1b262887069982ccc1ea608651e638c51451d53cc7860083d8412c2291b046083adc79622bdb06eb4fd1e18ba0a930749837ac14b60f5d06c98215c1d320d3314438255c1ea60f650432829545b762ec49723c317415261fff06e18b7ec1eba0deb05f585fac3fd60bf30ff98302c141608cb05d583b2c1956095b0695836641b260ab904b282ccc1a2a3bdb04f882ea2530f0c5d04e582f2c17e60c0b06f583c6c5bf60f5c9543c2f0c16361ff3053582dac12ea352b054683b52510f0c01040b88b4c2fb60f6104b08be424e0f0c5d06c182f0c16360f1b0ff98302c16d60bcb06ac8a41e197a0e749883c36441c720a07070383b6c1bb60f3b0453825ec14a20f9d04888a102680f3edb07ce4901e1b220c389c03c8114180128078400825641ab20a991e344bfee18ba0d1b1fbd8fe8277f723fb054f82d14123d23fb846282b142fdd2dfb862e82a4c17860dc30421839f4128628689f7dc342418ba0a9307ae8250c1cfa095904e582f2c17e60c0b052d87eac1b260bc50be2834527ef70801068d83c6c17e60c0b06f982f2c12b20d5904cc8f1a26af70b83060c8a48272f70b0906868c5ee1f3a0d1d058e8b2ec1691367b850e83e74114e0aa7076d85f6c2fce09e71a3dc224c60f60c929c3dc224c6f760c92983dc29741d2609e305f18d5aa6f770a5d07498218c17460a3d077183d4a7b77346113344b6ee43760a5512ddc2c241d260c650fe48d4c243770e9305c38311c1db60a3b0bf38269c1ea60eed042e4f2ee1e220b28965dcbe141d2534bb8bdc82ae249770c4b072582fcc181609cb040585fac7a75373b8584835ec120e0b49057283a4414713d3b862e88dac6a7709591a398e4ee1002095911588e46a42772a3b04844f8ee1896383b05f98346c5d013a3b86508e1ca547739cb05844c8ee1a1a3812911dc2c246f660d3105a44d0ee11d20ce9052c4e0ee18ba0c4b072582fcc18160d1b0bf58f1ca4fb70e0d1e454ef6e12ca0b0495edc228c1c2533db876d82b9a47b70d1b078d82fcc18163e8d07cd8384a53b70c5d06bc822f41ef13edb85848c66c1d2536db85a4821c41181)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fceb290c3c54a841452185848b44c614a0f29072852486174a34d8b890c31c4c241512199748373ac2430e091ad883212fc4317db06a38299c12063a2abb10c23c44f7e365927e0829bcf0420f15046282b142f9e0dcf125d8c384e8420da1137796402e8430ecf2a10c3644187234f907285e0864b9e17db05dd83b3c1b2273c1057283d941ee23c9f1a6f8ff3a9f830a13280088dacd0820ecf332085f3c1eca75c139e0c36444dfd53c19cb5829541b222b6f07a1896ec54660e50bae0cd98c168a7e4106e75170618020a5d37c082d541eaa08d5066a8210414820add05ee8223495820cc312e785f6c1a8e0a67055a8a3fc12054ac18584833841d6a220907238251c1a8e0b4704ca832e41db60ddb0bed820ec1cf617e7069d832ec154e2f41063d83e7412120bc917c453d061bd60bcb25a055d065f1623d30bed82f6c1a8e514139a052d066a760c5cb9a0c300416120e931c178c02c163a0d1d07a983bb416920e7b076d824ec1e76095107288d8cc74dd514186009b004bd0231debf20c200418ba5f01050c8386449d60958b320de2047a75464186009c90414b95a41842e83e741eda2f70b920c28d45635524184ac8356415320e99125557106102209c8b620c300414ba26bf19b5828d41c6a305b05da56106753e235eb420c37ac2fd60bf306058262c13960e4b147757e066af62ffab7c0c2234af02778192278a0baaf030c01052e8913c4b9e17db06a387f1c124e0fa711378f22c143a0c35067e88de411fa0f9d04e68cebc114e0c8d076d89f7c2faa0f4704e3823042f6a3faeaf40c2bb41aea0e1111d08d1bc1d6966819a528a0ba8d0317db06a383e9cd503336b113752a06ae020d58b940c346c1e360bf30605837cc70fd5c8186898244cce023365049e8364c16660ec2bc40c272c2f960bf305058216c1a26091306718238c7d195f018be58abd414160d231abc55c064e9e0958b380c3174152609cb05e582fcc18160deb078d8cd947c260f5cbe80c39141a9d5d018fff82314158a0f1f060f892ec4dde30e12c80cbabc7a7649018be58282c1f162c8eb080c2c2414d21fa905a4578065d260e92b700c2c242fce0a17076d828ec114e0f7b07ce8dbbc10b94a018584832ec1af633e2b100c2a9c793d420186008328445415c01943985ffad803095115988c77ae8032e8f3c0082e1c7a023806bc00cba3c170e0f871dc78211ae0030a0d1607540065ffe0c5d07058924454d12fff862e837cc1c160bf304858346c1b36081b04898344c66ca093d1df04a7fe1cba0d9898ffc300468660b089f7fc24f41d852eff87b282a126dff2cbf076749bfe1872354115bf4abfe537e0ece997fc21545802398f05284b3fe143a3c9f061a8823a71ff17db147fc2eec124e0a1d19d782b3442fe1fe304c883dc256ff0b09079d82e1c114e0a51052a821741f3a17c915158a10242ff0a1d12398f27a5cff0a1d061a82b324cff29bf073b4e9fe186a2f0e953fc3cec19760edb0bed82b6c1b4e0d471d6d4e1fe18960b8b05e58a3ba40ff282f1fdfcbebc13b52fbf871a8defe12060db493dfc24545b120a5b04ad82fcc1816098b04e58202c459d39bf9755836d2537f0d911fe74c6fe186a0df490dfc963c1e7617b5076d83d1a4d7f09ad174d4eafe11720dee955fc20c4507e3b3e915fc240c15693cbf94178c8ea597f0c01052e87f9c510e0ddb04f4837a41c0e2406979fc20c45ea2283f111f4ecfe5c7e30e106258292c427224bb05f987fcc13960f6b068d8326c1d9627ea971fc302413160f8b05f98282c1be62b5e911fc31741a260b23049183d7468a62350941fc37ac2fd60bf306058262c1c962d5093efc22b4785e3d2f0bed8a0bc1a8e212e96efc2c2410ba3a4511d74e77e114e289294efc23f4118531df85848217442a208a7075383b6c10760e7b055d8394412a2089113704d37e161208a7075383b6c10760e7b055d829441a220b4905728ea4256bf3e1b19afc5f2c7a75235f840083424473e0c09040485f4472323f9f1f0d8260474820bf30705838a413960bab068d8242c1a2a0d59040d82364194a0c191f7d83b0a7f3f08010684824841b62095905c4891a41395239f84008317413160f8b05f98282c1be60deb0be5826041ab20959060c8e3aa753f0831040c8df42653f0edb04538f27e125a3040964fc20041a12091516c48296c12b60b5b05f98302c1216098b04058252c1812251f04044f47e16120e9304968a7324a3f08310be889842523f0a9316da8fb541a120a9306cd82e6c1f360c5b05f987fcc1816090b0625838ac115608db0fd58212c61c225ef06c98259411c60d15059282e24176217f11a5d82c124bdf0d09069183c941f0617d306b68c32a5ddf0f6d11e74dbbe11da28409377c31741be60e0b05f98242c1396081b06ac825641c3234729477cc384459d30ef858483a4c1af60aa717c0821b418da099c95b7c364479f1336f860082ed41b6a0dd51b854d5be18ba0a9306cd83e6c17e60c0b06f58296c1e36220f06e14e9be1dea0b1105e083ad244df0c011a2d8297258df084b11674d1be1ca2246f85508230270df17cd1437c344c12460b2310154febe74760c0097d7c376c1c4e33ae93d7c2c241f3a08a912bc4cebe143a3aaa91d7c81041f393daf852e83e9c13ce378b19b585f8c7cd20c9290d7c376c1b8d3eaf87628d73a5d5f0deb0bf58206c17e60c0b04858262c1c960e0b16474d2be1b5a0cce9257c351c733538af960482a9a515f0b09139c8fe6a415f0e9306498224c17462e709397c3d4c59562b2f8749833cc1ee60f529e97c2f6c5ba217db06bd8205c7db62f409897c33144275212f84ea8c6b27c5f0b0905ed8b7442fb60b1d06bd88f3c5e960b489e17c35ec154e08171a038bd02705f0d0d1d054a0be42360c009817cb12c4a96213a9fe7c30d4143a0f9d045383b6c1e8e09c7195948f3e7c520e929ee7ccdac6cf52dcf965d890826b9f36d91cad4973e1af6318e9ce7c22e411dd29cf845c8315a639f08011967835641442) (ReplayFast.packedGroup 6 0x800bc84c37ac10360bf304858272c1c162806b084c32e4107141098fff87eb43fae0c0f05978217c1bbe0bbf0fdf829fcc8115a098400831745a0209592904c3064103224eaa104c272c17960bf30605826ac3f563d44aa04c2da4cd01640987169c02288130b693b705e02616d234a529308a0bc8d01700985b494026111a668127f05002666d6347abff8c2da49fc15ff186f58ed1417d54ff184008317416420999045a832f41eb95bf1858485ea418d20b48b9f8c3004176a0db50fe08ac2afbe30c010650826841be94df198e5882ac4596347ab2f8ce73c14a945f18bdd829ec1db60a3b06d385f9c17ce387ab0f8c34241b120e37079b8b03adde308990bec53bc616de0cb91547827bacde30a5d074985f0c3f86082306118288c14a608b7064785ebc16be093f053f83bfc19ba0ddd05c98214cf06208cf2cb8903c41c8e0edb3cb8503c6dee23abf2e1857dc62f9a47a0b7b8c2c2410aa7971076d83cec148e082704538394412a20f293eb882d245f5e097abeb8c2c242f920c110688837241b3a7431041a8f1e2f2e30a2719d7565c6c2e20855050e83e7462820eccb0b8c2c248f620adb04ed82f6c1db60ddb0bed83cec160e0a4707238209c150e308104a8839cc192a0e9505ca83bcc1d0a17ff064f895cc736217c90608824441a220dc907b7839341bf20d3904df820d41c3e17cd05da82ff4523d47b18600970c41ce60c95074a82e541de617ff06a2942c4cd6255b104608aacc4f6155b199c88aacc18020e5104a882f041b820eb53f58825346e4a0826bf58cea4479260ef5076d836741a4e17ecb358c300416120e4704a38351c1db60ddb0bed839ec184e0b27065d82a9c16920e5104a88c7fc19520bc10708837041b3a094d0bf6542c6fe620d470bed92802fe630c013d98823044ff20cbb0bed8299c19862fbebd98c304412a20f3b045d82aec1db60ddb041d8321c144e0cfb04038309c1ace0ea707428327cfc62613104df85f3410065630b098c5f5411da0a4cbf18c2bb41baa2a0906ce833d41d69563186618290cd4620829074e83b32d4630c010be0832c410720e1f07b7834e4523d5c31984085f6c124e33aeba18c23b474e5543185fe8200c162617febc18c300419864dd104ca82e541d8a30810bed82f6c10f60d4705338240c176a0db535e8828243f82370ab5e8c3004134208c105e0825441576083b0753823341f394dd1ac688215485a256d104849bb44b3a30b09056d82f6c1db617db079d835ec1ca25ce104a85bb46440a0f3b076d8aeaaada30b090bdd821ec1db617db065d8394412a2420107948a1c285a30e090bdd821ec1db617db056d92802a9a30c0105da836d41782246eac68d76441e267f51043d85f6c610208b926285fd4616120cc3070482424b8a26a5130a8995441db60f4704e383d9c2f6a6d510461822e47c662c5b18055b54618020b091fe58febc6a956551879d8291c1c8e22052cc8822e4197241911635585461cf60d7b076d85f6c148e0e4706938229c61b62c6b042e838c42fd96a51866188d2c1cf60edb07238319c1206336eae28c2b6c4c8227aea628c2c24198617bb043d831ec1db617db041d839ec1e8e0f67065d82a9c168e0e67046183e7410ba090305da836d4e7220aed06ba8fa84169173918bda8ff2c1c6a2871077a82142bb230b0904f382f9c40e617db051d82a9c14f63ab2acc8c300416120e3106e08e682a3231fff30c8c22e41ddd4191860082c2485220909069892a441db6093b05888214415220f291f4852a4618020b09056d839ec6db542918600829741d260cc30bdd831ec1db6083b056d83d1c138e0f6705a3823042f6a0ca1071a8febc1bea0db504398a77aee230d91048683942ce230dad1f6951c463ffe0a2d055f56c4617120dd105f852c4618ba0a930fff8207413260f33065996e841c254d1194028364aea230ae311ed55446156222aab288c310cbf020bc2bc88c200418ba0e7d05be826647fe633f3045a8270413015e11862e8272c17960bf30605837ac1e3626b107ae568461d820bf0b508c383498214a1184d28f7047b5d5211ae088efeac4233d3b11b585fbcb8230d5931f08256298237ea11f1785f6cc8230d4707d39b102f02308b905f7560465f1617db05ed99782e023576105495404664762f8b160085f6c7c5e0d4739a053f867f6e67e0bbf0c3d8c13460e12b3f0c38348fc379e11a5289d6c2fb60d4707d387ed4fac163e184008b3ac18b97de185718384abbc30d470600830d47f9e2f311fc8597861a8e23d339a05e786694a59e1852e828741f3a08a7055383b6c2fb617c705138369c1a8e7360bb70d5a84192a0855160083bcc2fce0817076d85f6c1c8e0c6705ed97d82f9c37f61052e573861b923132b670c2974b0c2080911678244c1a2609b104e582d8c17e60985052d82e6452d66700bfb0c26f41ac55f61a7b082234a2c14f619e5f822346dfd576186258252c7c760bf304858346c16b626b2b9b0c3234675e226f067e8f22afac30a5d370097804114e0edb07a38271c2f6a226f061a8287479167161847e827d2a2c30c01052e8330c16aa0f55056e82f74457d7661852d8256c17e60c0b04e58202ccf416a6187a4828c294c30fa704f38dd6aa4c30d7b05538205c7a3d7c6187c382a9c5e820f9d058483a4c5b9e2421063989e12b0c30d9b042d8316c17e60a0b0485837cc2f962c6eafd0c312c1c960bf306058272ccf4317eb25a051e8616e6356f143756e867dfe09a2b5d0c262c10963f6305f98242c18b60d1319b18fa32db430d09062e83024101217d106d882e2418960bf306cd8a34412260f5d053e8bd82fd430b0906bd82a9c62f54ea185da919041b6956a18600829748b820f4104f4837a417d21fb7061782cbc135e1faf062082234b6420d852250839141f1d44a1847883384128a0f850622829bc2f9e0dcf1fa5881ccae420895054a9c484a24157219cb588f4c48e2277119b956c861672762107c7833846cb20ecf329094f0448e20b1506c88f8cc518a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e906f482e5c18ee0a2f0797832bc1b5e086f07c0831042fba0e2d0686904e2927341091cdc8256496825ce8a09cdb8e41b2a0b9529b45b8e6e8720c95042a8315411e62c010ff38305c1bb6083b06e38239c198e0cc30fda85ed4597e08c331c45d0e6f0720b691b2c9bda288730b69260c5e0e616d2365935f45a0e614ba0e930661830cc2f7a0a42a01cd0424118a0ac507bb835dcbbb2266931089d98417962d89060583c6cd5d173d9a0848382c6572210ea1ecc392c7b7624baaeecc37ac17d617eb040d82fcc3fe60c0b04858262c1a9609cb0675832ac1c960e0b0400834243ffe410917579a12417e20bb10bd882e2413021fcd04b682c94b88162d999ed82b6a85b30edb051d82f9c9c316cd9860082c243ffe6b9905f085f843fc20949051b82e041de60e0d206c5836619c20a96a06cd9d6466d60da7076d83cec16d229cf052859d661d267a592b2c925641b4e0fa7076d85f6c148e0e4705638229c15ce081704498278c1ea60a3306d19b964abd26588a4acd0224186a0a1d06e3916641bb61fe7183d5b9661d260a33061983dd2acb34a610bed82f1c81117a598749961641b4e0ba707d383b6c1bb617db05738371c102e08930649882bc17460f530bd985fd2b0b30b69139c9016494c217db17778bd0280b30a5d05d18218c147a23cf0bed8de2c6f7609fd18d58213415696b99874987ffcab320ef3067983dcc14be0f53040b85f6c17b6282eaaccd0a641c1a7198a2ccc224c15ce0edb0be38289c7b517199852e8a0bc16d20adb061d8b12c1db60a3b07238229c15ce086707ce8cdac19260be307a6828f410fa0ab4a14cc7ffc14be6f1914175b266821238391d4c827941cca09651c2c5e26616120e93052a83694134a0ba505a483d641ea60b9118195bc6615b60bdb061d83b6c2fb60a3b05738205c10ce2b2f20045cc663ffe4109046283c7c497630e1388c5b466118a0ac531085d466b8220c1eaa8cd0424121a65a8a28cc243419c26918ac8ccacbc495d6919a084996a292330c9d16485c4663ffe4109056291d24183d7e19874987f4c13664a18a70cc29741d260da70bf389cba8c334109070d83a6cea226068a50cc3a4c198609f307a9888c4162d7c199eb983b0ab83330ef13ad5b066ded24c19860082974dfd20b5507aa8235419aa084105209ffa411e20e0d1c7f9f182ffd30a4f070692b02dfd30c01052e8ed3c13d20de907c0831041a1a6be9be3085f6c1776087b20f4823c48bd17de984c583e2c17e60a0b06f98cd7aabd30f4d041a82ad28bd30ecf06c89cf041eca0ae507b88ff3c69be2ddea0f4c3e3c19c20e0904848f8cc8a424168ab74c5f6c1f4e09e72530933a46f156ae9a0848370c17860d8307c18fbea85d34109060a8b27ab9d30d593c8891c2299d30a5d1a3d82f8c2fce0a3d076d821f4114e0ab507a683e72a1d30bab0fd582fcc18160df327a05bda6c6d26b6923b482234fe127c60a3b4c2234505e26913e305ada618020f41044694da63f6a2afeb1b4c2974aad20edd0bee8330c1c1a7e213e30555a618020a5d27f082d541eaa088d1104525a62f7674a922f8545a64156336b26f8505a6111a2f8b11c58cdcc48e217db05388f8cc137649210758569a61b220d0d10bf529a6111a4ac0b934c252ce022090b05ad8b622f8d30d91068683942d8d30ded1268531a61812080904188e462c8d30a51074983cec15760edb041d85f9c1d4e5a40b034c2a4c13264f08bfd4c5f9c102e0a17076d85f6c147617bb05ed83dec9b515ba98bf38205c142e0edb0bed828ec2f760bdb07bd8e01c406d4da98fff9f404700e74c8b2d4c29743ffe1fb5061a9b2a415b609db05ed830ec1db60ddb0bed828ec1c8e0dc704638219c1d6a0db50bda836f466d60a3d047e827d4143a0aff2e54d57248c516ca9aa5493f848c5174a997858cdaaa9530a5d062a83654d6520a1d18778be042fb6097b05bd8351c1f4e0ddb041d889bc1d6a0dc70663836f42f6a7161051e5aca63ffe55c9209482bfaa6530e5104a8964a4a9a20d7b1fd48cdaa9a530e4706a383b6c2fb60e7b065d964a618020b0907288254413220a9117d8504a618aa24af0bed835ecc2014e29852e8cdac565e2f6b1625518a63ffe6191052e87ffcfb920c35301483cec19760edb0bed83d1c138e0da706a385ed444de0eb506de828f411fa0bf52814c36441ddd602986008394412a2099105488a1c411820edb05e08ecc28f930f3b065d83b6c2fb60f4704e38351c2f6a6ac906da5f7263ffe0adb076d83cecee220eeeaae4c7ffcc2020969073d825ec1af60b7b06a783b6c1bb617db041d8391c1b8e0bdb07d38331c2f6a4289055f96b2644de6ac9860082974186a0eb505ea85f54147a08c1047e82a4417e974c9860082c243ffe5bf118978382412120c1f05c293e22a1930c0b040588daa81931fd105e88260417120a9907328aae42f720d14a3a4c20043ffe26ef2920974041b960bcb0be587fcc18160a0b079587eac1f160aeb0fe6830c417e217b105d882604d7122c40a8a4c99a42ffa0deb05f585fac10360bf30ff98302c1216098b04e582eac19560e4b04ad8382c61c22d8911b59a12417e217b105d8892ac58824449862c82c94180a0d14b424c20041a121fd105e88260417120a99149c821e418b14f8993a583c7aef130f8b05f885ec41762098105c49ae2614320b25068a87fe41af16389861a88a228713080305ff5f62615b6330b070482424b8a208552ce8596261b3a0c5504ce5e626143a0c3506ce8e2bc1d697189876d82b6cb3c16189852e82ed4b5127ce117e95ba261a8e0b470bed820ec19760c7b210083822b5130a5d066188de4176a0a3d17098240a851317cd35d0940041002236b34208bcfc13026da106d4826a461c23f9f062589c4417e62160a044c2874637d7f098bed97c261a8e0a6728b053c2618ba0e5d1a1c55c2617120bd105f851c2614b60e5b04ad82fcc3fe60c0b04e583b2c2fd60d5904ac93fc41b314d09860082c2419a2090905db514269502) (ReplayFast.packedGroup 6 0xb090fff9465417c217e104a4828dc18a20b69197f8888aa32b1fff298a93a541c1e090f0457938529d2b0c01058496c541aa20cd1056883b441492087706fb87ed416d2789506c783bcc4cfd6c95840d9776412160e0b11b559256e7b2236b201c5e256a12a2c010ff38376c1c4e2e7ea84ac251410064109338a87fdc85120bb705048287477016715861a8a24c6282218ead8adffc4d62b08f704178267c90c953158fff83c5c16ae0c370fda82da4a0214d158fff824e41f2a0855388a82b841e2e0b5723f0830dae22b6115288ac22e41ced6115ae0a8d7a43ffe5615051b9385614be76158bef9bf92ac2b0c0105849085417c217e10ff0821441e760edb04e390222842b486504cf91f82b82b1fff044b823dc9fc20e0eaa0aca2bc131d6415858487ffc1492090f268488ae41b1d70158fff8223418bd60158549904241e560e5b26885bf963ffe41093f729b3941ce60b7316c482bfc14b6095b05f98302c1396080b0bf5899a48bca0ec5046282b14c4220d4ea2f2c7ffc495e7c652eb285f6c1af661010777822e442097ee58fff836141c8a094507c2831141a9e0aff078f8307cf8ca09693fd48a404565e17db06bd93fe4e9916ce58fff904243f6a476506a79a39415fe08032e545a3963ffe410937b282314158a0f1f060f94524aa316f65be3297594a3224129269494ca28ecb1fff04b49a19415fe0ec53e3297594faca085528b45f596e4ca6564aeb2c3cec19760edb0bed85f9cb23165658600825441ca27e6505a39ba24107608c1063d8370412117e65aa688cdac1b4e0fa7076d85f6c2f760a4706bd824241c12599116355c99654fe5ba91597925a454097c65856d82f6c18760edb0bed828ec1c8e0ae7040b8219c9c51686584019546290cb0c01058483a4c914a086d0636829b4109264a50706943e4114e0ca7055383a9c1db60ddb0bed820ec15b609c706d3834ec10f60d47055d9d2943f6a0b693152835fc128a5aa504a793a94132a09511b1982c4417827988a752c300412120e093ef8823043f827988ad52c2da4c54a0d7f3ae296b24197d62a58779892bc66d6099504a8953441ca174a585b99aa041afd64a58446943e4114e0edb056d8a0ba914b0b0907499c024104a0c250512838941f120f93062998a14101a0cc3208487ed416d251c5062783914af8a0da1141782b6c13b60bdb076d8376c2fb60e4704538371c1c4e08e7046385ed4a04a7c2521128337c85120b9f050e830d48112658904fa83644118653851dd082ad41f1a33aea112c3bcc793d7c25a0848200c4cd20cdf2fbc85fac118a0ac506058347c3fde0e4b187097762a04b410905b98b62415860cdf2fbc9d984118a0d1eabe2d1f14739e65c4a3e2d0424173e73c5066f82dccab8973c587799d3141db60adb320885f6c1e4e0aa728625d716821255c5840190a22cb8b0c3538e283cec1db60adb06d391f22e38b7c6904775471618020ce1306282654172a0f45266291b141b0264c5047751b16180262c5072882a4411820adb076d8e77ac58b0f3b065d83b6c2fb60adb2ef053316e31274c586938229ca18964c5bb888adbca8420b43079d83e641db60dfaa862c5fb410b960c59ce78300414ba7401077990e14a88a17db059d832ec180e0f27055382d9c12a20e5105489891411820b11056d830ec1db60a3b075d85eec13f60b0705238391c19ce086704849e9141162664505ea8bde4176a0bbd0bec5991619860a4337785e91614ba17ed075899624c3120ef51cdf5891618020dc105e08242418f6083b05a38c6b2a88b0c0105ed821ec1a8e0fa72750824241c122205079d822ec1db60ddb07a38271c1ece0b270bda94e147f5e08c1079887f042fda7988a9c2c2974198629dea1c2c300414ba771115b7950841e7608bb065d82aec16860edb06ed85f6c10760adb06d382c9c10f60d47075393a84147a09090704836f41d420eb5046082bd41e6217ed32c458a1682127f05073982dcc182a2d89066f8296c12b60bf306058272c101617eb133482da4111a28cf21025fc16cc0a080304a297414189e0d690fda8223419c239cf04779f1a41b220f3b076d83d1c138e7604ae82c2da4111a1fb539ec88dacca2208ef1f8c82874186a0d912b028a0bc13b60bdb06ed85f6c1b8e08c73b02c5ed48111560590df9f1a2cc0b0cdf0779980141c8a0b6904469cf6446d64c052102db364495e17db07c3997c2980b4109046282b141a3e1fef21ec8c384bbb22669357488484b82160058627835a41d8a088d1ce79d0029ff3302f0bdd829ec1bc617e3216c5efe617e20bb10bd882e2449564448a9fcc20041a1241092874949044dde0dcb0be587fcc14160f2b3bc45e7e618020a5d0fff82d541eaa08d506cf82f7c3fbe0841387c9abe4149e0d690446929a419c2085511045abe682120e45044682da489f20a13040190a241dbe5f090bed8205c58025c18a27cdbde41de65a6905775a3e658020e0d1f175c3e616e66d78a87cc2c241d26086d063699622bef36b99066f5bde62ffe08bf05ff9c022aef30a5d07498320c1d062b6f04f75ade62ffe08bf05ff838b4a0116379a0848b62485d250c904ad5b5e682120e73060a8b62414b6095b05f98302c13960ceb040585face4f20bff0bff822fc16d2266904469e044ded2574106d083384199e3d3b29085c9e614ba0e9326dc87f7411060c830741899a416d2088d3fdc83684505e0d5904ac82f6c13de78b90bed822e47d1d7fb9a1dc88dac7a765c1106ac8256413de089f050f88fecf17208b907b282dbc72d62304a1dcc3d3c1d8a5db991599b6e6117209eea6dcc29741d2662b9061e8208c14460b69235c8233c4cd2236b1e9d9704412b20def064f88fec19322eff1887970028d730ec52e0082b9c1db60adb1c0382234cde162b993349a2e446d63d3b2e088356412b223fb3c5c8fc64887178b984009482418b968b9840083174ce720b691cdc8ceac96820d5904ac88fec983252091f8c59ce63ffe0b6904169db82b6730c01052e87ffc1e82)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7b0bed82f6c505e553520b6c2ab4dcda0abeaf36c2cdc84596e6d8fff9f1b4121e0a5f0fef82bfc80da0f353080835ec2fb60bdb141782cb4aa697c6d879a82da480da0af706cf8337cc8db09ad249a511b63ffe0a0f05ef85efc18fe097f06bf83cd4ed19406d852e83a4c3ffe0f3535d68320c15060f7f05ff82234b75b0ef3167f5aeb63ffe41092ad6833fc121e1fdf057f82cb4db5b6c3506d097404d9b155ad8600994b416820e8f06c782234135a0ef3361a8368410020c5d2084839dc117258ad06f985fcc1016261905f987fcc18160ccb04e583b2c1c960d5904ac8c38412424e2d155f89bac1a32391914ff562b68e5a0c4b125d884e417e60f7704e5823141eca5c1104ac88f641aee78b93e2a51cb6821230e12716829dcea5a0d7704d282b1447b20a5507b283ddcfbd24c68ba96d042492025c10b296c29741d266b792096830f410460c2304d6984b640fe6c34a096c26b4edc17e2da0848206c79026840a716d0424b081762da0848296c12b60b5b05f98302c1216098b04e58202c129628eea116c300416121fff04a08350415c20be10bf082524112e0f57051b834dc196e0ab7071682ce4ed9a080d0506820041a1241093dea83684d39a59cd366c83b14118a0ac5054b8355c1cae50e93b3090f644dde2d8932e6cc3848b9b53f9124790322b39b0e45306c5a736136e0b7304a282da419c232ff054b9d71417ae29cf32345db3682121fb539348843c1e6a4b4cad66d0424899a09d704fb82fdc1c7e0b3f3cfc826b41b5a08ad045f8293ca96a0edea266d0424969a0d51044b823dc101e0b0f064799d34135a0dad04568263c1b6e54b50bfb59d36d86a088d2a045ed3617b617db040b9a3e2969b0c010584904249bea356f252682b441da20c49052483924111e0e8f38a682edcd29b0dad06709b0d2e29b0b690446838b41c8a0e7735268363c9c9b75c50ffb830d4ce2a218f16008838c1c4d6a4d87798a6fa949b0a5d074993c341de6504d04418320c1d060d5305a982cdc135a530d05b482234e09a6db9359a5c1361c8a77f4a826c300416124109374682f842fc21fe104a483524156e690d04d69b0d461c20da1044682da41c8a6511366c8315c7e3208c50562829441aae0e57079d82aeca7f20edb041d830c4138e17e707538de3c17ad6e8dab46825fced1b09ad243255a3614ba0e932084838b4926a7009361a87f0c10460c2306d09143461c2282f056d839141db6082705738a1cc162608c50562832d4193e0e1f2046d4fe413a20c3104a6826fa9e1b43f52f069a434961a0c7f04bf96c36129e0dad243252c36a61a0dcd3e5a54c3614ba493522868237413ba0f4f06b4833841c1a7c35209a51436e0126c3506708233ad21b0b0906a482cdc156e0a9706d68338490695e0d860082c2482120d451c37838b4c81a0be10bf0825241a920b37055b82f5c111a483505b48368465fe65111f8c991a2c81b0a5d0749924d4b7ea486504418320c1d060d5305b482234efea7c3536dc992d2efeb0da1141782f6c2fb66511277856fd614ba0e9304118308c1ca6207f2c1a50fd6136e0d7f066f82da4d6f14df5a084839cc16e60815060a824545b120a5b04ad8356c17e60c0b05058272c18560d1b0bf5820ace5ea0d8f04db92dd41b9a34af31bc8c74ae5eb0b0927ba83924111e0e8f04d69b0d41b420b69067082edcc92a766106ac82564b8220e7707bb9e2e4639e0d772fbac3d9494220a76a7bac2c24135a4b7506a482cdc156e6c3516679b36296eb49352c9a9c3e2a6eb1fff208483dfc19fe0a3707078243c195e0a5f0fef85efcaf6a0aff2a3a830545b120a5b04ad82fcc181609cb0bf5909d41e6a727506d089efcecc25c1106e688fec85317275a084954d41b9a27bea13ac7ffc1a9e0ec5363ac3cd42f5a7475b66c9b0d2a8eb1fff079a9a1d41a9e17ad355a5a1d6821230e13bda836841c8a7319366c83734e502684135745ded6165a7534abdad042416e6356f235a8351470de53b523889d4d2a76b0b090fff83684505e0adb04ed82f6cca220edb06ed85f6ca3220eef06b783cec1b8e0d7b0463830d4121a0d91308085ed41bea0a51064e8bee28d6b1fff06a792ad4d56b0ce13a9a52ad63ffe410906e683ab4e96a0abebe5ad0424135a34af33889d2d6128a286eaa5ac3514bee164b5852e83a4c821275353e9a8354c16a608dd04ee83834826a6b3537bc83514bee20ebf04f7880cc51260c952bbc5acd61de630810bed82f6c13de2b531e4f5f4d69a6a097f079a921929a6b0f35361a5d4d61e6a55358fff83dfc19fe17bf241a564d618fe097f2432524d63ffe0a5f06af8237cd629413587a79f8d6fb126db91ba78284c8c6a17db291a827ba8c6b0cc3043d8351c14ce0909211a83822a46b0cbb06bd88412846b090339f85f0d6132a0f152bbc5b0d61d261fff241a8254c156e0e8f067f960d6111a0b693378520d63ffe090d37ea837141eae0cf73ff88317adfab1fff3dea832dc151e0f5f3ff8823faf7ab1fff31ea834dc1e1e095f3ff882dfac7ab1fff20849f6541ce6097306b982dcc2fca0815060a83854122a2d89052d8396c12b60bf30ff98302c131609cb061582cac19d60c9b06558202c2fd642d505ab8235c15ee6b15052f50b56d72a5c553caa953541b2e780906375535616d26555133498d5491aa09b737bc5235610020d093eaa82d441ea208d1044b9b0647d5e08c50562836dc16ee097717d582fc4120a29db118d82a8ac6ab0ae10fda96042faab0c010584936e417c22ccf2eb282542caab0ed7350883cfaf2ab0d51078b821dc1bee0d8f05b4899a4ecaa08c5056283b14c4220bb6bb2ad905447b2236b1e9d839dc1ab209592e0883ddcf1720d7707b29f156460a0a76ae2ac3e54132a4795288a9e1541dae4c11079f5e15618020b09202a82f842fc209b72eb28214280ab0cb937ca9505491496f958400834241dc209e1179c83e5a8f2b0d97043b9304418dd6b958fff830dc146e0e0f0487822bcec297d95a68a82ce41802) (ReplayFast.packedGroup 6 0x49c304ac8272c1b960bcb0be582fcc3fe60c0b0505837cc15361fab078d8216c1a2a71fd04d89170c147a0e3d07ae9570c1b260ed306e98384c14fa0ec2aae1c2a4c132677e0a2e1c7ffc1826098505cc83bba93870c5d054987ffc1932794305f9837cc15160acb074d9530c5a025a0906b782694ae860d150bd587eac10d61ff306058282c15360f9b044d989f2a9870a5d06e582f2c2f961ff306058282c15361fab078d8216ce3fa747d04d8838f46b1e0984aba1c20041a120c5d0749904245a0258fd04d882484130a1fb104c08366410260929048c839f41ea608d314955e50e18ba0a5d054990424111609cb05d58346c19360d9b168083454e8fa0e3d1158822f4167a0a3d070983b0c18260b3304c28364c13620aa5176c5b10e14ca09e533c15d10e18ba0a93052d8396c17e61ff304e58346c19360d9b04cd825645a02747d072e822f474263573070959e0e1a120c5d052e82a4c82125a83064c9da0c17e6088b04e58346c19360d9b07ad8b404e8fa0e3d1158822f4167a0a3d07098304c1166098506c9826c42fa6344f05f85da0e1be60a8b33819740cf6060bf0ad41c200418ba0a9304ac8272c179617cb048682fcc18160a0b06f982a2c13560a1b0fd583c6c10b65d0312a082fc416ca1fb1069082acc11660f7d07618db841c256703840682c34a7697b038400834241c5209210fd85cc0e1f160a0b0be582564a6fa2d00ae81c200416120c5d0fff82744e4060959168096824193217e9076083bbc1ade098104d28266414aa0bf907ae9f864b7fa098505f982dc411166a6105a45c80e13960bf30584829741d261fff077796ff4bc220c7d051e82f5412c60d4d2ffe898ac13da0b4907a9830a41a664208affec3a4c2f6a0d913c4c830d41bea0833044e92862b7fb0d0905848317414ba0a932084839741c7a0a3d05cc8304c130a0b7105a483d2417120d65047a918641b2571fd84008342482120d150492963f413960dcb05e585f2c17e61ff306058282c1e160f4b04f58322c15360f1b07c58216c17e20cc905c4828c4140208f525888f2eab1fb0d09058487ffc821209591680968242fd20d6f29be82fc413a20cc905fc82e2418520b49363482444d0726108a9bec31741526098b06c582e2c10960bf30ff98302c12160e9b054d83c6c18b6627ca4bec317415260c4b05258392c427224bb05f987fcc181609cb068d8326c1b36099b040585fac12b25c11313edd1f41cba08bd059e8384c6ae60ec2ba3ec317415260f5d06be839f4f8320e12b43ec7ffc8212099505ca83c54977a30e106258392c49760bf3060583c7c1396080b0bf582d14ea314bbd840090424f17a0deb05f585fac3fd6081b05f987fcc18160a0b04858262c199609cb059582eac1b36099b0725834ac1c160959168090af48a120a1904c08248413320bf1063c825e41a2a39533ef050af610021fff060f82d141e3e79091c9d948f4b4220d18bc5ec7ffca87a0c1f05a283c7c87b2766128749f7a4a47a0bf104e8824341a120b09062e829743ffe4109249e8345458320cc9074c82e241eba0eef0614838f416920a3d3634824d42f6a0d911099524f61a120b09054983a4c3ffe410904b2839941b260eef05c48234c1e920f5305a482a741d220f431435548f61a120b092084826c417620b8907a4924641691543d85dc827142ff2503d05f9838ac69c6090d2eee540f618ba098b04e582eac1b365c1104ac8b4042fe60e190ff983d741d160d7d04cc8384c12f20a7905f8895043f615ddd84008342482120df3068582a2c189609ab050d8296cb8220dcb05e585f2c3fe60c0b050583cac3f560f8b042d9757413ca62dd069482e2417a20bf1071087ec2c5bb5f5d04008342418ba0a93208482fc43fa20bd104c082e241aca0d93300a8348cc7c20e1907098be3c1e415f5d8400831741526410905788a38c53b60f7906bc87ec416ca0f5d338098f841a420ab307be575761a120b090fff904241a2a0d250592835bc17120c2905a482444a0520a50b0aec29741d2608033d2e92fb41b9a6bed061e8208c1846612cbd2ec2d5c15ae08b730f882034a4bb0e2d3a4e589762fae080f07cf96e72b8bb0e5504eb82fdc167e579caa2ec7ffc82120ac504628307ca2920f1ea42ec267ced1a0cdea82ec31bc118a405d879a826b4e8e95f9d9fdf8f66adf3b0dad361a9ed347b35579dbcfc836b4149d479db9348843ca6e95b9d8fff8283cb61a17beb9cec7ffc121e0a5f2e0e82bfafb3b0c01058487ffc16820e490487826b49069459d87229e676e6327474accec2974afda0ef304d69da74187a5c0104679b0d415ce3d011ecd5da76c03a768cab4ec3cd43ffe549d078b8265c16ae0ad70beb830dc126e08b7075b987c4135a080d3a4ed5024d869549d860082c243ffe741d2d9c9ec7416820a4907248243c111e0d8f04d69b0d48e3a7e2d05b4901b474fd471d867082edaf63b1fff298e87f7c1c7e731d859f94072a63b0a5d074987ffcf23a0c83054183dfc17fe0ef3328ec2da4111a2cfebc8ec7ffc823a0d7f057f8337cdef24bed1a57504761d261fff390e8394c19fe0ef304d69b0d497da08cf07628f66cc5b25c00b90ec7ffc803a768d052f92fb4b83b1fff37f683b141a9d741d8fff8354411ee080f070782c3c191e098f04d691022a03b08bf300ec26b4f3f1401d8fff85efced1a0d7eb7f6c7ffccfda0aff2bf6cd2bcdef167ed8fff9d1d4d8ea09ad06a75afb6f3f24864a5f6c7ffc821227bf39409f8b49eda78ed067f87f7c15fe0f3521449ae84a0026641238888dac1dde0f1f361a83d94505e09db061d8376c14760a8704339cbb461c2752d367082d14183d72ed862e904241896213905f99f90419360d9b06898244c66ca44ed845e8268af1db0a5d07499fdb4187a0823061183cd41c5a612cbfb6c3cd41c5a79f9245253db63ffe0a132db68367c14be0f35323656db63ffe636d067f82da41e6a652cb1b6c7ffcaada412d079a87f7c82da410936d6555b63ffe0b690fef83cd4c202))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98ea0c5dfa4c1caa769d045f82dccdba5768b8779826b4d86a0b693bc05ea2ec5164c8aad45c3b1480b96a8ba00e82dccaae5728b866f9bde2a5170b7323c958a2e18020b090720835241b2e5e6ca645c300416121fff208492fcc1ce60b73060a8b62414b6095b05f98302c13960e6b040585faca2160b4106a8839241e2e087704878223c1d1e0d8f05b4826b4c216483506d097044ecc2095906ac835dc77f60f77073b9e2e411725f74a885c3cd48215610b8506924e282171fff310583dfc19fe0c370707822bc14be1fdf0bdf82bfcb83a520b06e69c872a4176d193a3a5882e629e780b05ab82b5c2fae0937045b83adc55a209ad3a4e5e02e14ba500b0fee82c3c9eea0bfea805d1fccafe60dcd2236826b463a60cdf31bc95fb2afe74b75059f9afb28fe708f704fb8203c191e7e92a5f9c7ffccbe60d5104fb8203c1c1e0b0f079a82234d29a310b2bd9597ce18020b090fff903cc16820a49072483c5c10ee090f044783a3c16d20f350400834248212088d34a682edcf1e60d8f3ece826b41b4258f306c282314158a0f7706bb89bbcbf4250e932e65e3ce1a8a6ab2ac79c3914d5660d8f07798f73c653e0da6a079c3a4c3ffe537306a982d4c1efe0b69044695ecc1b0a0945072283d3c19c25db8a9b9c7ffcf2e617d7069782f7c2f7e097f079a955cecf26768d23c990072f2e71fff383995ecc1b0a6e730717822bc1e6a694d072282e3adce742732d3982b5cf4e6694d07228325af4e741093800569ce1e6a0945398e989cc11be485cb139c3914b33942738fff833fc186e1fdf079a825143ffe0aff2c3985eb4fa015873aa9a836848b3a739cb839d0424101a61f127d99becc161a479cb7d9c3c34dfa54fb38fff82234115d57b38fff9b6ccc36617b70417838bc115e0eaf079a952ccd29a0a1323c982e3adb6708010fff83c0416ae0ad7061b824dca9660a13079a91e4cd29a0c96b0d9dfacc161e4832bf59c29741d261fff355992acc19060a8307bf82ffc16d25bacb559c284ccfa54ab38486920ccb6721fff2a5982d5c133e0d9f052f8237ce46554b38fff93ccc19fe0c37045785f7c3fbe0aff2b4e83cd4b83a0dcd361a83684f3394f3385b49accc1caa0ad7071782cfc1e6a5832b599c29741d265fd30fe18208c184608b70bd7824fc2ffe569d077983734cde20da1208483cd4d29a282f046782b6c1db6082705738a1cc162608c50562832d4193e0e1f137797e8461c2408cb919c200418ba4109079a960cc11d20ce90574831bc135a405d274a836847c9d5833b5f683734ad3948338fff87edc11ee09f707078323cbfa70f35292e5bf4e8212210f393483cd4b59967d38fff9f74c1caa0df704cf8277c2fbe0c3f049f90f4e1e6a7e92bee9c3cd48ba66dd38fff82fdc3fbe0e3f23c9971728ba749d30507831fc8f266792a4e9c300416121fff356982b441da20a4904878223c1d1e0b6904469a534176e0e2d27265ab4e18ba0a5d054983a4c82126d5328009ae8496a66753064182a0c11ba09dd071693d4c46d6428924be8c384459e684139409d8b4b0c25c80a7a9d5d4c1c1a4e52aba9c3834e0a56753852e83a4c8f260e2d3c299b0d296a71fff07bf833fc14be479306a783cb48a316d538fff83734926a695307bf833fc8a32479306a75a54e14ba0e9325299b0d419060a83046e82774111a4e538661830d4143a09f504e383b6c1c8e0c671bdf5294e111a0ce114178276c1bb60dc73a2991e4c119e6becba29c29741d260c83054198e22f0a76bed04118308cbf3a08ceb829c29741d260c83054183d3c7b360c35050e8276c435e09f4b3c9c25fcc4b947938fff823c41a8a75930beb834bc17be17bf043f825fc90ca08ad3ae2832faeb271fff34c98257c147e0eff3f4982dfad3271fff2f49820bc1c5e08af0bd79fa4e111a525caf49c7ffcc2ba0cff061b8297c3fbe0801058487ffc82120803214492fb4157e47112a9a8368492fa30e128c882584505e0adb04ed82f6c3fb60c3b076d8376c2fb6083b051d83cec11f61ffb05838261c170e096706dd83bec17f60e0705438371c1c4e0d1706bd8231c102e0d07043398404d0fa5563078f9f78c183e6c6306f582fac10360bf30ff98242c1116098b04e582eac19360d9b07458382c12b22d010bf49bf8c1a2a0925300982fc4124209810fd88206418520d6f05a482ac412226c6905fc9a0e4107160138400834241d820cc905185bf8e10020d09062e82a4c13ca7b0305f883b0414620f092ff88264c116644ed07095f78e1a12410905dc826e4bec609e52171940f417e60df3068582a2c1c5609ab050d8296cb82234e306e582f2c2f961ff306058282c1e561fab07c58216cc5ba5f5d069495c2285c71fff06f582fac17e61ff304c58272c1b360e8b04ac8b40419327b0307778bbfc17e20b6304bc8384abec71fff3eb1837ac17e609cb05d58366c12b22d01068a8326414f20eef177f82d8c1c257d63a81e82fcc1c5667031a7197772aac708010684904242ff250e906dc9458c4dde45cca8b1c34243ffe4109060f9b18c1bd6081b3c8482fcc1216098b06658272c1c167f2304ac8b40472760e65060296c441a316c63868482c2415260e930fff904241f22096107b08a0bc15b609db05ed87f6c18760edb06ed85f6c10760a3b079d823ec13f61ffb05838261c170e082704b38385c1b760efb05fd8381c150e0dc707138345c1af617fb04638205c1a0e086730809a1f4a32241230bfc9d984a1d27de906dc9fc8c14ca0e6504b2948f417120d93077782fc41e920dd104698274416926c9907a983a441ade09a5052a83be41b66373b06ec8243414a17f238684829741d261fff208483454124a0eef2c9182954a47a0bf104e88332445560df905c483d4cfc320963061482ecc147a0f71049a82732b2470b09074983b9415ca0f532a8882d2282470b09074987ffc1e3e73033a219b10ca8460b15064a8239419ca0b4907a982ac417da0e6305fc8bea410522aab05ec83c62a8470c5d052e82a4c8212) (ReplayFast.packedGroup 5 0xb393d458200c165a0afeb2f5da9acfc560dad20f59c7ac169e422ab8f5d08ac1dfe0b3939c5507ae1672634b0467826b4a51617febb75c7ffc1a060c3f04ff83dfc16727a8b04d690e22e5d70a5d074987ffca8d6476b0fee820f41a060d5305a982cdc111e0c3f04ff8237413ba0f7f20b583d3c1ad2088d067082ce4f51608032bf683b14fc69476badb583cbcb8555b6bad9c830043ffe556b05a0837dc121e0f0f0547905ac176e422b34a6555ae3ffe7e6b05bf823fc2fbe1fdf20b58353c84560ce12a9a505ae11e247aabf35c3004b4d60d41076b832dc845a7a6b06019a532f4d7506b054b569ae94d66a6b849f9c1aa94d70a5d3835830f42f860eff059c9ea2c1806694d28358233aa8d71fff057083c5c132e0c37049b822dce0d70b3931a5541ae3ffe47ab076b837dc125e09df0bef830fc127e0b3937c551eae18020b09261583614172a5b39265582d041c920f0f04478342482120b393d458300c100617fd13348363c1bd60beb0bf58206cd86a08c5056282fcc3fe60c0b0485836841eee0d7704c58272c17560cab07258256c1c16684918708b624f7f14cab858495cac1a920d37059b908b41672410925e58284c118a0ac506ab8395c1806266921ec8c384d929572b8fff970aca6560b7f07bf82ce4f516545d25e554caec2560d03059c9ea2c1806266904018206c17fe49cb048582314158a0e0b044f8287c46d65dd8b095d78ac167e7c2abf15c237cf8555e2b852e83a4c1e6a6c35141782b6c1db60ae73e1587f0c10460eff2a1882ce4f515422b859c9162af8570b393ca5570ae18fe0b392da5530ae16721fff2d9c9c0ac90560d03069b83c3cab95482ba8159ea2ae0570c7f2da5540ae3ffe6fcb048799f2c10060d8eb7e5c7ffc8f960f7f21c499f2e1de675caa3e5c7ffc979675cb07799672a97971fff36e5828dc15fe0b73079a83514d3256dcb8401826dce51575cb85099c72aab97095f051f83bfce7160b7eace5c33fc3fbe7b4aa4e5d0424b19571cb852e83a4c3ffe4ecb064182a0cca3a0f7ea765c2974b69642cb061e82adc1d1e5c01057383b6c15b60f3514179b0d285970c01058487ffc81960b4105248243c1e1e7a8b05fe9232ab19730e11edd8392a9197088d05b489ce4add26200a065c7ffcee960b7f0fef9ed2cf515774b860098d2c1a82422d3da5c300ce8e95b4b8fff820dc141e17bf04bf98d2ef29617d70407834bc13be0bdf043f839fcf5160c0335455e52e10020c5d222583a0411d20ce9057483a5c2f6e0e2f055782ebc1e6a7a8b2a2582e3c821208030722831bc80ba505d04d682b14179e6c3504e783684789e0c58aa25c200cb5160c6ea225da12c1ebe0d3f21e95a12e10026f8b064082d5c15ae0e373d458300cfd256f8b862e90e2c16ba0d0f04af828fce7160b4f06b483cd4df39738b879a9da2ca5160dfea1c5d962c11ee099f06cf9ea2c18060803242e5962e1e6a798aa2c5c300cf515798b84009062c150209f73d458200ced16)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc5f072f82d7c1e6a7015292e5786ee5d65b39060082c243ffe421b0720835241dae0a37059b908b4135a080304db5086e18020b090fff93fac16820e49078b837dc121e0f0f054783cd4135a0dad06c782edc16e60d45059c8200c93a54febae1587ffcb7d61fdf071f82cfce0d55beb8fff9dbacc7d617c33835823fac7d71fff32f582dfc2fbe) (ReplayFast.packedGroup 1 0xfff9ac6c1ed20d97043b87f3c115e0eaf0bd79c1aad6370d090fff9d46c1aa20a89044b87edc1c1e0b0f06479c1aaea371fff2f0d837141eae0cf7061783a7c1f3e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 107)) (b20 : f 20 = true) (b23 : f 23 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 46, 65, 77, 86, 113, 145, 168, 193, 201, 207, 215] := by
    by_contra hno
    have : (neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 46 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 86 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h46 : (2 ^ 46 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h46, h65, h77, h86, h113, h145, h168, h193, h201, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b23 b32 b38 b43 b56 b72 b84 b96 b100 b103 b107


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x34e814ea1ffd013a0e3a831d604740875003a87ed03ed703da0dda83ff41768076b0eda03fe836d40b68336bc37f8136a01b50f5a075a82ff606b403fd0d5a82ad077f706fe02fe867f413f803fb0f7e077e81bf435f8056be1cb40cb5025a822d002d43e6b079a039a86cd41668066b874d034d415fa0534193580bf073f4126a0cfc0135e1e340e35027e818d068d4146b0c7e011a870d41868086b820d023f401fa1f7c003587f503f541efa07d41bd5f81df02f5436fa03d40b7d01bec3af81afa057d0eea06eae197c05d50cea825f02756017c01d50f3e839f019f7869f07b541daa0a7c06d50d6ac15a804fa02d50e3e0e6ae0c7c047d043e83350135608d4007d0fde83ef01ef7c3ea8377a0f5505de01de876f60dbc05bd03aa866f026f70daa05aa80d543aa81aab02aa0caa8255402a83cabc1ca80caa1a55052a012a8715601bc1ebd075e81af06af7062a022a8215400a83f2b07ca03ca86e541728072bf876503654157a02bc05950ccac3978132a01950f4a074ae0cbc0695025e86a5022f60a9400bd014a87cf03cf781cf07254192a04940895004ac3e281e2a1b3d038a0d8ae0b1403150e8a83450145619140915059e804507857c06783a7a0e15030a0d0a8285602141c15060a834f01057040a000a87f941fc80a7b0c9e0df282f9407c83bcbc1bc80bca19e504f200f287b960ee406e50d7282b900b970e7206728139411c801cb0fb2049e83d940ec8027bf0f1e0db282d9406c83aca0d658159065941c7a01640e65c0cc834ca063d05320132c38c818ca046504320032f0fd207d2868f43748174a0a3d808f00e943b4a0da405a5c3348134a01a507520352c3548387a0c3d021e041ef872901294114a00a41f250792c00780e4a1b2501920e92e0d2405250c928249078960e2406250d12828907f778089070941fba0c24042503eec00483f8a0fc503e205e2e03c41bdd05ee8271007161ec40ec501ee81b107777f837701774058a1cc40cc50262c33b8118a00c504ee00eee1edc0f4503a286d102d1603441d45076e835101b7786b70651415ba094402dd00a2c3c8839ba0e4503220d22e0a4402450e22831101116084400450fc283e102e17c3b081b0a05850cc20f428337604dc08dd0742803707d7703420d4282a140508390b064202428221401083e0bc1e080e0a0b050e8206828141619040905008287810381703020d028281404081ebb0e020602810141008000bf0ffc07fc81fe437f017f203f9877e037e40bf219f8075dc36b803f21ef9077c05aec06b83aba0d5d037c0d7cf02ae0cae8257402b815f21e5d80be039740cba0cf804f9c31f001f20f7903bc0dbcc16f006f21d7906bc02bcf865e025e402f21e781a5d033cc14b834f20a79013c0e3ce0c780479012e821e0717600780c5d0fdc83ee01ee786ee02ee407721db80db902dcc3370137201b9075c022ee06b81ab9042e801707e760f9c0ab903ce86e700ae7f0e5c065c812e4117001721f3983ce01ce436720b381d39c1a700a721939049c009cc3c701c7206390d1c051cf05ce01ce870e4187008721fd983f601f6437b20bd803d9c3bb01bb205d90ece0cecc13b01db21ad9016c0e6cf83360136411b200d81f5907acc0eb01b3a059d02ac0ccee099c019d0f4e83a701a761a9c0a9d014e87270327781270656412b201581e59072cc11380cb21a59052c012ce1c58009d0f8e831603c7604580859038e801607e67e0f9807990dcc82e600e64363b058e018e876641b300b3386660747403321e980e99834701a6435320a980299e1c980c99028e8126022643e33078c038c86c64163006338647074641a32051819198247004743c3a09180119f0f0c070c818641c3834320a198086070641832061c0419c3438143a0819000c010ec3fd0383a0fe903f40df4f05f401f4877a418381bd205e9867a027a403d21ee80ee9c0838103a02e90e74000ec19d03fda04e907f60474ff81fb003a43ed21bec0bed07b4c07d80ed21b6905b401b4e1d680d6902b4865a077b6096801690f34837b039a7819a069a414d202681c690634c08d010d200690fd407d4e07a81ba905d4817b067b603a81da906d4827b016a7c3350135201a90f54075481aa61aa801ed055487bb03bb70376015486bb4395015db01760e76832a419d80953c115001521f2907940394813b61b280b290c76823b003b70e940694814a43250125300940f14838a40c503453f05140114870a418500852002987f203f240f921bc81f6dc179007921dc906e407b6c33901392076d0db605b6f01b600e483b243ad839920d6d803207d240ada1b480b49c32d80692096d0ea400b6c1a900a9219490f3604a4f8052079241cda066c0e490d36c34901492024905360624e026c1c6d0fc483e201e260c6c046d01c4821b036278662001b43f5a1e880fad0744c0d1035120a8901440e44e0c8807ad0dd682eb00eb61dac0dad02d6866b026b7f00d60f8487ab40e101d5a06ad86ab02c2406121d080aadc0558395a0cad06840256c0a10115a00ad0c840484f0f96079681cb40410365a0b2d80cb074b41a5a052c192dc1258025a1e2d07160316c3458145a022d0e160616f810b020b4005a1fcc0fcd02f8c0f98379a0bcd01e60ee6e0dcc05cd04f8807c07bc60ef006f10ce6827306bc782bc00bc439e20cf018f10478c01e03ee20f7100e603b8e1b700b7101b8875c035c60570197104b887b3005c7e1e700ecd0366839c019c434e30d66053882b34059804e3871c031c408e20870007183ec01ec437621ccc0bb1e03b01db106d8816c066c4136300d80f5883ac40d60356382ac00ac439620cb004b1822c002c43e620f300731f05980198874c41a600a621931824c004c43c620e300631c3460199a0a3101180e18c1860099a043104180018f0466006687d341e981fa207d186f402f4407a21dd00dd1c0ba033a201d10f680768c0da00e9a1b4d05a60568ff01680e688334409a001a20f5181d406d4416a203501d51c1aa00aa2195104a800a8c3ca01ca206510d280528f012801a68753438a01a9a054d83140114410a2194c094dc1f200f221b9101c800a6c3c983b220d9102c80cc8f8264006443d220e9006910726c0c98349a1a9105480148e1c900c9102488224002461f100f11038886c402c4780c4074441a22051019110488c02203c220e1105260308e1a100a11010887040304604100811000887f803f87e07e01be1012682f80713407c306260ef0837840bc0089b86780213413c201e00ee181b80013435c20ae002e1e1ce00ce10fc6813803e3411c300700fb083d840ec036c382d800d843ac20d600561865801e341cc206601a61f0530013086e341718071a1c618763036340b1a0c60198dc10c000c21fa107d004c6c0f40031a1e8d07460dd0f05d001d0876840d181b421a8d86680268403421ea00ea1c15183542028d05500150c3940194204a104500e46fe0c8c1f21079081c806c84164302460446874841a400a4386480248402421e200e21802307c341e1a1a200a21e02201c2106108108020840e1b00100fe086c341f800f8386f002f0407821dc00dc1867002c34061a1d0c0d0df02860c868243402183c1a0e0d8270007040c1a1ec00ec1c0d8035820ac101600d06c3980141a020d0e060660f0606020681304118001821f4183d002034001a1ff40741c1fe80fea1bf50da005a0c06803a820d4105fa02a0fc328007ea0e4105200120877d60df41c4102fa8310067d704fa0220807d410803deb077a002081bd435e83f03c1f000f021b81057a017a82e061cf403810ec0836001607067a027a863d413000303047a007a87a041d000d03e1f740a8107ba81dd06dd416eb014001ba872043ae81aeb815d0320432ea04800975822007c041e0207000b01e030001750e808340079d61900090100808780039d7070003008680414000ceb010006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28c98ec98324c11360c9b057987bcc1336179b0b198334a66933409042448d2668121f889ea4c2bec2df60c5b0b2d834ec2e4e0a0717608fdc27c93173305e94b9263ef20a449b24c216c3cb60c5b04ad8351c114e38c09e24c92c419a52c498af98d12615960c389224c764c19a615e30acd881263de61f1a9fc4c5b34501217871d208bb0277130c9304de8326c3de60bea9ec4c5fcc12352d898fff87e343c7d25898ec685e0c531317b518c4ce784104521898ec685ed4708209ab1344c7bcc18d53a89869a828b25513170b044d8b8c419253c8985798e42259130af3060d4d22611361e9b057985fcc3b16158b1b844fc264fa232311b84cff44109127098bce82af4117a0c931b288208a7a130893047e8226c15e617ea9c84c232c1071290986008e68412b61e5b0f208564416621ddb0fed8316c16b617270fa38c6826813098b1204c77cc2d960c389404ce6842d9a095b04234ffc62ea21e4097f8c2bcc119537f18bf88578a4fe30af305454efc618e208710bd14cfc6192623f18b5e830e27be3094d0bd14b7c615e609ca9af8c2cc44be3086905ed8596c157531f18b9485e5447420d3a9778c2a8c19a536f1862d8776a4de30c1d0ace4ebc63b260b4b0acd8334c2d4a0ca50b2c4d3c65ae217289278c32a4145138f19b288324a51e30bf105144c3c612b61e5a9078cedc43e913f71960085e525ee30bab0bf987b2c18713b71869d87aec2e522371848e8f5c611a216e896b8c7bb410d135718b9c826924ae31d930679827cc15e615f3044d8a6c43b3639d09338c5e743b260a23055b8324c7da2089b1a38c2bcc19e524718bce8aec43cfa0893044d87a6c15e617f30ec58562c47612bb193e88c8c447633fd10fc44f6c619a608e304d94d6c63cd20d1492d8c5a043be20a2894d8c5e741836089b05e1879f4112536b18bce8764c71620bc30f3e82d0c11260cd3044d892c615e6099a9c58c764c1836161b0579857cc13360a9b06698238c11252b318ec9833cc13e60af30af98306c11361d9b05e18224c11660cd29f18c27842f112e318b5187a8c12e1263186498e8c63e7a0adc9518c2e442e5132318ec982a2c3d16158b0579857cc2fe6099b0b0d87a6c4ba13fd18ba4877a413d20a2893e8c764c3b161f8b057985fcc1836089b05cd89746178639d184498324c11c621d18fe98334a7da3080105b082b842d0126d184518334a75a317490bce82a2c11361f890649877a42d460a29056e85e2c41a315f304f54fd463f3a262106618e9424ea31f9d059a829843bfa168c91a8c7e7410fa255096a8c2c0c1a061f3e92a8c29f42e6539518b6185a34179a0c7290a8c2b643c893e51856e8b94615e616ea9b28c9b841535265186518324a74a30bfd06394a94619aa0adc9928cd1441935225185798226a78a3089b0579858aa68a31ef305b549146172609c31b104a1462be630518565820e240a31fdb1cb082d6c2dda27918fa382e7277230c011e4887bb473420b9d04ad82d1c3e8e1e5b0b1d8596c16b60abb0fed821a41ae21e410ef0878c445230ba106a44f24618021f491b888778417c21e410f2d8df8412b6173b0b944dc463e9221111960876741a920d470fa38316c16b60d3b0fed8a4462e520b690f18484463e920b93120885ca41a7608bb062d87d6c1a8e0aa71608c2e742dda30e09208c7d2419d21f690f18835242fb62fe184ad858ea6fc30b93042d8796c18b6095b06a38229c5b4239a09af0c26841a6125e185da8e7862c3615f30ad54c786123a16e890f0ccd0415b93ee1861c8208c6dc30acb1370c57cc2c353ae186a38ab86748217289970c5ca41a7608bb062d87d6c1a8e0aa70ece8c3863c3a0bd29070c7d241726173b0b0385d1c114e39a10b948767415d20d1d0bca8958616660bd29cb0c7d2417261ddb0fed8316c16b60d3b0b9387d1c2e520bd3068e8767278c30bb5041c82eac2fe61eca9c30c239417a5286190d08256c73412061843982f4a7f431f4905c98347415d20bd30bca85c9c47430c5b06034f68612b6174696d0c76742dda25a1868e82f4a7343174704538c68658020b9c90d0c7e74158e0d27059e89a862d260afd0ac94aa861772167b1150c316c1af53ca18be68351c18b60c469250c764c2ff228a1841985bd261431f55057a482861002174904088304413a1272195e082a1a7643099b05798232c3fb12321859e878e42d720c7d065c4948613d615f30ecd4a486172a2c010f4e8f8862e4e2e21862d8351a6c431e3304a1498863c3a0cc30b464a8863cc60b569910c7e742b7a1fbd0ac94b0862f3a0add0f1a88d043dd528218b04833942dd1202184008d0042e912fc18af9827ca6f83080104b08f9027783165b0f3d4af062cb60b4699e0c596c2df523c1842d879027b831e7306694b7062e921fff054f82efc145129c1848e85ca263830c1d0ece48706123a1eed0b944bb063e920c190f0c85ca27583174918608764a65830c3b0b1d8316c12b617270ba38e30658021d9c9460c298c167930c185a985d4c14513f418ba48764c2f921fc906694ed063ce60b8304114cd062f06082291a0c7bcc2d553d4186a482d2412122541847887902728308ed0bc682e72628308e10b6a85ed27c8308e10b404b906129a1f410b48499063de60a1a9d20c316c1a752a41856e85a0444831deb1e20c5fcc17e52c4185798226c112524418faa8e1062f0608f49420c76a417393041862d8256c10b6163b1bc0c790412120d489dc0c5e0c15b92b8184538b0047301238186008796c2c761e410f0483522730317db0b9d85d1c43030b31069887d243b3a0b9d067485ea42e51328185b285ca245030c5b042d4f2062d8a0d03061c4d20618021e5b0b1d8352416921e091f80c7dc43c812f018b9d8dc061a622701846885ca2760317291580c35443c8133018bd68327c10fe1e7f16004d4063e920b930b9d85aec2c0e08a7160085e543eca08e50b9482f4c3b220b7104f6821a25803300105c94d0062d020a2904f9857cc2f15300185b987dcc17a5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eeb0af5877ac3de61df30bf9878ac10560bf31fb24e4564c2a3e15170a8845612f217f69f0ac25e412ad2e159d0a8d85612f2092e930ac25e42ecd3a1584bc835e42d5e172f0657828bc1002179d0fa78290c5bca1f590bac85a0419e60bf3057985fcc11961deb1e52830e25bcb08010bce8764c107208cb056582bcc2be60cf30be5858ac2e36099b0b0d85a0416f22c7905e185fc42d0a15850f59879f43dc53f658b4082de42fe2168493b2cad94754a3d2495b2c7d2417260c3b19608316c1a7625658b938f1e42e5129658bac820e262cb1f491cd082e7412b60d4705a3833ec18b6165b047c834ec15763b690b9482bc410d128658fa48ca942e520d3b045d8316c3eb60d470f1382a9c4b4923a58b5682e727b4b0af30fd8880a26b4b0aa10b40496962d5a31a49cd2c96e42d9529a5840988542634b0b930ece8287417a60c631352c304c2d253aa585d687dc4169132a58b568ff12454b0c5b065d4f2963f320adc9652c343c2c5e09791a924e2963f060adc9452c5e7414063f449052c5fcc7e4b1deb056e4bc96448222249b92c5fcc3bd5272584f085e5a764b09e10b3b4ac9613c217b71a928f49612f208769692c5e642d0135258bca8301c3c0e0c5b05ad8c3a43fb60b309712cf1042d0136258fe1825f458413a25845e8a89612fa0adc9912c2b542d0122258bce8580c18060adc9a12c242c16160af30bf98266c123627449fe2c7e3441892fc5925887aaa6f8b0af30ec549f162e8e28c49de2c2f4c143a099c99e2cbf043b3523c5841c8334c496208ca9ae2cb2243b1525c5862d8351c518929c58fce82e4c2fc6081305e982cf4114e3ac584ad82b1a558b0b93042d8796c18b6095b0b538229c7c9138c5852685f32518b0c1d04ce4c316183a17cc9062ce7e452893f458f0182b725e8b1e410f2c82c124e8b2c7904114ed16172639a105ce8256c1a8e21a1062d8318c728b172705e94a51618020b931dbc893e47c0a350504098a61473420b9d04ad8351c3cb621a1062d8790418c6172719c282f4a7f0b17b705b882d24720a3b8599e0828ea570b0bad05bb4ce1615e21e91043482aec2cb60b470f0e85672530b1f4905c987bb42f5209ed0576876a42d5a2c8504ad8229c460a0bd29642c30043f3a1e5b066d82fec2e0e0d2710d08790413261efd062287754140a0a209182c5d1c63913d0584f985a025a0b3aa904344d4163f3a3e05059e4e41618021f9d0b4c856643c093e05860087e742cc627f9062d8216c61d21e41057887964160a16fb04fd8596c16b60927056d8564c6ff30bbd051049fe63e921f9d057d8351c3c4e0b9d0ac9876a42f7a0b049cfcc30043e921f9d0b4c87a642b320c130622857ec17f60c5b04ad82bec73421da90f02493e617260cc705638316c12b60d4704538e6844ef33c790ece4ede618021f9d0fff825541aaa0d3d048f82b7c2bbe17df05c0821042bba1fdd132c835dc7a7208f313dc825e41a5d3c7984f68c38258f31d930b398f70248f30af30fcd4e1e618b6168704464c1e645920bd2903cc5a4c2f0a0d0497dcc7d2465c20b9293dcca2e473720d2f06b28d6e4655216ad186c4d6e62d5a235892dcc77cc131539b98fa48270c1a621ddb0fed8316c16b60d3b0b4387f1c3c0e17290ed285e541aca17650f618323251731f4905b2823441a621ddb062d87aec2d0e17271f7487da411193d39841f825cc3d8a2938929cccf243fb5393985c8877d25273167906818797c165a0d2f04bc8359444722c01126c85c9a447320390fa8834c43bb60c5b0f5d85c9c2e123ee8901cc7d2445b217951ea48301c140e1e07062d8596c16b60d3b05dd87f6c2e520b3104d4876442d9e09590ec68290c160a08230f918e3c245b31f490ed285ca41a7624d9862d8776c19a20d30986cc301c3c0e0907062d82d6c3eb60d3b0fed8231c4301235985c9834ec11760c5b0fad8301c1a8e0aa70bca87674174a3659850e82f4a4cb33be9063c876543e2a0a9506bc825e42d9e1e5f05818be64107e09730b628dc625f331f4905d689a64413209c3061d858ec3c76093b19608316c12b60b5b0fad85c9c73421dc705938c2624d3309c3069d822ec18b61f5b06a38271c3c4e0aa70ece82e746133170319f44826616920d4905b88aaa26e330d09160c8592418760a3b062d8596c2f7615fb05dd85bec13b209590f2282c143ec61f230f8982a6c2be6161b0ec68f06614860822960cc2dc43d5a1f4906a48d4a418760c5b069d8a7225fd32c110ece4dfa61486161b04114efa669d20d0912f44cfa61726159304c9824cc17660bd292f4c87a418b60c3b0f568352243d335690fa44fba617260d310b7487f6c1a3a0b5b05e98781c174a17949674c2fb42b3934e985b887ab471d30b4917f08ae0261d30c010fa48216c1a7637698f2087a442e513b6986008296c2df61e410fe085f043c093569869d8ca0441e139698f6c82cd414c131698fa485cec2b7631e10b944d9a618021f4905988776c17b61fdb062d8596c16b6085b069d87aec2e4e0abb0f0387d1c3c822c011ed485ca416ca0a0911b84f6a63e920b9306b88faa43f5209ed0bca85d9417a53ea985c9821a42b3a086518704eaa613da0bd29554c28242e5132a98fa487d441aca17290ed285e5249530cd104974e2a62fd20d149454c76b4187d30a98ba482fa42bd20a289794c24743b393729861d8316c2bf53b298fa48216c3cb60c5b04ad8776c5e0135299960835224a53179d0ec98320c15060bc29094c5a8c1a993e29852c830e25c5315f305654d8a610021f8904248dfc47b9132298fa48796c6c92095b048e85cec73422829857685ca2605325e10411480a6151608489fe4c3004178237c98f208216c18b61edb0bf04cf2616b61f4691e4c7bb440a13dc99df885a025b9315910f204d726173a3e2105e94e7263b3a29c98b0e85ca263931e1d0ece487263e920b9305b285d944d93172905e9822ec3eb60aa69164c316c2e4d3cc986218334a5993264105e54d32615e6099b1c64c210c19a5) (ReplayFast.packedGroup 6 0x1e2106b44c5f62f3a0c93044987a8c11c60adc933ec799419c62c41182e4c9f615e61ef3135e828ac114a17b10efc4e1f611460b831dc48a3243cea270897dec7a8c15c60adc93dec20042f3a08990fc78e372477b09ed0b994f6f612b624bc96dec338c112535bd8ec98306c11360c93044987c8c116617330ec182f0a4d7b17490ec5858ac4d1a0a28915ec2e4c2c0e08a7136e85e52497b0cfb05fd87de4188930bd8452828a2417b1fd31f9ec2f0c5e7b098d04614dcf617a60ce50bca4ecf67a7a1f48959ecab84180d333d9156824c2467b3add0ec94f4f6180e0907062d87d6c1a7608c71ce44c4f653821d9c909ec2e4c180e0907062d87d6c2e4e08c705e9888f619da0b9c9e1ec9ab43b392c3d9c1e83002687b08b30fe1490f614863fdc9c1ec34c416620b5116e4480f659121fc29feec208c59920b389beec57f43d8527dd8600834c4659a0b510f2048f763eca1f510bca8cab41a6125dd863982f4a73bb0d3b045d8316c3eb60d4705538db765fd20b92936ec7e9417a53add860d8226c10461fd306494f37617c21de10f204d376114e24dd9d548e68271bb167904478763446b920dd8fa48216c3cb60c5b04ad8301c7342335d8fd485e5246bb17d91eaec764c11960acb0b6582bcc2be61df304cd8586c2d361fc3132ec208c1926089304598874244bb0abb04344f176180e1607062d8256c10b6163b16ce4c1763b26162b04cd87a146f3b0ce3066949e761796264104114ae763e920b930fd48219477892d9d86008352416920d711f8e4a67618020b930f56885343c820d7105a488b34187632c104f68316c143a39449a4ec56942f29249d8547878b4111d289d85518c8744e3a0c929f8ec24243c812f1d864987fe44e3b0c9b1d8ec7bcc14552b1d860087e84174208789e8ec30043e920d31059882d443ea23768988ec352416923e1d8600834c416620ba10be087902543b16090b944c876198a0aa3065282fe2583b084304114d0763fb633c905ce4e0762d8a17d8940ec30043f1a0d31059885d443d221e4093f6c94e43b393bed86008352416920c091f804f7b617a60ced04ce4d7b63cfa0adc92f6c20041836161b048d82bcc2be617f306798762c2b560b0b14b64cbb619a62521056e4f3b63b260c1b0b0d82bcc2be6099b054d8994419a53f6d8bce833cc17e60af30bf987aac18361deb0ada8208c117a0adc92b6c5b442dd1396d85ac821e252db16811be08c2a4176a1f210ae84d9b645421dda9336ccb3413220bdb1de085ae244db0c0106988776c18b6085b0f5d87904181216e89036c7ab4555a27ad064a8b2b24f5b3d2d1c96878e4405a161d0b048cb043c9135ad8fa48838412b6163b06a487da42ed21d9d0bca89ab6118e1f5b04834aab62d2a28ac9956c781c455b0b5b0fed4f2b62ed217949656c838412b6163b0b0483522515b1595160085c9c194e0c5b05ad830ec2cf60a7b05a4878e440593d2d8f3d8596c168e2f289296c7da43b39392d860087d241726087b053d8316c16b60c3b06a38329c3b3a0b9d0fb4834743c920bd3041085f041a661eb89016cb33418013fcd8fa48216c3cb60c5b04ad830ec1a8e173b05a48b73665aa0b9c9ae6c7d243f3a0b9304e182b4c10e6159d0bd487bb4197216b91566c31f43c8532cd84c882cc2459b0b4917f08e682599b17c10410832e2499b0b93069d82cec18b6165b06038351c100e17950ece821cc15c9334d8fa48216c3cb60c5b04ad8776c2e760b3118a6c76442e51214d8fa482e4c3cb6364904ad828742e7608a71cd08eaa42e512c4d840085b844369244d86bc877da709b0893044d82bcc2f96162b05bc87a126f1b0d7906b349e361af21fb69dc6c35e4119d2b8d8ba48764c184a0c5f04b9834526b1b08010f3087d842d01298d86898a1943da2280c9f46cdc9451492e8d93708208a6d1b0d7d056e49a3617e216650b424aa3616061db49946c762c2f160af30af98232c13d628a5061c4a23679120cf29846c5d0c15b9208d8ecd8b1e27e1b16f30f7987d2a6e1b0d7d0fe149c362f3a0cf304f982fcc15e615f30bf98232c18361d9b0ef5830e458f23e0d856e832f41045360d8679827cc17e60af30af985fcc18361d9b0ef58b1e443c1380d854185f0a501b1f491cfa85e547a920c070f038316c16b60d3b0fed85ca46a4a1f491c82897d613520b309cfac31e4786a31b50562833841ac2211518ca8f8544c2a3b951b0a820042d020cf30b79827cc17e60af30f79857cc2fe61dcb0b958306c3c16164b0bc58572c3b361deb16528a5d272eb097905974a5d65e2a2755051c8a29450ea16e50f328599444ea327584bc85cba44eb17490ec98334c14520c43054887ce250eb1d9304bc85cbc7fa22c7905218345410460bc3055285a94131a202106698794417e216b306b44c6d67d6a3b3490dac5d842d013eb5860087d243f3a0b930b4c856642f6e0bad1fc285ca41a7608bb062d87d6c15f60d470553824143b3a0c631b2c4ecd647aa1f4905c98f494175a3aa518b2830ec65822635062d89592426b080106798c95412421680931ac34ec18b60c3b1d528ac9416ed3c359faa8e75418021f490f208796c12b6173b045385ca42d5a0b931b248f1e4734133d584ac8781247ab0c011e9282eb453aa1e411ceac25e43fed29d58fa48216c3cb60c5b04ad830ec2e7639a105a48cb563b521728916accfa43b393cd5842d8796c6c920c5b04ad8789c114e33e91cd04fd5618020d8104a08ad524eab097906bc87d3a56ab16ad162a8c59246ab08010bf882fc42d0220210679877a47b4931558679827cc15e615f3054585e2c47613a55841c8bfc464ab17cb0b1582de42d092c5596528c1544ec924558b94828747551285585448261260ab0ac51c8a8280c4c2a3e1515ca8ee5612f20a2e95cac2004422a3615178a8c654514a21950ef585d645c49319584bc85aba432b0801145287bac2bd61deb1b8a87bcc3be617f30f32878ac3e36082b05f987b8c16f216810bf8856125e2b097906574dc561002))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6b058d87cac2d9609850bd18345479020bf10644825342d520a28910dcfb8c78373c81160dc27842cbd341b98b58324c11360c9b054d85a6c3d360af30f79857cc3be617f306798762c2f960a2b0b0d85b2c2b1621eb0b3c894a243d72f6b16758abac2cf2278b18e58bf2a55d708010ba487cc411620b889675c7f9461d622f31c75c7d5c138a0b569875c5de47fa20bf911654bdae7ad6167904008f2042eb209e1067089d2a7ad708010ba487cc41162178914b5c27842fad316b840085d243b261679109587cc411620cb10b9b8dcac16ae09c50fab87d6471560b890af28b2ac15e60c1b044d8224c19c631ab066987f4c5286233d05e187bac3de6081b179e4c6ae2f3a159b0ecd87bcc2be6081b04f582b743e7a22ab85e18bcf410452cab8b158f7cc19c609849c55c2a2c2b160af30bf98f7cc3d362dbc9b95c764c15462c730efc87f9417120a8b0ac582bcc2fe616eb04cd87a6c5225212b84008b52c645625291cf98586c1a422c489915c2004599622cb18e58bf2c7fa2178b1946857cc1a420ce11e824bf2e10022bcb06908228446912bcb84008a72c15e608cb1e40833842d023f0d066c4a72e2e960cd898e5c20042f3a177d12b882364112616810b4d83384481122cb86738271411cd2ccb840082a8c3d4629b31e408348419c209e11da5895c44e971fe70b404ed2e2f3a0add0f7588d2e3de61f4b066c4b52e2eb21f591cf98852c15461ea316794852e7b1615e50ef4827a458960af304658f20419c2378b10104b12e2f96162b1ef982de419c6089304c285a6c2d1224089bc5c232c4f173c811dc5c27843fcd2b8b8ece82e744717161d122a4f62e100217490bce8764c7c1608110508858041992308b044982a1419c60c851ef982bcc1516172b05c48345455120c3319764c22e2f3a1d93044d8326c15360af30f79857cc2dd63df305e5834ac3e560add0bc9879941a2a1f3d1ab84f82e10022c0b04498226c2d360af30ef9833cc2d962af29605c20043b260a850671832147be60af3054585cac3f120d150670830cc2d0233c506694f7ce2f3a1d930b758266c400539f3840087c5c4a520c1b0b0d82bcc2be60cf305658abce2d020ce11e4048bce10022e730ba44b3ce2f3a1d931be98334c3cca0ce304498226c15360af30af9858ac15d616eb0fcd87cac2c360add06be826cc3f863a73068a827a44ce52e738f98832c43bf126738fff8f1ca74e71fff0b7c8261417e23c7384c68207258e71d930615828ac15e61ef30b758266c1936291297d9c20042e9235330640822c4196217371f99859e455662b3319618a6ce3b2608cb0b6582bcc3be616eb04cd85a6c52252ab3944e88b0c2fb208cb056582bcc2be6162b0b758586c528615849f99c324c2d361df30b658cb0a76671ea3178e4acce458617d9133e8232c49623f409a99c20043b2634d30f8087c5c4ba616790bec8232c159616cb0579857cc3be616eb04cd8586c2d360c9304498a50c6f39203384068230a7fa71f6d17e9c275419e937d38bce8266c3b360af30af98226c13d60c9317de8224a4ba71d931161859e42fb208cb0b6582bcc3be617cb0b758266c2d36177918be8a27419a534d39869859e42fb236e112944c34e59c631e315a9859e42fb23d5d0ec68597a56a71d9313298ff443b16178b0fc58c20c15e615f30bf98a274113609eb05cd8a44a4ca708010ba485e743b26209306498226c19360a9b0f4d82bcc3de615f30bf9833cc3b160a4b0be585bac13360a2b0f958586c2b161779144e82fe45e3a0cd30bf285b94114a08711c7e828a42d021df10fc482c843c420d690b598f42477020bc29049c764c15461ea3188985de42f961fcb041582bcc2be61df3044d8766c2bd6291398be8334a622717490bce8764c67c60893044d87a6c15e617f30ec585bac13361f9b0ac582b7419a60b431ffe85b94114a15f904d9828a412d20b8899f1c5e744bc608e3056e8eb0c2dd525e390f18764a73c71d9d1710834ea63c73ee319614878e4d860cd29f71c764c119616cb0579877cc1336169b06498940c11252ce38bce8764c6c8622c31f31835742cf217d9046582b2c2d963d5d0579857cc3be61feb04cd8586c2d360c9304498338c417a0cd29f31c828c1926089b064d87a6c15e61ef30bf9833cc3b16162b0b758266c4d7a0c4b05f58562c7fa22ba30b7287a9460b92ba3840085d242f3a1d93195182b8c19c60add066982e0c137a387d146482794155208490ba0884d2654708010ec98e1342b0a1e650bf88334c2d02176d1b614828e10021d931e118224c709a089b064d87a6c2dca15e50f3282bcc3de617f30679858ac133626bd06258562c2b0a0cd30bf8820cc6d8616809e11c5d242f3a1d9305718338c44063fd113618334c18660833045182b742dd61eeb057987bcc1516084b0465878ac4d1a0a291b618dc5413ca17d89b61ce80c100126c384cd8eb0e15e608cb1961c59e42fb122c38bce8764c650616790bec8232c159616cb0579857cc3be616eb04cd8586c2d360c9304498a50c19a6354384598238c74620bc294a1c5e743b261fd304518d7b4178536438bce8764c16f217cb0fe5820ac15e615f30ef985cac1836089b0bc58766c2bd60c9304498ff4453060cd30671822cc11c63283056e87cf42cf20bc294c1c5e743b260c330fe98228c79063283056e859e4536132838677827142f5d3c838f82859e41a2934838656830fa49070b930b938569c4bb930838ec98762c2f161f8b0579857cc2fe6089b0fe582e6c192608930bbc8940e1546379c9c81c85342c3a36489881ce60461e227dc9f01c7f6c72c20b5b067689e4274070bb10f5483504109122038bce8764c2f161f8b0af985fcc13d60b9b1001c9b4415b93ffd840085d242f3a0893044d8326c3d360af30f7985fcc19e61d8b0b7585fac1456158b05fc877e43d4617b1043882b741452168105a1877c411fa0b210fc44e3f6100217490bce8764c15660cb304718345415ba08a50f51828a45e3a08710b40877c43f12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5b069d87d1c4a5a17289627c7d2417263677107b8f23c1aee083f06af823cc53ee2b811ea38e3a412b617710b1d8349c7c060d49069882da42e520d3b062d8351c173a1d9d1d47c33b43e9a0bd305d985a4a791f230f04798b0042bee1dbf0b938229c3b5a0c5b04ad8e3a43bb60c3b0f2d8cc3e7c3a0d489187c983c2bee0c2f0edf876b4570238e904ad8cd5c3cb6163b151388d9a4c1f29f715c08f51c12b61e5b0b1d8ffdc3f6e09cf1c74835242ee23e031f0e4ffde77ee15a515138c91c10ed3bf790fb8764466ae0b311c7482f6c2eee165b05768897253ef15ad05d685dda43ef1f49187b85ddc2b5a3e03186c8c40c1a621795047485ca41a7624cd062d8adec439130f785d688d9a41ef1f490fce87774107a174f0b4785edc11e61dad15c08e3a412b617710b1d8f80c4d320d49069882da42e5136778600859344cce37b706c085d3c2f6e08f305d68ae0471d2095b19ab820ec13e235ad1f5a4dede75ae15f70fdb835dc11e62cb70ec882cc43bb60bdb0fed8316c2cb60b5b043d85c9c3cf617c70f0387d1c2f2a2f1704f688e92596f0c010fa488cdc2f2a0c070f038316c16b6085b069d87f6c2e520d3119668ac02466f0b93109b8af9c1a620b31160b85e444c2e0bd2909bc30043e920b9304e182b4c63ae23dd0bb4823a415d20d310eed87f6c18b60b5b042d85b6c10f61f070b4387f1c3e8e1e390ace85bb41a660875133687904151a27510f614c75e3e92334d0b94834ec18b61ddb1db34eb5e3e921f9d1eab857743fba083f047982eb4570230d91c748256c2f2a163b06a485da466ae26990b944cd5e3e9209a9147d4f55e3e9228570617823cc175a2b81186c8e3a412b617950f2d858ec1a923e1d0bb48776c3fb60c5b05ad834ec3e8e2dcc942bc30043e923197160085c9c114e0aa7062d8256c3eb61ddb0f2d822ec1a620b3119668764476013197958b8764416621ddb05ed87f6c18b6165b05ad821ec2e4e1e7b0be38781c3e8e1795178b827b43d5a0b9c978bc2e4c6fce0bd30f1c8d732562f0c010fa482e4c43ce2be7069882cc4659a1791160b82f4c4c2e179514e38301a4c2f1f4905c9823a410e6172911bd834ea582f1f490b9382a9c18b61f5b0603822ec2f2a08e90b944df9e172622871c308831a57cf1f4905c98776c3fb60c5b05ad834ec2e4e1e071b9e85ca243cf1f490fce82e4c13860ad3063a8eca476ce1ddb062d834ec3e0e16870fe385ca410ea23dd048e82344151a37dd04464ed9e18020d3119668ffc246cf1f4915c08e3a46b5a095b0b948cd342c760d3b06a48b99e18b61ddb1f0e4999e2d2a0b1512d385d3c2bee0c2f041f87e942f4a1f4905c98d69c16621ddb062d834ec2e4e172905e9834747e0e08d11036889b26b4f179110134969e2d5a2b811ea38e40c12b6083b0b1d8761c2c8e3f271e53835dc149a23269e53c30043e9238e91513856a4170216cf0ad2827c27e4f0c0106c082fdc2f6e17a50ad2827c471d12327860082e4c544e1fb70fd285e9417a6396105f1828741a6232cd041682e843c812a278fa48e3a41a9215a91f0e8d09e17261fdb1cb082d6c166627909013c7d2417262a7b18fd82f4c3c3a159d05f68791c128e0c5b0b2d834ec17b6370094e3c316c10b60d3b1d804fb1e19e21dad1c744db1e10aa0c550ada4eb1e13361d9b0579857cc3d5609f31f6882ed2498f3e51060d4e31e440e1fc29463c25cc79da08229063c8f742f2a35250f0382d4416b636fa95a3c351c45022b0691a3c5d8c2d253d478b9382a9c18b61f5b0eed8351c1176218090a3c2bcc2be616eb0b0d8208c3f86178318464c91e3e920b9315c08c3644b0e095b05e98796c11ca2b070bca82e743b3a1fa9068e8e5842e5227dd069d8319418b617fa92c3cae0412b61e5b158382e74420e0ced069d8273c18b61ddb18814ca1e55d617969143c5c9c114e0aa7062d8256c3eb61ddb0f2d822ec7a393f078668834c43bb60c5b0b938e41a560f0d470fa38316c16b60d3b0fed8f4724a0f0d4705ce4e41e17260bd30b618beea420f1f4905c9827b4166623dd0b944e81e3c3a16c305464c81e10ca23bc9103c5e743b2637fb06698266c3b360af30af98226c13d635ed04494dfee2f3a1d9305a1822cc15ba297b04494f7ee589a0c59061c4d7ee10b2168092fdc2e743b3a0ced18704c7ee3e8e2afb05ad85d446df71fdb069849bee183a0cad0ece4abee1a8e1f47062d82d6c3fb60d3105988234461d128fb8ed48d074166120fb8fa485dc42e520d3b062d8bee456f70d47111e4cdee11c60cd291bdc316c3c8e0d4716744d5ee198e0c5b04e34e5ee198a089294bdc89442dd5317b86008e3a45702095b11c087a042f823668953dc7d242e4e08a705538316c12b61f5b0eed8796c1176207b86988a0744e012fbb866882e4c1a620c1d0eed87f6c18b60b5b0b4385c9c2b4e1f470b468b00417a61d9d0f668239418e526bb8ba48764c3ffe0a250564857242fd22b8c9a5dc5d243b2616250bbc4a2ee2e920a691ad8482ee2f3a158b191885fcc3cfa1e9b04494acee1aea097504a648cee2f3a1d93054587a2c2b160af30af985fcc2dd6161b0f4d8d50c1125263b840085e743b262fb31a0d821542caa15e704eb85b7c1a020a5d06ae8ab6c2c2a3fd10ec582e2c3f160af30f7985fcc1836089b0fa58206c17360c9304498336419c60cd30fe98fcf446792adb8ec98e56c6506167916ad82a8c46b62b5b1fad8334c4696159a9fadc764c15660cd90449889442e952b5b868a8956c2e55235b8afc8b06c66912d5b86498226c4ab70af314e54e56e2cf2215b1e4d8324a42b717490ec98886c6c86249b1e4d8224c190a0a8518cd8334c1336159b057987bcc1516092b0b958306c10360b89068a832a4134a0a4311554f66e587a0bdb10288596c3dda0b91112e4c66e3b261fd30619834542e5608ab0579877cc3fd61e1b11554f26e2d361df30b658f06a493717490ec985e4c3cca0ce304498226c19360a9b0b4d82bcc3de615f30ef98762c2c56) (ReplayFast.packedGroup 6 0x68a0ac50cc7ec173968a18bce82b742dd60af3044d9cf0281430b830f9e8334c11664f218b898226cae430af306798b1328e43179d2f8096884b8425521056e85bac15e60c1b068d8226c3f8645010b6288cf2aa43179d0ec998484d0021fc305da8286c2c360b7d2600584862f3a1d9304be879f416860bb50669876ac3fa61df30b4d85c4ab443099b0ecd82bcc2be61eab060d827acf843359f0fe1570862f3a1d93281082ed43d561dab340082bcc3be616eb0b4d97b0415b95021840085e74af820a3504be9a004dc8232250bda55f062f3a0add0b7582bcc1836089b0fe19cf06c78253c1ba808764ac78316c5110350f062f3a58c104118306c2c360af30af98762c2dd615ab162685ed4c382798121c08a942c38330a910cf897b2fd8356c123c057b0616861e7d06698328c2e2556c1840085e743e6a0b210b408350416827cc1056e820d43f6a0af4be60c5a8c13795cc18ba7876fcce820cd5206085ed42f062c4d2c60c33cc13e648c18579857cc1836208d0411503063d5615ab0579857cc1336161b163c8cd02ce83179d3d209b50415ba16eb0ef582bcc2fe61eab05f98b134ba8317550bda5b5061002179d3b20825f4146a6801060e9b9042d020ad50bda8fb442bee1ead3f20c7e3463f61d9cb720c33cca20209f2bb20c210c2eaa15b511ef9a002f483179d22208b1e413361d9b0579857cc3d560c1b04f9827ac2f860add04be99106589a0bb4a220c5e7410460c1b050d8586c15e61ef30af9833cc2f5616eb0635856ac15ba43813dc091e062eaa15b4bdc0c20043e6a0a35041a85a043f6a0d41057a50e061002302914c4828d464494d818b2687b444ffe50812c009e6062f3a097304118c0a453120c1b050d8586c15e61ef30af9833cc2c160c8b0ec58292c15d616eb062582c6c153642810faa82b72850308010bce828d416fa168104498e5ec198216c1060a87b9417ca1ec50fa28f0faa1035e012c00825cc8e025f018bce82e0c117a1f3d0bda8c37cd00147018bce8764c15ba16eb04f582bcc2be60c1b068d8226c3b361fc322809d4062f26233d0fa28877a8a031d9306698881c11660cc50bd185c4aa2030af30af98306c3b363ffeaf00c5e743b26085d2d0082d0c12fa0bb51a6487aaab403179d0ec99a004176a0b7d2c00825cc3f860a1b0b0d930063de615f3058d82a6c2e26397b1eaf560062e9e2ffeb400c7aac2b560af30af98266c2c363fff963c87f0a5fff1f8d18fd89bea4fff263f13df85d3c3bfe17ff14ff8b1e43b3615f304f98c9fa53ff367f1a7f899fc10453eff84008764c106a15b50ba085a043c420d210b06832cc11f934ff96bf8bdfc3f860c1b0579833cc7da2325e97bfc5e743b26097d05a1826bc19a6379f1d638b9fa5aff179d0bc18290c15ba1deb0bf982fcc7da22fbe973fc76b42bed367f8be98defa4cff0c1b0579833cc64ff3ed10afb876b43f1a347f9cc08e3a412b617710f2d858ec7c06330e97dfc7e3448dd37bf99cf826ba4f7f097311df895c4589933bf9c588e31a477f179d0ec98d4fc7e7e17931f5f8a6fe15ba2207101e85baa7d7f08010bce89c24417e1f3d06498226c2d36349f0579877cc15561dab0ada82c843c6920bf95988b1327e7f179d0ec98334c467a0af30b758f7cc15ba0c931b288ed026a7f179d04cd8766c15e615f3060d8226c13d626310411498fe158a16c51caf4a8fe19da28c4991fce6045fc20d489e1fc5d242f3a1d930fff82174106a0b7d040485c4c3ca217a3041985e4c3d521fed15cf48f7e2f3a1d9304be82d0c2b6a2fc506694a77e15ba2e510f554877e2f3a1d931a6f82b743dd609eb0f79857cc3e361d9b0af188d7a69bf179d05c187cf448921712986fc764c3d561dab0579877cc1336169b0669822cc2e25235f90e885c4a7abf1fd30bd14b57e2f3a085d0f1a4957e4a720d309cafc5d3c3bfe17ff0afb876b43f1a317b1f638307c1a8a176e992fc290c3f1a2ace9e2fc5d0c3e86239e9a2fc20043f860c1b0579833cc2cd616810f10830326f3f1f8d1f838c7ec44792b9f86b4828a2673f1f8d1f8348e7e5a3e0cd29ecfc2b142d8a15f69acfc5e742f6a3a2505da4a67e15ba319f85a18334a433f08010bce85ed4176a3141066082b743ba2097d05858f6243f85349f844d82a6c15e615f30b758266c2c363fef0fe14dc7e18020d3b0b9d8316c12b60c3b0f2d8f5025a3f179d04cd8766c15e615f3060d827ac43c13e1f8fa28224a5c3f0c010fce8270c3c820b3d0fbc87c0c483e0ae50f6c85912483f16d90530856e43ff9301f856e82d0c3f853fef8bce8764c3e86174306698ed0415b933ef8fac82b7247df1f49147785ca41a7608bb062d87d6c1a8e0aa705ce89bbc3b3936ef9c3c8351a4ddf3a8f05c94ebbe73420ced05e94cbbe4d322a1c9177c218419193cef8fce89dbc172534ef8fa48789c56de2ae09477c30043cb6163b06a482d241812254093b7c248c1a46169295b7c7d241a4e0b2704ad87d6c2e8e093b0ece87da41a91316f85c98778c3b6615d9043c4d9be583a0cd29337cf2b41a913a6f942082d2254df1f4904d485ea416920b9d1ed0858ea48df2acf0aca85c54192a37af0eff87f142ded37af85c98f8bc2e9e15f70617820fc2ffe0bc511978aabc3b220b310eed87f6c18b60b5b0b9387d1c3d5a3fce9557cd2bc14923b291db38dbc441e134af8fa48e60412b61e5b041d858ec439e0c0106988cb343c8209f105d087922465f1dad1cc08256c3cb6292f1f018ed9a525f1d910bb882bb46be13e2f8fe2827dc3f6e0d770bdb8f73c3b220b310eed87f6c18b60b5b0b9387d1c172616ad1fe7c9de417392fcf8fce82e4c17a61e1d12418330c2d8623209ee7c5ab46b9d2dcf843a822326b9f1f491cc08256c3cb63b6710e7c776c3fb60c5b05ad834ec3e8e313c9567c7e741726374f16278248c1a4609f70bff823cc175a39810b498256c1a4d374f8fa487e74147a163d0eff85bdc11e60bad1cc08256c3cb6163b06a482d247c3a33570eed87f6c18b6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173eb0c4d7224dd121fff0f5682efadd131fff0f5699a24ad1309ad0b7f59a262f3a1fff2488879f416fa68010556878fc8f020abea144c7ffc3d5a17beae44c7d2417261fff2f0485eb42cda1e6d0f0b8763c2f7e16d336b8826741a8e0b470ba38316c2cb6095b042d8209c2c760d2705a483524e6120d090af75cc2610020c010bce87e748be2177f3ae885a4c2cfa16dd0b1f82b7489e216eb0f2082d1415e61621046587aacc5e21680af04c30043f3a7c090f4c856642cce158f36b8948242c1e45f13f788323aa4130d093104c35246e521644be04c7d243b260b930fff967c4bea20bbf0b7f917c43bde0d0906a4830ec2c760c5b04ad834ec3d7608fb0afd85c9c2c0e491104718334c2fa60bd30bb2829142f2a1f790ed285ca43e3a08d11410537c616fe63910f9f557c614121e0928b8517c63e8a7470bcf8c34241a9159f1868992bc4e9e26a710b3e9fdc4b1e27970bf78c5e74d4e21e7d05be9a004c88156f185c98581c2e8e08a70bca8818413394af18b9d8256cc9e275d0b178c20042dc217b50f60830e2d9e31fe70f7088282e9e30b492c78993c62cfa6a70a278c23c43ee21762ac78c7e741876093b062d87d6c198e0b2722e85fdc63f3a085b0bad8316c3eb61e270b63917428ee3179d0ec982b742dd61eeb057987bcc18361f1b0fe1822cc13c56d718bce82fccdc8217f30f3e8fc928ae30b493cb8da5c41a9159718504969c2d2e30c010fa4824248ce15171ad3887902c2e3179d04cd8766c15e615f3060d827ac6bda1fc2b338c5b8cd4e146718f2085824b4e30d710b945a9c62f3a1d93056e9f1c42dd608b3101e5f1c62f3a0add0f71881243dd574718ba485e743b260ce3057182b74dba216eb0f75877ac3f5a086d0636829b42c2e16c90ee48214c15e61ef30bf98302c2e1608cb0655821ac1ad60c1b068d8226c3c1616ab0f358206c17e61fc306499bac4836217a30538825342eaa0a3ea0d8c268cac617eb1bb5887d22bd630a5104615bac610020a0129585dac610b61e5b062d8256c1876173b3558c2d241a921771150e54ac610024131042c87b0415823df0b658c20042e92179d0ec9825143f8a15c505e2988c415ba16eb0f75877ac15e61ef30bf98302c11960cab04358306c11361e0b0b55879ac10361f1b05f987f0c11661ee336e88324c3f5a086d05368585c2d921dc90637827bc1346563105008216482633c811ac68b1342ca208c30b1a82032ac6308010b4085d642fb2083905cc8d634589a169117e9588c62f3a1e7d0bbe87f0c1836161b0579857cc19e6099b056582a6cc0621d97041c8b1343e7d60318ec982b8c11c60c9304f78bbc42b5d77d1840085d243ffe1f31045887f2418ae1637069b87cdc2d6e090128e885f5abba31dd937a85b74682a21d92a6e8cf6843b3975d18fce82b1c1a4e45d1859e8264c3b7a1692b4e8c2cf418b60cc6b8e8c3074d1a151d1aba8856dc11e652d0bf68c7d0c71915ed184a287f149da31797139285e22ada31fc50ee285e5c3eae27250fac820e4734a1788a968c5ab4bea162d18f31833c42d260b49059387d6c127574d185c287b942b0964d1851683524f1a30c47062d830ead1a339e30fa4830746a5209090b048a6742e515f51860e9f902dea317450b4253d463dca15e5194355d46bca26f110bce8764c15ba16eb04f582bcc2be61eab060d8346c11361d9b0fe19c844198a59510b89822cc719159518ec987f4c19a617a30fa18b0848f014151a4b085e4ca3215e518bce8208c1836161b0579857cc2dd61e8b054d82b74d8a2094504498324c677e0ae305518e3aad8a36f9116008229c12b658510bcb87b147c6158518b628224c192633bf057182a8c3eae0b570f568d202df2316c533c853e462e8e08a7151f82f4acf23179d0ec982174677e179304218a31c5ffe0836b1c8c5e74b52216e70acf8297c12e616c522c882174c32145918ec9925842f2651910bc189efce021519194df85e72c32316c519df8210c2f3a08230b0d857cc1536089305be89efc60515a91840085d242f3a6e110408830442c221f170f008765c12e67711042e9bc4410460a1b0b0d87bcc2be60c6b054d85b143b2633bf14508324ade2316c504218cefaee23179d34888208c1836161b0579857cc1556166b0b75856ac15360add0b628764c4e1249610449856d411660cb30506878d2d22317832488c5e7415ba16eb05798306c3f8616c539085b8468f4209df0aef85f7c107e09733c7091f84f022521116265c846467a2206a908c20042f3a16f305f98fdb43de617f3059085aac3bd62d5f056e5e046e0225a212f80970848e0170118bce8d09410462989060d82bcc3b1616eb25d082b7419aa7980a3f0c5e7410ba65e13af08d094b182082314c490e041836798105798762c974175e1ad1097084aa4165e1a7708b1342f3a1d930679827ccdc820af30af9879f41686089b0ecd88d7a9dc358c104118fb4418360a1b0b0d835dc15e61ef30af987e342f5616eb063582fac2b567ec106af89efc7d8e0cc50fd75e38610021d931a4f915842e86083534009b9043f860bb50ada8306c143652a121d085d0415e61ef30b40859ac2fd6099b0bcd834847dfe08fd13df829d419a60b1305f2858ca8ac376612a5087d0ce2c22c4ca4b0cd4fc7e7d71618ec9833cc13e658c10579857cca7824e618ecd8334aecc368610fa196984a4c244612c60569862f3a302905da97c0453bd52618400830d43fea168122308d09453120ad5066082744f301446190ef968843e8a3f3eb430c20042f3a6801372087f0c2f6a0bb5060d830d415e616810b7585b5415b947a1b8d08220c189e1eff36d052e86100230a912f6833043ba143a18400856d42e82345eb6d0c7e3463f60caf1f83833441a621ddb062d834ec420e26f0b8d0d3604b982097321e091c84ad421d9b0af9827cc589956a1ba5085e743b2654a10f3e82d0c19a61fd3279054a86100208350ba19a0042b6a17410b3a8d17ae94364a12a50db904589964a18bce8764c8142) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb930fff87bf419fa1e3f0462901e418b61dbb0b3d8789c1ab216930f91878cc3d720bcf0f9282e64100a0c2b051582bcc3de60cf306658b13418714079860082e4c10b616db043d835ec11f61ffb0f2087de48b720a610b18957a417b617db0b1c8596c12b60bbb0f3d886841ab21e330f5c516e618020b5105d09882415c949b98ec9827ccdc8215f30fa193982fd731f9d059e87e8ca57232210b998ab142d4e1ea7062d8596c1a760a3b3cb854ae618021e2705938316c3eb6085b049d8de02e9734b592a5cc300417260bd30b938229c18b6095b061d8796c6f0160b98fff82d2418760a3b0b1d824ec18b6165b04ad87d6c10b608fb0ffd8561c188e0cc70b938236c157616fb0bed82c9cca721d8d0f1f594e617261fff381c859bc96b20bd30fff904e41aca08aea09cc30043e921f9d05c982b94f87217a9049985a4c2b260afd059e82ef42f7a0a210f2082b442c617c39843482c443ffe1d9105e787c9417320a43121e822e414722df10ee55c0e63f3a0b932dec8318c2cc61e6305e982cf4149a08730bd98264cf7b316fd0be656f661a0a2079047c52f6695320b49061d828ec2c760c5b0b2d8256c11f61727055d879ec2df61ea70bed8581c2f2a56d90b6282d3ca4b141d985218208c59921f38b76cc290c104670590b7a55b661002179d216c87c6411321e0f0f4787e3c2c9e38dd05a750b663ffe52592cac87dfc19fe0a9f066f82efc2cf268d90f4699a62d1b3179d05c987ffcaf32166f25ac82f4c2fa663e9042e89c2492c27b5929ac822baf6b308691ade82c4492b14b598fff82394115d535985c9823941aca0bd3047c824cc1a094d598fce82e4c138616b9065c834cc559959598fc6967a2d2b37c2104115256615e617ab040085d243ffe178304119a164143616110fda87bcc693e0c6b06758324c3dea16a30fb6549663ffe15b7062f82ffc2dfe1fdf2cf487a349be20b93053c826bca0b20c2eb42cc208c15ea705993448286aa0b308e50ec88b41280b3179d0ec985bac13361f9b1ed882b72af330b930fff87dfc19fe0d37054f8337c177e7999053c822bc179e08e50ec8858c417a6086904dc834cc2d717999a74c82a6c2be6161b041185e0c17261fff31f485f4c70c208aea74cc324c11261ea3303459a6616620d310ba88c3a2b5331f910af6821a2953317490bce87ffc3b620b710bb89b0643efe0cff058b834dc171e0a9f066f82efc2dfe166f055f8331413460c93044d8326c15360af30f79857cc3b1617cb0b15825ac2dd6099b0fcd828ac16d61f2b0b0d828a4e4325a19056e859e49232451986528dac41aea097505a6524662e92179d0ec985fe4517617790b3282b8c1a2a1d850b34835f4178609b31c64568663ffe1e3f066a97062e43362190b3c8cd02c4331679160e98fa2f8330b75041157066189a0d4cb60cc7e3466ad4c198fe1921a478920c1ab20ccf17c3b2544198fa4856a42f4a0b490b1c830ec18b6087ab00cc2e4c1a7608bb062d87d6c1a8e0aa70ece82e743c3a2560bdf4c2a6c10862e8cb5f4c2e4c2e8e08a712d082672c7d333bf36e850fa6172662693db4925a412661692baf4c5c0c132555e98600878243f4217b90572567a6e3d20b92b4f4c2d24770a0d04b8f4c30ec2c7632c1062d8256c10e61727126e53ba63e920b490ed482e741a8e0c5b069d915c2d5d31f490b038241c12b61f5b0b1d8231c74dd5ce98fa4856a43f5222ccba74c7d24bed2095b2b78876a415da0b49051d824ec2cb61f5b041382c9c468d5f698b1d8309c1a4e0b49315485a4aced3397b1f0f856baf6d31f492eb48256c2c760d490bb487da42f2a26ad04ce575a63e9216070ba385e5415d2099cb2b4c796c2c760d491df6828242b5d49698fa48fe8494d2095b0b1d8a3bc1a9217690bca8281c120e165b0fad8251c118e0bed04ce529a61726160704538dcf2c4d31f49069382c9c12b61f5b0b03824ec4cdd54698fa49d744b1e2095b05a4876a4ade148698fe1826cc48f20c1ab034c7e7417261fff0fb19b2c4c2e26c29061e858f42d0615830ae9821fc11fe42a90bf7917c4d95143a98fa48352418760c5b069d8561c188e1729052685874105959a9860087d24180e0a070b038316c2cb6095b042d834ec104e163b069382d241a9216932278879041812172905b898aa62ee21762a154c7ab4f6520d133654c7e346e9d4ca986a4830ec18b608fb0afd8b922f1531f491a408769412b6173b0b94828241a920c3b049d8316c3eb615fb059382914180a1692bd94c77fc96526391069f52ca62f3a1d93044a85a5492221e7d0bbe8238c3f860cd30b0d834242be60d49056582a6c18760a3b062d8596c11f615fb0f3d85bec148a1f793e1487f3c188616c514638324c3d7e1f23067882c143b3217d8be14c2ae43b32381cb614c7ffc809208950b4a9b124979217ad0ac782efc660208f30b938229c154e0b7f062d8256c3eb645f1061d822ec13de1ead05a490b241a914bc98fa482e4c3ffe6d7124e4879b412da17bf2144823cc2efe45f10af783424b3930d493c68820b293930c010fce87ffcd5921e990acc85e3c11e62c010ba787c9c8be2165b0b07877ec18896ac9b3249f324e5937149160054b2677da0b710b9450b26ac921f48be64c7ffcf29216ff22f8877bc92220c010fce8764c1726167d04718334c1a1217d306a4830ec14760c5b0b2d8216c11f615fb0ac38311c198e17270b7d829143c8a0b3d05e987de42b66082d05168293418c20b6306788bd12f2930b930bb9835cc17a671498b938229c154e0c5b04ad87d6c18761e5b045d915c2ac93597111c0599263ffe5a490f5695a22b493179d2488879f416fa68010f5687ffc162e64410f1f5b1263f3a0b930fff85c8c15fe08f30bff917c4103e1ead3824c34241a9237290522501263f3a0b930fff98624127a0b230f69879fc15fe71893ac48f3bc2ffe45f1040f834241a920c3b062d8311c183a082cbac4c789c164e0c5b0fad8216c1a76093b22b8526262b4a0904b8c4c2eb4c722) (ReplayFast.packedGroup 6 0x1e0d3d6ac5ba450426cd4b56acd6b455c14ad58fe18b22480b152d58fa4828241aca31f0be6acec7419955cd58fac9d342d9ab0b650489533563e2241d8ba6ac7d242c521f2923ca825cc142a1e153faa97552e1ab1f490ad487ea417525b54bfaac7e34cf295f558bfc830ac14560af30f79833cc2dd60ccb2b2a56d5616920a3b0b1d8596c12b60abb0ba38ae7410d15d558fff87dfc19fe0b17069b82e3c153e0cdf05df85bfc58f2099b0ecd82bcc2be608cb04f9827acb8aa46550b375595610024a550bce519561002179d0fff878fc94ab3dfb162682b7410720c39046c8d7eab8ab0b710ed282d2418760a3b0b1d824ec18b6165b04ad87d6c11f6158706238331c2e4e16fb0b0382c9ce0721794abcac318c17a56795ae7495be28f2b1f4905c995a54162a15a904329106416920c3b0b1d8316c12b617bb06bd85c9c2e8e0bd315ce87ffc163a08af0b618920c3f720bb905098584c15a215d8a74ac29f4ed2b0bbd0ac955a56ff0a4aa5060087ffca00a7149370a8242478ba17953a4a85bfcbe2a1e413f5898692e92b709506b882d242c76095b0ba382e4cbfca4b14b84ac2e4c90ca52e505e9827b4d5c95f158fff835c41692163b04ad85f6c115e1e910668858c2d62b163b05a452c56ba2a08e52432835c41692595928b25745617261fff05e994b941ae20b49051d858ec2cb6095b055d85d1cae0a16ff0f1f9fb943c5a0abeb70ac2e4c1a920c3b051d858ec18b6165b04ad8216c2db61ffb0ac38311c144e0abb0fc387a9c2fb616070ba385e549fca7fe531c282e4c15a608732b78820b415da0a4cbff2c2e4cbfcb17b331c25bf9698321d92a7f2c30043f3a0b930fff85bfc3c7e1e2d055f85dc4f3ca17b305e9877b410d24965059e8784c17fa0ae50f4895b943c8179e585c99fb9410e64865051687a442c621e0d05985fb9617260bd32972877b43d220868ab72c7e741aca0ad1048985ff414c16ae58600824243b9a6f04a972c30041726616506a4830ec1476163b0f1d8316c2cb6095b05ad8216c2db608fb0afd87fec3d8e1727055d82c1c3f0e1ea70ba38771c3c820bd32b8287ffc2dfe1f9d0fff95c143c7e1e2d055f85dc43bda4965043482cf42e6a0b9105ea85b341ac62e1ea4b2c8d4412c616cca8b2c7ffc115d6165860087d243ffe09090f208216cfd620c5b061d8351c16921da914629469294cb179d0ec98288c2c461f12a132c2dfc117e1e2d051f5b19617fe09bf0f1682cfaa8cb0c5f0b8f878b41a3d78658aff824fc3c5a16bea432c2e4c2f667fa4a832c3004180e30410b035fe9618020b9331d2835241876163b062d8256c10b60c470b03879042f2a08731d4458e9618021f490fff824243c82085b3f588316cfd4a0c3b06a38573416921da904ce946962dfe61a5855f878b43c7d7ea5860082e4cd44a0c5b061d8301c1a9217950484821cc964a1e40a552c30043f3a0b930fff9be143efe0cff058b834dc171e0a9f066f82efc2cf26b452ae294014a5726d25056982f8c132616930ede82cf4b35216fd0bca821cc964a1e41048499342964b0a5b06ad9fac42cb60b5b052382e1c71896d258fce952e4bb8a09930b49876f4167a1f490fce82e4cbe0a09933c42878cc18c61efd0b7e833f4d44a0c5b0eed830ec16925c2512fa5a8961802085b0ac38311c3c820a4d0484830b2b84b0c010fa482d241a9209a90484834243c82085b052d8796c1ab60c5b0b2d8256c16b61dbb0b3d8301c16f608070523831ec170e0d590bca829343d720ae50be6858e4121a17b8aee2c7e743fc60b3d0fd19cfe2ab8b0c010fa4876a42f520b49061d828ec2c76093b062d8596c12b61f5b042d823ec2b0e0c47066385c9c3cf616fb0b0382c9c3c8217950b1087e7417261fff048493d1417a60933069995014b7b21593059e859bc2f7a08c50f1f87ae43b1a0bcf05219d1129e8b1f9d05c985ecc10e658f104c985bf414596b458fce82e4c1ae20b49061d828ec2c76093b062d8596c12b61f5b0ac38311c198e1727046d82aec2c0e0b270bca87a4410d24a45049982f4c2f6608732c788264c2dfa17cd0ba682932948b1f9d0ac997c14167a17bd1bfc5f116d3a20c3aae22cd8342f396c458514931162cca0984ba22c2004104658c10b0d8b1342d0215f30bcc8d122e08b08011ac685a0410b20c38bfc2d2f64b5f26f85aac2835c41692163b04ad8581cb2b21794adc2c5d243b261fad05369bb642b9d6385ab8282f4a870b1fa3191085ccabb0b1f9d04098264c3dfa1644aac2c7d24172656f933fc9921415a665f90ef1966a4e9d2179505b885d9411ca0b49061d828ec2c760c5b0b2d8256c10f608fb05dd879ec2df617c72b78878e411f217a90f769356467a96485a40296214c20978858431952e2b10b0b933f8288e0412b608a705e9827b44f897f05a98299c12be0b26a10fce5bc163c82099d3b82cb88410b5570584f68a312ce0b0c010ff182424e9d21e4104f68971410b5530585c982dc416920c3b051d8316c2cb608fb0b9385bec11f20bd3063183412d20b08010bce8316410b22a40b082c300417260d49061d858ec18b6095b042d85b6c3ff617270b0385d1c3c820bd30bca827b4133a0b3504868298472d216d90572550163fc658050b498218c149958058ff185cd4185948058fce82cf4a00b0cc7056385b1c18b6095b0fad830ec2e76175b22b859fe63f3a16dd32fc952e43f4609ed39fcd4ae464421733156285a9c3d4e0c5b0b2d834ec14764570b2fcc7d2417260ad32a3485ecc176617950b038241c12b61f5b0b1d8231c16921da904ce55be6d5d23fcd0bca967a49dd15af98fff87dfc162e0d3705c782a7c19be1679347c85e54180e1607062d8256c10b60d3b0b1d915c2d1f31f490fff982e43b620d7105b8876a41352166f29bc8331c158e16c7062d8256c3eb60c3b0b9d85d6cf2e153798fce82e4ce9720ad33f5c85b743fc6457904c985bf49cf1457986008789c1a4e0b27062d8256c3eb6085b0bed824ec3c8222910b18539e63f3a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf30f798232c3e961e2b2cb68336483da61ed8b30820e283db0c1d1f0a9f902bddb179d060d8286c2c360af30f79857cc2c5616eb058d87a2c159615ab054d82b742cfa0b432cb687d5ccada17973bb694cb41726736d0adb8304ceba2095b0ba38229c17a65f6d951f820dc125a17d6bbb6c59842f1215890af29bf942fda536d0adb9cdb6165a17d6a9b6c304ceba2095b0add906b4d7ea0b650b8487f442dd1656d84449a5b4b79a532cacb6c79941309696d8fab956b416ae446d0b3083424c4da15b729d6820dca4da095b067d82fec3ef2083905ac8255c1aca0844a936d3e441725626d86099d74412b60c3905cc8255c3cae0d650f3c88af288db1f9d05c983424e292500506a482f4c167a0c3b051d858ec18b6165b04ad834ec3f0e1ea70ba398eb4106e53ad30d6856daa75b09a30f8958eb63e920ced04ce858742e521771386a92592ab5b0cf92c56856dc8d5a348104ad85cecde5a0d4930d6c304cb1e141ad8fa482e4c2e761747045385ca47552099cb356c316c3c4d46ad860087d241a120c132c789fdc4eba2094904ad82dc43ee2173b0add85ca43c820b650b0e87a842dd158ad8f8985e8c3c5a17d6b856c306c2c360af30af98f7cc15361f12b796c7d2414121e090b949d3543b4a1f151fe256cb62f3a732d0efc52cb62cf2532cb996c5af42ff1532dbe9685f5c865b27253a965f4b6e5924d2d37e699f329a5b173d2b165d4b62f2e792d349682854d2e9792d8ec4830542f11692d854587a2c13160af30af9877cc2dd6161b0ed59a5629c5b1f493d5a82e4aac5b43b537e687e34c79a0ac5046282d142d8a179705ab87d5c2b6e5fcd3816820dc2fae0cd534da82dac3de60a1b19a05a0b618b615fb0f225c0b63f3a0cf1316882d2410267c44afe6c5984ef996fcd850a87e34c79977cd8beb95f363eaa2588b3e6db3d42fad47cd8b94830243c815bcd8bce8598410721f7d05da85f5ac79b179d2c06820dccd1a0b1923068256c3cb6163b06939db3412e62c7934ba856dc3b361fc50af99a43413d6166131c682b72ed9b179d34a69c33415ba16eb04f582bcc2be60a8b044d8766cd19a1fc505e2857142b6e0b570fab8224c19260aa306718fd02d19b17972b4685e22e19b574d0adb85f143f8a0b57062c85f5c4e4a34092f6855d36b69a0bc505ab9ed3618b23b32ada6c5e742f2e263b0b5e8316419260b57044d87a6c138a0af30bf987d5c2c56158b27a8977442f11694d8bce9b1342b6e4a4d0bcb95a342f120a8b04c58562c15e61df30bf985bac2d961e9b19f882b72949b17d73126859849069624d8ec69b7444e125f0114c45b1362f3a1d9332c685f5cd21a16610ec698e3415ba16eb0f75827ac15e61ef30af98232c18361f4b0f158766c107208230fe18210c7e8208b30f598261419b1638d8b9e886843e461e6305ab831643ff27cd5061c596362f3a17972b4685e241516098b0579877cc2dd616cb056e830e42e7a0c59151088682ad1b27250beb59a362cfa648d0f7483464132a2ec134ba8ca1c2e760a8b105d8256c15e615b73ae8858acfde9648dae069183412b61e5b0b1d8349cf61a17d72b68856dc4176770d0fab857149da1770d8fac82b8ce9a23c5104495ec36821a750d0adb85f5c2f3a48350b30876347aba083906be87df4fa69750d8beb927d415e608cb060d9c434d21b0b490bb888fbae21b179d0b3087634d3e9410d8bcb85f5c4e4a17890545882ec15e649f50adb518363e920b930b9d85d1c114e39a10ece833b415da6ab4be06c34742e515c0d84b98b1e4d2ea15b70acd87f143de61e2b35fa560362f3a6c75058c9b5d4e7ea0973163c856dc2b361d9b0fe287bcc2be61e2b04f582b742cfa6bf58fa4987d4172573f58bce973d42cc25775357a859f42fae1d8d277a856dc93ea0af304658306cd3eb370d041c527d63e920b930b15987d6fdea75753ae85fbd63ec60c132e6a87d5a9deb179d0ec998fa47aba1793041c8f3b46e196af58bce82b742dd60af30f5585f5cf9eb1d8d2ea0573d699ea71d0b67acf854a3a14cf58bce87a543f8a0bc53be8856dc16ae09a306498226c19360af30f7985bac14560b6b056e914642ff157758bce87f14178a15c50adb82d5c3eae09a31f718324c1072089b0fac8f942daeb179714b59c5d2eaeb095b0b9d85d1c114e39a111c587672d2eb09152c3a8b1e2e2eb179d0bc482a2c2d161e8b04c582bcc3de615f30ef985bac13360b6b0b0d85b2c15ba2c79041c835f417862b3b0fe1571d6182675d0b63ac5cf416321ed5243a8245458f24ab52c3ac266c4fe23286a43adf6d42b6e6fb50b3085f5c4e4a1fc538e85bed62f3a6db50bc485e5c3f8a6cb505b587bcc19960a1b061c832f4104643b58ec685f5afb6b16a3325a8324adb6b179d0b458262c3de61df305b585b2c47e20d4cb4dac84a42b6e1dc5365a546d63e920b93066382b1c18b6095b06a385cec114e39a10ece9ead63dda16ed355ac96842e514ab584b98b1e42b6e099b0fe282bcc1ad66cb584a6835341ada1f231430592d664a22128a25ac310c3e7178b58bac85a02b16b1d930fa98234c3e2e173712948d7147fa17f358f768ed12be6b0859062c93cd62d0208d9056e55cd610020d61067085a02f66b0b3d0fd182f4ad66b1749068f85f5c147e1fe7051450cd61a061fdebe9ada00417695d358fa48838412b6163b06a49a4d42c121f49300c85ca2d26b17951ad68acf2e26b1f490bb4984d62e522e67069d5f8d63e927435311a85ca41a76173b062d8256c3bb60c3b0f2d82d241a921f8d1f0e588d62c12161d06a48d4a418760c5b32ea5d0d63e9278351b8f85ca2886b28510b0d5e0d651de095b0fc688382906b3d4106005c0d61002179d0ec98215418aa0a1f05af85b7c2cbe15b5340087aac2b561dab0579857cc3be6099b0b0d85a6c4cb97dd584a5822ac4d756dd5b5f482e94f6d175d58fc69c742abab173d059e597563e920d3b0f5d85ca43f3a16090b0e8352487520c3b062d8561c188e0a27052687f3417fa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f12ab11c5e741836161b0579857cc2dd60acb0ad582b7410721f7d05da82cb410ce41033f8e5d08e12724ac326e1822543b2a2c010f938329c2cb60b5b05bd829ec2c725bc30b0d857cc159608390bb382d6419a21db8ade1c5e743f864a7d06a182b742ece16eb05dc82bcc16b23908a6e1c5e743b2648c338e19170e10461fc3253e8310c2d6632ecb8e1c5e743ffe0c1b0b0d82bcc2be6166b057585bac15960add041c87df41afa0c0d040e52b0e2f3a162d3c618306c2c360af30af985bac159615ab056e820e43efa0bb4bc61d29f4b1876dd10b568765a918753bd35a197d0c2dce08970f4b94d0abe876e8323a19f7f418461f9f04ff9160a8e870ad70f9b85adcc3056b438f0b858dc12fe7dfca9a1c20042e92179d0ec987ffc8b060b01040885844105216970f008332413924f83041187f0c94fa0c43056e85bac3dd609eb0af582bcc3de615f30ef98242c3c9608cb0b9587aac3e961e2b0b558766c10566cf1041c830e419a60cd905cc834e43e8608b30f5982de41a2a09850bf487a243c6a0bb4a7c1c5e743ffe0c1b050d8586c15e61ef30af985bac19d60acb0ad582b7410721f7d0eda9bb642eaa683d0b5287db28b071fff37419860ce3060cff3efe5c60efbfa09973e815860e3ffe1fa7069b82c64e3f96e83860087d242f3a1d930b9885ac43d6209b10b6b87adcbbfa08230fe1929f41886270d056e8355c2dd609eb0579857cc1196172b0bc58766c10720c3939fe8334c16b20b99069c8235c3d66175704e2835941a2a08450f748ff442bf61f97062d830ec12917d038bce8764c163271fd3efe8288c3c4617533dfe9fff410720c390bcc9f80aa207390338e89040e79ba0c00bf01c20042e920a4304118306c1436161b057987bcc2be60cf30ec58272c3e160bcb0f45856ac3ed60a9b0b4092994147208a1055082ed4aa3a3fd10ac4824b412e208a9055287ce2fffb0acb0af98dfa2dffb0bb50bda821243f1216c1065085a02f7fb0b990f92830e4f9aa0bf8b9fec200410720c390bac8b492fbfb3c192efec5e74183659bd1f285d7f6165a092d062f85c7cb8ea095b23065a7f63b8a17c50ad75c7f6100217490ec9822c4196217c9055b8240411921ec9347e85bac3dd609eb057987bcc2be608cb060d87d2c3c561d9b041c8208c3f864a7d0621833647e8208b32cb65a3f62f3a1d93056e929f418360a1b0b0d8786c15e61ef30af9877cc13960b2b04cd82f2c1636179b0565856ac129608ab051c820e418721f590fbe82e643eae0bb50eda82d5c138a5a7d0bc98310c2d4a44b504b2834543ffe4cd50baa85dd42fd21633059682e8ab4fb3f410f999187294fb179d0ec98208c3f860c4306be82d0c47896c7d8fce82cb4125a0bff04df971d4847a0c132f8287bf4e0fb1e63125e541f62e92179d0ec982b7416860d7d041c8232c15960af30af98266c3e560cd30612828941a2953bd8ba485e743b261fad05368585c146e167f0f2993af415ba3c192cdec20041836161b0579857cc19e60acb041c830e411b22d24a75ec20042f3a16eb0f75877ac15e61ef30bf98232c10d60c1b0f358206c17e60839061c87f0c1afa44bd325eda2f42d0144bd840085c8415422032b45ec20043d8208c1067a542f62f1a51b5389e502f63f061f991f7057cf6100216eb0ef582bcc2fe608cb0f5582fccb67b083905da92cf6c5e235a4b99ec7d243f1a633d8ece87874123a475d0b945b4f6183a1d9d06a385d1c18b6095b0b93964f61a4e693d84c9958f42b25713d9ca0918341a8e095b062d8349c2e4e09932d1e8564aac7b1f9d05c982f8c3fc67b34ad1ec7e7417260a63043182cf43bc60bd2a11ec7e74158e0d2704c98564c3fc628c0aa1ec2f8c10c60bd2a21ec20042eaa2e41067a5a0f6100217490f808204414221f170b4b8359c14861f390ee582f2c15e61ef30b758286c444a0822a5eec306c2c360af30af985bac15965654aeeec2bb410d16ddd841187f0c10866418aaeec8344514965ddb8ee85e543e920b93043287ea46b9171dd85c98301c120e0c5b0fad85c9c118e0bd304f682e72adbb7add0507835942fed7add840085e743e320899054c859e4b73962dd8b3c827843f866e41326e5b3762c2a3fd11ae287f0aa9bb08710b40593762c36655d3a4e5e37617260aed05ce8351c168e0c5b0b2d85c9c3d4e0bd304328218c870a21a0abaec3074126a17cca3aecd37417257b5d846582b2c2d960af30af9877cc2f96162b0f958262cb2da0d150ac482be416f1655d9714909728abb1d8b0bc582bcc2be608cb04f9827ac94b9615d8fa485cec2ef617290fb287d443f71765da0d687d944579665d867d87bec11f20904ad2ec8af43eca1728a52ec5e74ae6a525d841c8cfbc84bb0801041c8f8a4f1696c5d84008761411fa0ca10ff8591763e920b932fce85ca4cad2095b04539b75417a60b330b7690fa2bf3b0b93069d822ec18b61f5b0f1382a9caf2a1692adcec2d1465861d93046582b2c15e615f30b158586c687a1e84a6cec23cc5802176f0b938229c154e0c5b04ad87d6c18761e5b045d90676813a0b48bf4ec762c823a0af3060d8cd02ed3b0ba1117755a76123a08d11a948cb0418120b49060087e343b3a36490fa38790416b617c10fed878c2e93b179d060d8586c15e615f3067985bac15962c4d056e87d641071409da96487d22fe3b1f8d153d57c763e9228ef0bb885ca2ee3b0c1d38a48b0043f1a68d0bd8ec25e4da395b1d86b294b542f2a0d4917f08581ac63b460d04ad858ec1a4e690cb68ec7e3462f54d1d8f8c822642fb1551d8fff876d4176a17550f965647617261f8d18fd8a9ec418e256105ce504762f3a1d8b0bc582bcc2be60c1b04f58c07acc3b32810bca51876100217490bce8764c17260881064087cc411620cb105588315c2bae090121f687d8c156608b3065987f0c95aa161b0adb999c42be61f5723b882b2c2cfa177d2c789d74412b61747045382f4cc3da532d2fb69e7c42f2d43ed8bce97bb43f860b43056e85bac3dd6) (ReplayFast.packedGroup 6 0x5f0b84bc858bade175b0b0bda85d54a5a2171f208187e3464515b0b8bce87aac2b560bab0579857cc2fe60cf30b0d87b2cacaa08390ed7835f43eb2162f0be187dbc148608cf0ad28d40412b61e5b20818d202dc1708010ba485e743ffe085d0bc187d54fbe617b50f55826ac3b560bab057987bcc3be617f3067985d2c12d616eb04cd8282c3e160c6b05b5833ac13161ecb163c82b24acaa0839212e830e47c520cd90fcc85af4114216910fc487bd414e263f38626835343ed97df3840095f342f6a09150f55856ac15e615f3067987fac1a16161b0ee8857442f8617112f5885a02bde7179d315987aac428e15aaab79c792c2e5626baa379c7e3419a27772ad79c7ab496596af38eed85f6c18b6095b069d858eca7257cf38ed687a741a8e17470fa3953ce18b6095b05ad8216c2c761fdb188e523ce3f1a38e919ab8f80c1a6208d1107d57dce3f1a20c6b7b9c76b4a7254f7391648776aeee71f49042d8296c3cb60c5b0b2d8256c3bb61e870b9d8221c126208750ec88e81cb4b94d738fa482e4c2cda1e6d0f97826743f1a0cd112af525ce2e8e733cb8b9c30743f9951738fa482e4c3c4a09250bca579ce12f6615d0bd2876442d7156738fc482124100217490bd8821c44b614a7386768218c2d99527385f1828742f994273846a9f1ce15ba0a350b405b1ce3f3a0b93069182c8c2b7e0c1d0b568f2844df568738fa482e4c3c4a0925052f85e54183a16ad0fc68f0f29f670d4b04658306c3fb20823052185962b76708010ba487cc411620cb1055882404a3661796aed9c764c17261d8304218334c3e6622bd3b2e82f4c162a0a9d043185ccaa36756b30adb82eb49a5a6fcd34f19688410865a7cab59c25ccffc643e336e85eacecd5a15faad59d26e4170658c0a559d02cc589a1f55325958ace1002179d0bda82ed43eaa08d52e995d2ceb18208432c59592ce2f3a43e32f9e82b72b1671d9304f997114dc8215f305a1939828167179d0bda856d4589a5c4504be9b902ae67179d0ec987aac2b5668010579857cc2dd6099b0b0d90cce104617833619574ce186a4d32b699dd354fc694d33841a8a902ea6708010ba487ffc160217010f8087f8410220c11050885844105217a70b3385b9c3bce1e17058b8225c3d2e16010f0083324139216792c19548ce143a08e505f1831caf867179d0ec99b0cebc260adca619c5e743b26085d0f9e8230c11661f12ac19d464c2cc24393058c91f4c2c5a63930ecb825cc2d8a63e92e6985f4c673e1766a3e9da74c14e609730ecb87e344c2a2b8104ad8796c2c7665930fa487f9c13c271d304338776c544e74d5356a5a74e83a649d38eca9f64ae3a709e104338cc3c71d141d38fc69534c3fce09e104338985468fe2b813a6a8305c12b67e350f2d858ec544e1755187b9544cd0b15cd3b1f498d4c1ace1e790bb35534e2f3a09450f4a94d4c15ba16eb05798202c1956086b32c98765cdba247530f6885784b6a60d2d04ea51d4e3c5a2fff060b56d4e2ece2b4705ce835b419e95353aea99164ac6a716a5225a8310c4f395d5385c9822243f8a15c505e28765c19ce08e70fac82b8c98a63d47232982bcc1916162b0bf58266cf72617d305e987874fc8146538ec987ffc10d608eb060d8226c104667690f8994eb4156a1fd33fc95314e3b261fff2fc982bcc1956086b04758306c113608230f8994eb43fa63fd2bfc9c7db419e95f938645858ac2fd6099b3dc982a8cf7d21f12bdc9c764c19a61e6505a19b172e7271595396454e4ebe3a0b48b1c9c2eb48b2543938bc19764afb277f1d16005764ef3262c7904cd82bcc10d67192b2c9c7f148b273b8b04335e64e10460a1b0f79831ace32730a10ff35464e8526094505a285b14158a0ce70ecb8219c11e60d1905d687e344c2a7292b549c256c3cb64102b949ce40c1a124103191f50a4e2f3a7e130539825cc58f21d9704cd8766c15e615f306a58232c3d56086b060d827ac10720c3905ac82c64c2260add06be87df43eb217670be18339c12f20d650ee287e3419a21fe70eda82ed42c5a65132a89c290c1acd6513849c8596419f217552cb18305c2fc63dbd23065844e2f3a0cbd37095f84e8c261fe6af09c2d0c71916e138f5e82bd29c271fdb102882d6c3dda2790a309c5e74d7c6085d3809822f4197a0c39046582b2c3d960af30af985fcc155616eb04cd8586c17561fc30eda8ffbc3c69701384118286c3de60c6b18505ff8e2f3a67e304118a6242c361ebd162459f8e2f3a08bd065e8bdc42f696be3ba118359cadc6162d2c6190f8e2f3a4de304be835f478c14de38bce87f0cd002161b05da857cc3efa3050b4f1c5e7410463029060d8586c15e615f30b7582b2c15ba1f7d041c55b8e2f3a1d9333919ae8ce0c61fc334008306c1436161b0f0d82bcc3de615f30ef985f2c1656099b0f8582d2c14560c6b0565822ac10720c390bb382d643efa1f590b2c8de343b6a0bb51a5d8339c19f20b1906b287e3419a27c633b319658c3e660cd31d788259449420d150f26826242ce15963915e9647412b61e5b067d82fec82061f7904339d18c125a0c16bb31c764c10860cd30f9985d54457a0c1704ad8c8a419f60bfb0fbc9d18af8c71dc50ae28765c165a0866ba31c3004cbba591d04228f80c1342093104c887902e0c7179d0ec9835f416860839046582b2c15e615f304cd8586c6cdd47a3860e87f14820668d0b5d1c7d242f3a0add0b75827ac15e615f3046587aac18361d9b041c8208c3f86378d05ac8350c163262a30b8a85d9c3f1a0cd1043c835ec16f60c5b0b2d8776c1a8e0b3b0498876743b2229c0b951c2e74a5474e2d0ece58a8e3b2674a305da8210c19a61f4316105d28ede46092d060b831d42ece1f8d0668830744df60d47062d9028e3e0e1687043a82a32de4708670fc69dc74ae473903208159c8e2b2a1d9505ca8b00411e608a70ecb8256c3cb65623041187f0c8a466dd105968219c82067148a291c5e743b260d7d05a1879f4107208cb0b6582bcc3be6099b0b4d8334c3fa6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ababa3dc208ca8f7507b0ec9591ee43821d9ca23dc5a1c3d0e0c5b0b2d8351c3e4e36dca83dd5eec7991607b86bd82dec18b6165b06a382cec3e4e72a2abddc5e743f86082305a18e292b77716eb04f5877ac15e615f30bf982a2c2f160bf32b395b6ee3e920b93050e8587417a6172904318c81ab3770b930bb9835cc17a571bb85fa9faec190e22c916005faee173a272105fa5baee3cb6364904ad85cec114e4e2d1cd05eaee178a419cad5dc27e41a296abb8b9d85d1c114e52a31cd058aee2e4e0aa7062d87d6c1a8e08bb1ce45d2ee3f1a58a0aa5dcd854f67644bb84bb902ec3fbe433504b985b14fe76162d381a502ee175a7f3ba5d59d752be771d930b35879ac15e61ef3060d8566c82757b3b8b2f92cec16064fdaa59dc24b4fa76095ea99dc27841606318915465f4ee5ffe166105818aa34d0020d430fc6830744df60d47062d892a48145713b85c985d1c114e3deca09dc7f0cfda20822af1dc230c3f856e3b86a38316c3e0e168716e7598ee8eba20e0a31dcb88413397a3b8ba485f143b8a1fc50bd7833bc12ee08490fc485ec451e16c3b84ad930ee2e764972ba1dc25e43c5d543bab9a820e4b0760c38bc1dc2164f169583b840087e24109208a1056085a02c077179d052187e646d1a17c2b7edc290c3d9d4fdb840085e74c4b6166126ed828543c2a2c7904cd82bcc11961eab2eed8db1cb9d55ddb8400934742f394ddb840087d242f3a775b2e7585c643e320899064c8799c14ae090f0b878263c109e1e4f0b3c82784176e0b19246d8251417ca16c505a282314487a0b4f05078203c3bee244d047982eb4690215a53a6a8256c2e761607330e5236eb2b617d9068982b2c2be6161b04118290c489a2fbebbadc20042f3a1f95042a8315414aa0be70baf87b7c2b6a167904d5856acd0021ef30af98350c18d6161b04118290cb735595ba8ad973ac3fbe1679381a5456e1002179d0f8c82264169e32c30b3c9906aecb71fff069b82e3c19be2c4d0b3c9d2cad4b708010bce87c644f7a0b4eb12dc20042f3a1fff20cd87e5410aa0c55052a82f9c143e0b5f0baf8337c3dbe17b50f55826ac15e61ef304cd831ac58f2167918149a00414860d432dcdc2b3c125e1e79060e82c6449521f8d20518316c3bb60d47049882c4419ea0d6d0ace87a7411e61ead0fef825dc3d8a7034a0cdc20042f3a1fff220d85c643e320899054c8799c10ae0a570f078243c2e1e1e8f04c782e3c109e1e4f0b2e884541632671b04a29c26c169e09730b3c9906c3fb1709b8fe285f143b8a0bb704078283c2cf21fd904658c9f41995671bad8d8785476422c78ad8dc764c2cf21fd904658332c15961ecb057987bcc2be617f304cd828ac1636161b05d58208c3f8617b505218210c2eaa1df7066982a3c2fee1f330f5995b743f1a641b05a78568c11e615ad2c8e91bcc427a41030bca82edc2e4a15a5056282fe4101d641b8b628f57288371fff2e75834dc153e0bbf3bf587d542f6a1eab05798266c58f216792be65dfaea7d6167928f595ccc15e617b53ef58306cf8324eeaa9f5c59cc3ce61e1527455f7ae2f3a17b505da98accfdd616750fda82bcc3f560c1b0af98770c13d62a24a8f5c266c58f257333f75c5ed4176a08d522a553bae100216792db59d2cc142a08c52b9985ed4176a08d522a585a0415e60aa127d9573ae2e921d933d5585eb43f5a0c6d05368245c146e1e370ac78327c3ebe087f0f3f85b24ecd60a7304b9828543c2a0b7f3f359a5acb6d708010bce97cf415ba498b0f55826ac17560af30f7985fcc19e60c6b0f65820e4187208d9325e5a5ae2cc20b1904f087ddc175a416b8fe29d752fcd71f5510c48e104ae42086abb35c2c642cf2526b0bc187d544312082316268d1c41835526bb035859843dc232751626833cc15e60c0b0435835ac183608230521910f4117e7f1d19808bffac0d769ab24d587ddc128a16c505a282dfc13de08f305d69b6ac1af26d1d25d5d040ce757085b0f2d8316c12b60d470b9d9ccf2db5715cf2dc28290c1922082318148306c15e6454ab4d5c2b149357179d0b3c97cf415ba498b0ad582eac2be617f30b0d87b2cd3e966ab861d822ecdee57aab8b3c820042e92722b0b9887cc411620cb1055885f243f4e0c57056b8575c2c6e1f370b5b82404865a0889068c938ac2cc2572b0539825cc142a15b70fe296ecaae57179d2be695ccc2f6a0bb50baa820dc3b5a7e2b20958306c15e62c210b15859f43efa0b7d21f19d344128a08c50b6287d5c16ae15b7047991ab2825736250bce5f8ae2f3a083512639b7729c575af304a287a543f8a0bc50adb82d5c12e67b4d2ba85c8aeab9616610ba48764c3ffe75cb041283094144a1ee70b6b8343c2c3e089f04cf85e7c159215c9162687b8413c20cf30b3b82bcc16321e4b0b9585fa4be1653cb0539825cca5a20c5ea9e5c3454128a0b450b6287dbc18be0bad368e5d72ee9662c4caae5c20042f3a1d93202595f34bde64f4b3a5995ccc2f6a0bb50baa823548a9616810579828d419421f210b858212c18360add041187f0c3dd609eb042187dd416ea1ef30af993a2c2c96178b0b5987acc95661749060a82f941ad20a290f5482b14118a1e70a7a5c5d242f3a1d9305648314c12a6494b0bda82ed411aa454b05798306c10461fc31acf825f43dd61ef3040d8230a8a9708010bce833cc2dd67c72a4a5c20042f3a1fff0f55826ac2b560bab057987bcc2be617f30bd5825ac2dd60b4b063582dac19d60b1b0b0d87b2c3f6a0add041187f0c14860d7d041c87f642d8a08c50ed18596411aa0ac131f99a2f2809708010bce829cc2ce61e7304b982854122a6e0b274597cf415ba498b0f55876ac17560af30ef985fcc19e6098b0f65820e4187208d90b4082b0410927c8aa4c5c20042f3a17b505da82354146a1f7d144685a029d1708010bce8764c19a674b304cd8766c15e615f30f55827ac2f6a427305da5f22e2f3a08250f7385b5c1a1e161f044f8267c2f3e0c5f0b3b97cf416320bad0fe282b74de16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9d211e82f8ca4660cfd3ae85615e3f3a0a1d05f185f34132616fd3ae85015e2ee20868bfcbc5fcc2e863f24b7cbd040c8ae14f979e7785ffaef2f1f49375d95bec7722410305c895a742e514b97843b8f494ca2e7f7ab1cbc2e4c106217d13ccb9faec2dda4e2d05e98fd448b2f0be33ae85e65e18021f9d05e093a542fa9719784769091cfd2e15913e4b5fa5e79de629721238564418021f490f18823442ea217290f2087bb410d20c2138dd58a5e6442245110d05f25e18023cef212382f042b827ebb1fc48c88448a178978bd2832e2b12f08ed060087d243f3a09c33f43856442baa15c13f5d824c43bea3f89253987ef411a20b0d0b86968f4490609430b9482c54b5317d17859888f24810d6d178468824741119751785fa87ef448a1651786689099a8a2f5173248b8301c45024102a48bd45cc180e16072a798781a822f0c010fce8255416aa30c4a70bc7ab416ed7617aa639585e3b1a7532b30bda85c2f3a0bf312b888292d42f179d067982fcc15e617f3060d8226c3bd6089306498a50c3e7a2b30b20bc2224e02e0ae70f4f82e7ca58e0d1eb80bdbf9c3d1e164f0b5682d3c12e66a5ab7f3c5e743b265ee705ae85d743e2e1737062e879743f261653049f9f79c2d5a15febef3c25ccb16a2529060d8286c2c360af30f79857cc19e6171b058d87a2c15363ed104498d8a419255ee78ba49119c185216972b73dd4cc3b1a1fe6a373c7d2419a242673a738316c1a7616870b938569ce8ce159d048e8a8c4a80d74e7860087d243bb60c870b53824c42b220b910bc89631c3b4215a135b387c9c194e0aa70b2d82d6c3eb60b7b053d822ec960d6b678fa487e74172676670ace87874123a0bd30b9482cec2e761f3b0b2d8256c16b60b7b0563829ec2c7217b90edc8343415860b15059e88d449a0d766785c9832742dda09f505e98223411ca16c304c3821e43eb61f7aa133c7d1cc60e0b5b0ac887f6c126174678fa482e4c193a77faa233c5e743b265da70fae82d4c156e0b3f3fd385ab417fd7fa7840085d2412e64a6513388226c3d363489057985fcc19e61d8b0ac58ff443f120cad36fd826fabb4f0c010b5694b1c2cbe0a3f0beb82c7c2c7e0d3f0b9f8323c3fae1e5f0f9f825cc72ea0c75211385984165e0cd121939ca9c3d023483060e9f7ecd44d72a7860087d2417267f270b149029c18b6085b0f8385a1c2e4e30e90f20821d4740e0bd304988570410ca25f0a053d3c9c18017f27860099c9c18b64f278eed9dc9e1262572784e09631ace4f1f49069d87c1c2d0e1729043a824743eca62c7044650c9e3e920b93064e9849c18b60d3b0f8385a1c2e4e08751d038223417a609ed04e69441ac24f0c010fa48576c3bb6093104e085ea410a258c704d09289c69066a27bf2397b1a944f1e5b3bb98256c2e2a3168a113cc7ecfe3a26f1064e9109c18b61ddb3f63834c2884f1f490fce82e4c13860d3b043d87c1c2d0e0cc70fe3821d469060cad3f63834c48146088d05ed8350c2bfa09cd0f668596c3cf655c7101385ca441e20ad30fb287b0aab8f1f4905c985ea413da1fa905e987ccc3f663ced17e79bf6c17857ec7866882cbabd8f08010600879042c421681067985bcc4ae23155057987bcc46aa42c6a963c2784d70d62c784e6883c2858f08cb0fa58336410716cc7848a8ff446b8a5146aa63c7634f55564c786b283112898f087b06bd957eab18f37c906005a31e18021f3f04b99f91c165e0c3f191483344970e1e40a7a3c76e445427b46aba3c765458024f7304985ed1e3e921ddb06038351c1262179505ce876742f52601914e05b51e183a36ef39fd5d51e122a2c7904cd8766c15e615f305458232c13e6543aa8a3c2634dbb9614784bc87aba828f0979161e5f91e18e234892d2385e74192616a3065182b74440e3f08ad23c5bac13d60af30af982a2c2f163708a123c30043e9250bd0f2085d44808e68470b46824743c3a78dd0b945a11e180208610ed0883c417221e30a023c7e74172609c3067e90e1ceba177878476856b4e97639413f439261cc60d6b87863a98e1a970f0c1d137d834d4dc7563878ec69896a870f1db30f615f61e12b615c7069385c0c152575878fa482e7473ba647aa2c3c28b42d1a1db304fe87b0a930f0c010ba8823443c823fc920835fa1e18021f490fce8270c11da15ad375d946d4173a39dd223d879041a8e1f470ba8826843b420c5b05ad87f1c3fb6093105c885ca441e2091d0b8a833942d1a713d067e87b0a810f1f4905ce8a4241a8e1f47062d82d6c1a761fdb069882cc41aa22a30a583c58e42e521f650edc58c1e18020d473a838316c134223c0a683c590c2be975078fa48351c3e8e0c5b05ad834ec3fb6093105c89441e2e521f6510785041e3e92085b0f2d8316c12b61ddb06438351c2e76172905c887bb472720931058685672c40f08010ba4822843be2083905148df14119554078fa482e4c19a209310eed87f6c18b60b5b069d85a1c2e4e15a70fa3830742b3a77fb8f7685bb42e520bd30fb28e54441e16bfb8ac6830d4176973fb8b568c702a7f71f4905c985ab457157dfb842d8b8842b396dfb8638937ee3f6225b0bafdc5634693d55fb8b1c876e2cbf71f493a5d9f904b3f70aed14e05a7ee123a40a2a4fdc5e7419e60bf3057985fcc11961deb061c820e418b233eeab7dc22ec73ba1f5b05538b002b5f73fd12a1d5abee2b2a2c011c74835245cce1726a17dc7d241726173b0ba38bb042cda1e6d0b4e593ee2f3a1d93044d82a6cd1f70af30af985bac1336161b219987f0afef76e7b15838b0f4a4f63426bbbdc350c3f71577b8bce9c5ec9af65d7b04658332c15e61ef30b75828ac15ba0c5905fc575ee107217593822535ee2f3a0cf305f982bcc2fe608cb060d877ac7c1a0c38b8bdcd6343cc20cf3348282bcc18560bf8b73dcb0f47b3633571028559ee18020d491dc8824245b915a7b8ac5950ead4f70c93065185a8cc7d1527b8f7682e72c4f7769d0600509ee2dd6099b1ff7571ee1906380cb63dc229c5802) (ReplayFast.packedGroup 6 0x1d951600823cc3e4e08a70b2d8256c3bf61e5b056394abc955e167931579fc742cc272af35579783c3e7e0a3f0bce9783c82060d1f05bb85b14165e6617301791a3cb59e16ef38d78ff443b16328d05798232c11366f2f041c5c6be3f3a622f0fc4950ec11260c930af88232c3ec60af30f228266c15b255d5341b5aabebc1e0b3ea557d783c2fad72afaf07824faa55f5e0f0f2f58abebc1e0c8ea157d0cbc2f397caf862d8576ab95f1d8b0fc59fa7415e617f3060d82e6c6cdd78af8679827cc17e658c10579857cc2fe60c1b0ecd877aca8f56f2f86498224c2d7a177d056e59cbe14120b6504225ecbe3b4a3904ad97c266c3b360af30af98232c13e6482ea197c2fccdc825ab33fcb5b4be84f61fc2a697c5e0c708270590411594be2e761747045394feab25f179d275e82b72925f179d0f3e85df4c25f44350fe1504be2c0e17471cd0876743e920b93331d8838410e6335cbd17c256c1a4e159304c98598c18c629c4b117c226c2d361e9b0579877cc2fe60cf30b65969eac85f1d8b0bc582bcc2be608cb2417c27accd9d702f84b9993ecd4f5602f85458562c41760af30bf987a6c1926233b1ef959f3e2e92179d042487e243f621df105148762c15e6089b15448224c15ba1e7d13e85d73e3e92173b0ba398cf28b9f0a33068a5e73ebc1e0c8f30e75a73e19a21db91b36834c2a39f0cd127a35873e2fae0b3f0f2f9353c128a1e9536675db3e2dd60acb3367d49742f3946cf853b877142bed5acfa51b92972d59f0b9d2567c767419da3658a967c20e4187217590fac9a412b99f08910f545b33e1a3e093f051f9233c12e61e150f9f87f14ea8e0b76a467d7d442cc20b2f0b3c99d3c3f8a1dc50be282ddc2dde51d7043759d3e10021f3f330b90d3c16ee15c505e285bbce86e086ea1a7d30ec12b61e5b0fc69823a9a9f590f0b3c9723c147e428f0b308347c127e0b2f04bc9053cea8e510ea0a7d443c10022d8939d5930ec19a2095b0fdd82fec9b1e468f24278232c2d960af30ef98762c13163fd10fc4821242be26a770b7782fc42fe26b3505d885a02909f0c01041c9297416b216ef06b29a9dcf68e09a1062d879041a761ebb06bd85c9c2b4e44c704c8821e4c7ae09310b619c774684e47d6a6c7c5d2419e609f318aa82bcc2be615f105458232c2e56178b353b820e47fa216ef04428212417e20d1506549acd28d1f16eb04f582bcc2be60a8b046585e2cb5f5628fb28b9095a851f39752fa85f23e817a5dfcae47c347c127e0a3f0f9f825cccc2e1f8d268795cd472ea0b2f3a8797d44c11f0801060083344c61e0c3f326b9535c3e8e651705ad87f6c126209c10f2085884d18e1680b187c3004d44e09c1060e89fb412614d0fa88182ddaea1f1e5b04ad998ec41c208e5106e5643e158a0b4504629843ca21f4bab05bb5843e16ee16ef3407821babc1f179d0ec987ffcb76e0c2305118354c16a617530b4b8265c156e1eb704a787e7c17be097f04ff8257414a60cff058c8c654901d780f8f3189a92b01f084d363d5a03ed8763480a407d67dc128a6ff7056287bdc175a16c505ff5bfdef7ee0ac50f7b92eaccfef74d53ddb9f8d2f7ef2c01047985c9c114e0aa705ff8316c12b61f5b0f628331418761e5b045d87bdc1ade5d573d5d567de2cf27777053985654580208f30b938229c154e0bff062d8256c3eb60c93061d8796c1176089b0b4d87a6c15e61df30bf9833cc3b1616cb0ed58562c9eee60f72c7b96bec3ded58f7a0819bdccd5f609bf0f4697502c1ef7fa70f7b9040cdee67cf504df53dde2cc27f1cbbbbde5dc17fe097306498226c1536169b0579857cc3be60cf30ff58586c2d961dab1626995dc3b1a5e3ab2bbc20042b1a77b6bcbbc5ab4ecee5f50b4bbc7e7418265c750b498264c2dfa5d85061687de43cc60a4cbb3bc7e34e7566c76b33bc7d24c9ae54d73c6e8eb82d4ef0cd106b28a694f68e75d1062d85f8ccbba20f0b63bc3004e7f60d470fa38316c16b61f070fed85abc19a265170498821d413826d470ed087902df6f084d375d9fdeaef6f62f135fd85a02cf6f0c13362b971d2f76f1f8d206b56ede2f3a1d930fff938dc11060c83054187d4c11a61f17064b85cdc116e0c4f0acf8277c18fe1eff0fbf82c642cf22f152b5b8b13419e60af3060d876342f8556b7ae5b82514b56e0ac5057b56ade856e7cb705d682d1417de1f8d394950ade11e67cb78b62857fab96f67370aff825cc4a520c1b0b0d82bcc2be60cf30565856acde6d70b7840082f142b8a1e6f05f797cdec86e0c38b79bc20e43b1a0801259e8c0a2ce6f08010479954dc15ee1d8d0be18306c2c360af30af9833cc3b161e8b0ad58ff44dff95537840087f14175a5e370be18306c2c360af30af9833cc159615ab2d9e578de3d1a6e37a5d59035a9c6f1fff2d6b82c5c1a6e0a9f05df859e4886d6a37910389f42946f08cb0b6582bcc3be6169b06498224c15c60ce31ef95d0de7dc63c81321bde0ec10714437b5c38b1343b1a74b2b41bc5e743b2608cb056582bcc2be616eb0b0d8a50c66f60adcbbebc21a4454a1726b3ebc2b1419ed47d78eed87f6c18b60b5b0b938781cb3761794b1ebc7d24172659bb0bca85e943f4a172905e9822742d8616e90639821e4563a1f8518b75475e8aba49fb1fe896eec94ba16cb0ef98262cace556d78b8e85ba2cdaf1f490b0c820642e515ad7a9ab9d85ad5af09c1049852b5e18021f4906688e81c126278dd04e085ca43c821da1368b5535e4bf60b92b26bc7d242e4e0aa7062d87d6c1a8e08bb0ece967ec173940d78fa482224175a74d5191f8e3a457025d3504ad85da43cb66134b5abc7d242fb6173b103d54d5e2c2e1d8d2e7550d5e2f4e1e372a635755e820616c50ba75355e180209a10ad087912caaf6c7b375d95bec88f6758704ad8351c168e1f470b838349c18b6165b05ad87f1c2e4e15a7055d85f1c3fb67c56b52bc304caeba5c74b92bc3004174235e0b12bc7f1412914257a3739d61af8af7197314b98e5ad8af1693056c9c1f2e8af))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf706bc87e343e9226fb06a387d1c18b60b5b069d87f6c3fee51cf066887d94629a0930ee40c2f142b8a0c0f0b07927eca59e4bdd046582bcc3b1a6d2f3c5f692079e020c5706878563c149e174f0bdb825cc3c5a16c50b47afc04178a15c506078583c3b1a573f3a59bfc06589a78bedf80c76355e020bf706bc923cb5e0378af660073c078602641f0fc6a9c04edfe09732fef857db4e031f3704cf821fc2dee1dff04b9878b43d7e7eb1241a858ec3b1a74b304ad8b1347302693f13aa70c062d8a3d9f0eff97f7b7a030b2d2ddb774079a0216930b0e937441a4dcd018fa485a4c3c4e0d27062d8256c1a7617270ba385ca4a7f60b9d057687afb32031f9d05c98248c1a460b230f278777c13ba17dd0b9fb2805fc0261472fa87f806180215950eca823cc2ffe09032f0782cb43c5a09f70adf83524b3926af3061d858741a620b31062d8311c61d217a1061672806c28ef4014e0085ffc12065e0f0596878b413ee15bf2fa885655b8037eb1241a67006138608f33ec38e60398032c4d349f630061a5a702efa00c7d241876163b062d8256c2fb60d3105989c95c16d230e8ec00c7d241a4e0b271a778256c3eb61747049d8e9bba0030c010fa4835c42f822910e000c25e4115d8001860087d2410b60d3b23e653ffe18021f490fff833442c6249ff221b878b4ecb60abf356f9fac4906a0bcf061d826443b220c5b0f20834ec3d7609090b9487d94adad49ff86688b6241a6151ffbb2d9e2fac3ff5ceb0f1687e34f9e60cbeb77fca2a416ed4eff8fff878faedff64ff0beb907b411e673930adb82cb42f2d4aff8bce835f4107208cb056582bcc2be616eb04cd8586cf8660822b27fc5d243b266fdf223f83094144a16250f4f82e7c159215c9068f859dc92fe757f0f68935fc15e60cf30b759f5fc3be616cb336787dbcf63a162ebebfc7ffc129608ab1c54535fe3ffe597ebabfc7ffc589a1ee1067982bccb2ff1e4b0b958e2a292ff1fc50ae282f1418be1f6f0ed7999fc589a1ee1067982bccade5667fa4fd94b3c97ba08cb0b6582bcc3be6162b3eea82e343f86747f280f87a8caef5747f8bce924bc1afa1e84a23fc5e743b2655bf05118588c167e1ef739c999efc589a0cf305798226c94ca416b05ff59efe100275d50fe285714178a0bff0ff7835bc3e26089b0b4d82bcc3be60cf30b6597cdaab7f179d201f9dafc18ba1e5d129482bdca03e0c1b0579833cc589a70b739c98bc54cfed76bfb95f87ddcb57e0b7f0479905aab57f0d132132919bcbfbd72bfa4e99ecfaa57f0c590f51826f43e260b831bce5b2fe3b260ae30fac87c4c11fa0aa318cf5e2fe93f64bdd041187f0c8a464edf046585b2ca03e0af30ef987fac2d364c32ab9fdd7ec855e473f9626998faf67f1d8d3f1f56cfe2f3a5147060d8586c15e615f30ba585bac159666cf041c830e4ee3e0cd9056e830d43eaa1db4b49fc5e743b2609393e47902f48b8648c2bf1fd7d449c7e78af13aa538fe589a763fb56f89d52ac7f441f0bce598fe3b2651472f9d9ab7c18360a1b0b0d92f7415e61ef30af985d2c2dd6171b04cd82d2c16360acb3367820e41872771f2eb785e4c2bc670aca01fc2ddcffbf73932fefd907ceba96fdfabf794f7cae6a09e1051f824fc1a3e49d305979d2cc3d1a48dea9efd077c93a675dea1efdb31ca28e161b0af982b2ca3bd75dfa14782cb42bfe0b7f062f87634e3be6f6f1fe85c77ea63e51df861c97e7c107141df84799cb7c3d3e46df068f53b7e187208390bac9a412cdbf0d6533db51b7e3b1a6adf1dc697d42d5bf0a433e478208ae5bf50df0f4687634d1bd42df86009a5dc2e121f090f2085644fa2e1f15054a892f419f2298cb46fc2cbc91bf097915a38c702a1bf40df21475837e2b4a5f72a06fc5e74125a515f2c5a9ed7ca83e3fd1366e9a07c3b157b5f8ba48764c9af64d5f1fe887eb410da0a6d0f29964bc3eaa4d2ea6afc5e743b16178b194682bcc2be608cb04f5820e4b93e0adca8afd907cfcbe2f152fa85f97e2e92179d0ec994c7c187208392fcf87eb410da0a6d0f29822fc80be167d06be87d643f8609ef0b978306c3c367c8f06b2971d415e61df30ae78256c165608ab0f3c93dba80bf4d7b2e4f964babf3f08010bce8764cee3e4d7b224f9727c15ba16eb0f75827ac15e61ef30af982a2c1a96172b0f558306c3e9616ab040d8766c1046769f0eda82a84853e16810f1a82b043e8615890669822148b9d769f84008764c3d82168104509451c148608c30ac4859643d665abaa14fc200415420cd8ae4fc20042f3a0cbd0f5e829646b4a533aa24fc20042f3a62dd0fe19a00418360af30ba585bac19b20add055087af43b69771f840085e741afa1f7d046c9b904d0021db50f6085a02a63f08cb056585b2c3d960af30af9877cc2fe61d8b052582aac2dd61feb04cd87cac2c36098b05d58208c3f86541f36979d07c100217490bce8764ca03e08c3045e87acc2d661db5068a878d43e420ca10ac4835a449e1741fb80f85e72a83f32752fa85907e3d2a5f50a20fc33ccdc82270d340fc2bcc1afa3908b80fc2174f865501f8bce8232c15960af30af985bac2c362529056e55fbe167e0b2d05ff823cc632a5f50b5f7c20042e9274ef04ad833ec3df60d27211e933bcf5de1fef047c835bc2eb252ef0b4085bcc13e61ef30af9878ac2f163fd13b7782a242f626c44bb77c56242ff20bf104528eb02f5df1f9d0f318569495df21a10bde99972a5df1d99042c835bc3cc64988ae77c5d642fe274d0a677c3594d8f974ef8b9d8229c134e0ba736dd948ccecb968ef840085f143b8a1e6f3c1d82fba81df0c392b37820e2bedf097904d75bdbeb95e1d92a7b7c7d242e7616070ba38229c2f2a2b9d0b9285ca41a2a0c690b0e825943e66713aaeb7c20043b2664190669925bc2d020cd9052c8238c2f461f12a4b7c20042f3a1d93050085c84154216590b0685af419661f12ab37c2004be6a179ca337c565458021727045382a9c18b6095b0fad99aaa84df79cf0539822542b2a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x426ed770c5b1471b9cee18481909bc165af840db70c20dc125a17972081907b34dc30b03068f71b862cfaeae0c370c5bac918209eadd70eff043fcddae18ac997c15f9c1eae184cd8566c3b360af30f79857cc11961f4b04f5830e41072df21066c7f3863f3a09c3059e8d5ec2e05ece185f185a4ce8ae5857050e8569c2e9a463aca70c2c0c167de4e1a11eb5504167a1fe348107e3862b3ee260dc70debbc1adefb615fb0830e41072c361067982bcc15160c2b060d87f0c10460d430ec19afbb7ec3080104658332c2d960af30f79877cc19e61d8b0b15828ac13163fd13b77973bca9b9fb618ef28245506c2c36104658332c2d960af30f79877cc3b16162b05158262d6ac1c361af9b8200306c30cf30b79827cc15e61ef30af982a2c18561e2b0bc5ad58650aa76eeeab0c300417266c7d06099a5dc3e120b150bb285a4c3c8208630f318872417a6f7410576876442de277d6f0b0d27eca59e08cb066582bcc3de6162b051582c6dc9820871054485a042eb21684eb30c200418720839212e99b3cee3e17593a4e85bac3dd61681057987bcc3d821eab0b55876d4a28e1e34f130c5e742eba093f057bbe30484de0ac504968306c2c3616bf0579857cc847a0cf30565830e41072d86105f7a6184e7fa17ceec30d9b7c195d9861840082fbcf5de17591afd879bbe0c30d790f5c6c186146ebfa0e830c7e7418c60ba52577681863f3a1fe33dec601861a126976ffd0d8aec3e91bfa18ba48764c3ffe17ad0fd6821b414da1617048b878dc2b1e0c9f05af87d7c177e1fbf043f859fc3cfe16c90ee48214c3ca6fda1051f6ce863d42c580e9d0c7e642f324f34f1d0c796c79aa095b217d60e861632426efed0f66843eee0d197ad0b96855b432c0104539aa4ce725f5a18b1682eb4bc1e090305bf79687f3420b7f0481859e5f081f9a18fe29fceb73434103206b7668611121ed1058cac68416fe1d8d0b3cb4683634309035e80746861a2608f362908278410020c01058196b5c2c5a092d045fbb284128a1e950be28771418de09ef2967927ec11960ccb0b4082bcc3de616210bac85fc43fe616eb0635bfc84146a16a10fc69ceac4df65f510628879043e8e09c1199e7b28610020ac5545085bac3bd60af30bf985cbc11960bf3041c85a042eb209ef261d8256c1a4e66ded450f4c85ee420af30465820e5fe42167d0fac827bc9876095b2e3a7fc862f3a2441056e77c861002179d0550823643b6a1ebd056e7dc8610020cf30ff98582c2d0217f5261d8256c4882179d056e9152c2cfa08d92e3a827bc2fe209510b5074c861002086b0635829ac15e61ef30af9833cc2d160ccb044585a04acaa0c39041c8236412e2405f0450824542b11c52184a082b8416065ad70b16824b4117eea2104a285f143b8a0c6f04f7821c410b249fb296792f7411960ccb0f6582bcc3de617f30b75828ac18d60b1b05d585e7411aa24410eda8568c15ba080504be820543f85ea21c91085bac15e608cb043582b14d17a0c38c910c2b142f3ab821056e859f4d8760c010f2d8349ceba21e4105f187e342ea226fb333b92e1cf1ba0d4705849de1c18b6d140dc10cf8a419961ef306358910350437a2f4410720862d860c72c410d0becd8f5f0218fa487fa414321728c810c5bf41859e021b8a494014eb12693cc010c5935bf82bfc18581b3103bf831f4905c9ad304104a1e25049283494164a0ad704878327c2b3e1d9f0fcfbbb0414be09730481b3705e78209450f4abf703e783c3c14b608581ca0ca095b04789ac5387831d950b62bf706e9662c4d62e0835ec3c5e1f8d126c737062cc2e9c10eca85b1482060a5b0b2d82ded8b831e2f066887ee43b720d4305ac984bbd38316c5349f958fc199e410306bc8216c18b60c070bca82f142b8a0baf04779e2fc693e663ef760c23cc3f8ae6c120818216c18b60c074b60dd0ec2f29e6c18581b6b04175e08c53a598b135d581dac186788798cd3d1eac18bceb330458f2099b0ecd96cbc15e615f304778232c13d60c39041c95954ee3e0baf056e85cf4e059ccc1b56f89d543f1a4916da60e9505de82466f626079306b65a15a32faa713077e82df416c607e3062f3a5c7b0ec976307618217370aff825cc1206426f7860c5b14c9fdb0c18ec982c0df082426f0ba982adc17fe16c56a206fd06422a5f50efa0c7f143f1a631cf7a0fed0458026a93045363d06ae7e78befba0c5e743b260a230bce8764c3c460d6f3dfe820bbf683a34105c99040c10b61e5b1c818316c12b60c31065d85cec114ee84105e968d06143a4103052d8796c7206165b04ad87f44137628210fa485cec2e8e9840eaa0c7e7414c676950566695063f3a0b93044187a0c1306084f04cf821fc13fe86410689823cc3f8a9140e8a0c7c5441e19141eb2082c0c3ffe7aab0f9685dac3ed60af30af985bac1336161b163c9d1ec4eaa6ca8eb20d040c10b6e641862d8351d8c831f8d39fd619063bfe09033d55a490482060a5b0b2d82abc3d0e1f8d060e8334415199241f6209fac5b802163b04ada92043b2a1f8d35ab671062d8a473ef620c56554901ac4185818797b98831749061487c5c2d2e7532ea20c25cc88fd94418fa4831242ee229c90fe661106d5621f48fc20d783d490216617020661065052099cf420c7d2417260ad306769c4ec2c3a172904329015bc083bf810b628f67c2e9e1dff25d56fe075f020d0f04cf92eac2cedaf818fce82e4d6702163d0b4187a0c2b061f37043f85bdc3bfe410304b98796c12b6eb818ec6abc043f9e0d792f3982abb6703e381062b92eac2f2de381c1c08563c97561f76c1c0ef60412e6dd80dec0fb605bb03174f25d5857dbdb031e2d574092eac2eee1f8d1c819183412b609db0ec6ba6038b030c010fce82e4c138609a10ed09161bd303af0113c6ac6044df6253940c06c60611da0b9d0fa382d6c3fb64b9740c0c300410ee0cd125c3824c5dd0309c10bf06ba0618021f9d0f4c826642f6e168f6e40876357501a6818fa4833c4f65e2a1d04a46ea075e02) (ReplayFast.packedGroup 6 0xbdf04bf827fc19fec7b10f7b83464bc1e162d3632ab685f6821679586071ec63d8a0b2d3fd3a0e8377631fff46d88220c3e2e0c970b9b822dc189e159f04ef831fc3dfe1f7f7ed8ac68415edfdb1868c9783c2c5a786556d0bed042cf2f0c0c6d8c7d243ffeb1a17b18ab8c53262f9b10494a58c4166df9b18fa482e4c3ffedab10b36879b43c2e0d170ec78237c2f7e0d192f07858b43c5a1d8d5758831e43b2a0d7954e88773b5d6316793a59b9ac43f1a61ff0f4e9dc148205e6b184a285714178a15ef053795cfdfe01dab18fffa58c411fe0aff058b85c5c2f1e169f056f9783c1232162d0f1682afc2cf216c56658bfcc43b2a1d8d6c08732c63ffe15c505e2877bc2cdea4b12b9f947fb4963179d0ec985ad4116a0cb52d9794b3c11960ccb0b6582bcc3de61df30b7585fac17d6169b365f94afc15b9ff31eac8876343e921fff7c98859848206563f042d8296c3cb60c5b0b2d8256c18760cbb04dd82dec2c4e1da70b9d9bdbcc9f66adf4e2082f3c115e0cd16898b24c417261fff0f9485dc43b222dc104a4821a42be20d090ef6877bc17a678bf0b32823942d86396d1d2a7e4c6d5e61fff27ff822bb32631fff067b823dd2c61c9318b9487d942e3a160912b6744c62d2a0b150fa485e94457a1729044eb8044142616090b689eb535c631fff044fa58c4153df6318fff858dc1a6e9631c62882c65646209e70f6b82c3c123e085f0f3b87ab51462d6510f8f628c62cf21d8d40106c8c62cf2c230e918c7d2417260ced057689b238463c031043385e5c13ee0c670b3b85bdc2f6e1f9706bbb50c42c5a5ad6ea18c7634e966f8410b628b134d5be0895160087edc10ee1f27055387e3419a2165b0fad8e40cae8e09bb045da624380630c010fa4bf74543a217310b5887ac42f4e16d7065b826dc3b1a1ead21ab878b4186e1f8d0b62bcf4412921e490ae282f142cc208d747a085d5be7a30b93061d858ec65820c5b04ad828742e4e3aeefee8c30043e921fe10f08824443f4e1ee7054b8565c3b1a1ead2d6b878b4142ef9d10fc695d1bf3a399d10fc6b674793a20930cce8c35e416cea9d18b62abc0393a30b930eed87f6c18b60b5b0b9387d1cd59da1d18fc6b9944ac2e9ed10aeb8587df5a19ed1eb688343c133e1d8d0f56909bd00425464eb68feb4418ae43b52d6b858b55ca186d1a0819ff7bf5a30c010fcebf5443caa095505aa834f42bbe5e0f0b16878b41abe1d8d4668825142b2a0bc5230687ebc12b616473a598b13536a18cd18b62834bc3e92097979a885984ac7ec0d1160085c9c3e4e0aa7062d8596c3eb60c3b0bc38291c1176944104a4833342c122828e068c7d248c1aaf0104ad85b3c2c760cfb0f7d8211c2c8e9b510fd7833c42b4a094906668582415da17297fd094d6446b19b51ab9996cfcf17e7173068482bbbe6a32b8104ad858ed088208bb0fad82a9c580248f2fea8c7634b5ae162d0f16830043f3ace51572887a6413320a4f0b4785b15f08208950b4a8765458023d490b9387c9c154e0c5b0b2d87d6c18760b7b045da9a0508820c0f0b30958fc97ba1fc306a182ee43fedae51c010a39439ca315957c20639476ca2ada167706d9463d7ed6518f1696b5b2ca3ada17c20799463f3a0b930f1e824f412460d230591827743d5a99012d6b82f8482061e2d042d8296c2b7e0c5b0b2d8341c2f0e0a47063a82f54159a0c1d0624820b318a31fe705bb834fc3fae0c8f0f2f85cfc163e0817068c859e560a21d957770858b4bfbe410305188e40b60a3805116008229c12b61e5b20819274b00a3af9147c8858b43f1ad790cfc8c3594693a086ed7c8c2515ef228f918f56909bbef23162d25d59dbfbaf236d333549904bbcf23162d124e878b5bf818791af07858b5d321bb9186098342547219b918fce8304c1a12a391208183525c0420c3b2c7887bf4d059a3918fce8216c14b67f71062d8596c2dba0c3b0f13877edb5c209490b0297613ab231727045382a9c18b6095b0fad830ec3cb608bb208194e4bd3230c750ec695ccce9666f6f5a88a82453e2208950b4a87654172a59bb0bb991f5c2e4e1f27045382a9c18b6165b04ad87d6c3db60c3b0b3d82f1c3c4e09bb0efd8796c1176d09137cb830043f3a1fff04e1833dc7da26adf2d9f822bc179e0cd14c48858c549221def06099355c2fc21dc178308790c3f7a15bd0f4969247acc2bd11316e8aa343eaa4aff280f6624618021f4904c8876443c821729058495b5ba1231fff33eb9040d4021a0918fff825143f8a765b067b8ff45d8219f118fffa3c441232a511067b63c463ffec0010fff85fd54a220cf7438882d15762187118fffa6c4576231def5588822bb3623765b7588ef444aa39ab118609834241acaa31120819d354995278a92d8e68c4614b67f710b2d877ec5349bd11b26e85e7410461fc30bc1825f45842501f14b26d4462f3a1d930bb59a3ec3ed5a5118fff824b47da23fd1055f82b15a22266d70b9d8256d5e020bcf6908822bba223d8110ba487d243b260b930fffabc04179e08af69088256c2e7608a705d3ac84414ca1f6506b2823942e521def05e987ca4b65ed661316e85f4c14520cd305f8822ccf6b9b211d40888af3a4231fff0693908f4cdbe7aef0ef7859bdacc262dd25eeb9043d8231fff0be2877142cde1def25ee94b3cc5bae41184118232c10861783057985baca0f9d8118fff835e55e020bced408c2f8dc021c811860087d241a620b31046885d446ed1e011858eb208340230c010fa487ffde0427abb06a482d242cde0d4543f073f8610021749043885ec42d020a290bac89a343df20bd8c3f0d57c43bddfbe1860082914188a1fa104ec7af86131615890bf882fc42d020a29042c822941a2a17050efc70f8618021ea10ad0876e58b01dde18696980bccc2e89e0d6f0c20042e927e470424937ec3f11d5e18bce8762c2f160af30af98306c113609eb04498324c2d462943351b82b7313c308012b9a91a3cfc8e168133e7877a413d23fd131038762c48e20af31d687bb869c2e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d8d5914af0a42cc2bef0d914c7d24168a08c50b078303cce5e172905b89ecbb7853e1f12b1fafa25c3e217f52b99ad4443fee51cf06b2bac442c1de429e024b0b243d1a412f04ad8796c2c761fbb05fd8761c2c8e0ac7069387f9dff920b77208183524169233577f787ff27c3e217d7049f82b150f9216612b9a827cc17e615f30bf98766c3bd62c791452bc7c30f93e1f151e4b57247fa21d8b0bc582bcc2be608cb04f9827ac514ad6f15ae482cbb4793e1f10ae18b1e413361d9b0579857cc119609f304f582cbc91beb5c986689213bab93a5c91ea3ae325e3e1a5c98ba487d243f3a1d9305c9b87c418ea6d3d39fd8307410060d4705a387d1c18b6165b05ad834ec3e0e16870b9387a9c3fb60875716482934d4ae5857503085bbc17a675d1059eac424b65e455d0be9b4184ac7a32210669821bc640e1e650b948345418d230bcf164d2b5c165da2c9b7ef909bb85931fe70beb824fd19921f8d20978256c3cb6410367786332616ee0ac57e24859854992e6410b936932744920b2f4c649b0ed71930ac70693a092331930b9370f8958fd2de23fd177248b1e4d5be1ecf5da487e34825e095b0ec38591c1a4ecc4905269615c17a6d74952a49c7747679d7498b7582bcc11966a570b77b4184a59e086edda4f87c56692095b0b038269c825e5db34370a952366930d270fc68764dc3e2b14952a485bad0dc20af304218306c19a60cd12a6b87f0c3e660d4706a1999dc18b669fad2a4fa5242c3615f305659297481de9f910b777a527c3e21fc3041185e0c1086507cd8a4c7d24180e0907109e8316c3eb60d3b046382e743b3a0aed3e067b92613361d9b2d9782bcc2be616ef04658306c13d60d65061c820e4c076566f0f67821bc2b4a179506038241c18b61f5b069d8231c3f1a53fad124c2134c51e0b2ec124c200cd279fc49c6248200cfe3a1f8d20978256d98930ac72c9e63127c3e2426f3a599bf7cae6a2c792d978266c3b3616ef059782bcc2be60d6504658306c13d60c39041c980ecacde1ecf306f821bb80931d8d78c4a66257f828f89041bb26242f2e092d7c4463e276f1216612fa86de279312e7897c4465e26109aa820f3c4c2c0c3f1a412f04ad8761c2c8e0a4d70f8a0e24125a0ac52b1fb87c42fea6a570f7796cbc58f25733524860e27c3e274b370f8b56242fea6a57053bad444ae66551d05a2af443ab13e1f1050a8b1e413365b2f0579829dc3d56c6e12e3a666263e2e173768c4b2626160689898fc69b8dbe31389095b4497d43a3130af70581827843f1a412f04ad8349df1c1be89963c8266cb65e0af3046587aac1072f689cd44830e36d13bae10fc6904bc12b61e5b04ed8211c158e0d277544be2233513771f75707aa26c9ae54d761788351c168e1f47062d8596c16b60d3b0f8385a1c3f8e0abb054385f1c3fb68489043a92b5c808e0c1d7ef887c3411a2093522cb999db091365172c4b7e2261606426edc44c23b51811d8898ba48764c184a0a250b1282b9c19ae0d0f0b0f87a7c18a60d1f5384859853e121eb50b5a909bb3e13af0944848ec935e13171f4b84859dc125a3ed11792909bb2e13f10904da9eedb4e13ab090b8fbc424125a16770fc68e40d4dc2b9a0d584c59343b1a89090b3b82e4d4dc2426f056287e34825e095b0693908f54a121f6f7284876bc3cc6d0616e8082f8c17a678dd7fd079427c2c20800d284c7e74ebfa0c132f8287bf410c61e63125e887242eca78dcc484c222545e1f109d370909bb6213172b0f9582bcc2be60cf33b677042733e2166174f8a60243fbe0b4f0ecb820fc2bfe0bff0b3c87cfc3f1a412f04ad8796c13b6164720818b545f082426f0496876fd93a2d2097ef883344135dd209847682e741a8e0b47062d8596c1a76087b0b4387f1c3cf60a870be3a302618021f493147830743c729ff10f20827043b82eff104989e25c4e0198098400825cde0120a8155388223be013179d700487d7554e20b3ef004c5e75ffe2175d5538824fbffe3b1f163f8b5fc56fe19ff1d9d083003dfe30c010fce857041782751714046dfc618eaa7f0ebf8c20043e02aa710ff369fc65aa2bbf0e3f8c20041902aa710beb6efc78be2aa712137a314411121ec50696859e4187e9df10f46904bc12b609db3f63bf7c61802d9d125c3bba033be36adf0f6782cbc9876095b04ed833443f1a4b876ce8826442fc1c5f18b2f87634c4b616790596912eb33e389f174f8c7c3d53e3174f55388323b13e3b1f12fa87c7c6edfe426ed8f8c7e543cbeaa71041f787c6146e1e8f5fd0707c7b9e2088ec0f8ea9c5b9e1fef1b89a974d37de31f8d1c748cd5c3e9232ef191f73bc7c0421f8d04019035b6de31f8d36a375bc6edfe79cecb78c7e2cdede17f305cd8b1e30de30b9304968357ca4e6f2f105ce823341a8e0863183c7cbc617260ced0576bfe8417a5e2f18668a03c345e31dad401070bc62c5a693cc178c5e742f9e082f056e773c61002179d0fff85c643e320899054c8299c3cce0857052b8243c2e1e098f05c787e3c109e164f0f2782d3c11e60b030b3cbfdc4142a2c7904cd82bcc11965ddac078c7e341a61ff71858ca7dc4422a8f70cfb8c25143f8a709b04f082edb1ee31d8d50b89776c11960ccb056582bcc3de615f30ec58266c14561f2b0b0d87f0c1046e97104f08ff45f4e21f8d61b8858b4c82dc371a0978256c1a4e6b870ec9824b4151e423d62b887f4c18860a330efb82fe4101e780f3d77715c63b260cd30bfb87accb73a67b705077a5c63b260bb705d68210c19a617f70f5996e7556220a0ed0b8c2b14168a08c505db8283c101e0bad06848304d3722a3910bb29040ce9aa645ccb38c33ec17f61d870b238349d00c1fa718ec9829941a2a0a332b6e8334b54e308010bce87ffc1a2609730481ba1c42e321f19044c8299c3cce0a570f0785c3c3d1e098f05c787e3c2c9e1e4f058cbe1c4176e1ec5059687634a2b5f8718444859e43b1ae79157707a1c63b261fff5830aeec418460d530ba985a5c132e0ab70f5b8253c3f3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179d0ec9b87c41632f9a11626a8564128a17c52367831dcb65ec36125ee8232c10461fc3057985e0c108616eb14cf685667a4a9f28e0acc30043f3a1e5504aa82d542fce0bd7048f8237c2fbe15dd0feeac7c411e60b195594835dc3f8a9328fd2cc797c2faeda59f0f8b4964c9f61fd7069f8205ddb32162d482c7496614e60973050a87cfc3fae0817662c858b4175a2b85058c87e34dfcdcc59c6ccab6656431f4598fffb87c42e2e0d37059b85e3c15bee399050a8b1e413361d9b0579857cc11961eab04f587ffd16d21e3ec82cffe64bc1e80590b5687cfb00b31ec57bcc7fe67c3e2cf99510caa9c4ddfe16c5353d73e67c3e27aab15c27de67c3e28c011a4175e6797320d7f5b4caa9c42efe08f326b97ee66158a08c505a2823dc14de34810af772e67db32aa710fc6af66414be08f3343978e663ffe08ff057f85a7dfb3317bf71d46f667fd3299010479a86a3db33173f5b4c6b66614fe0d7f5b4c636663ffe169f0ecf8217d9d3195998fa4a1664669a16291d946166618023b670eed82f6c18b6165b069d85a1c3cf665fb044a85a544cda16b90f2087644c4f620f0ff4cc2e5c2b6ed218ef4cc2e4c2e8e08a725678e6839d330ad704878787d6d33163f6b4cc2c7dcd319699ba1d9145bcd33b2190fc6ab86411120ac570f882c65aa321661414c8200c1a062d511452823cc13d615f30bc58ff45623182998600b87c484de3975638cb4865bbc20c3f444c8225416e62c010b9387c9c18b6165b0eed826ec183a29216918af6a411a209a13b93622678212e6297cd48325412b609db063ab026618021f492a6bbf7c41a8e0b4705e8823442ea20c5b0b2d9631c1a760abb0ae0977742e51c719840085d25c3e20d130479b7ca43b8a17c50b77821bdd0d2b1092967927ec7fa208cb688c82bcc2f620a890438858ac145216810b3285d641a2a0af90b42754674592e1f104018340c5aa228a50479827ac3bd615f30bf985e2c17e63fd12b9aac467f0d2b3a8e88cc20042e92e1f1588494b3c93f60ccb0b6587bcc3be60a2b75f06b86616320c7505bbb28643e7e08f30fe2b7ca41af24bab318eb6005543208036a34a25a59cd1aa19ac87b5bc39433e1f106898340d2c61b21984b9bcfa3a43317ff041f877fd0431a2198f9f82c0cb76d8219858c87cfc2cf2f3e97df485985c3e22d512137b1fa5e032bd810444824b43b7e5f6f04d787e3593a239037cd48256c13b616476904a93a3e03308950eca8b0042e4e1f27045382a9c18b6165b04ad87d6c3bb609bb0f2d822ec3b1a09af356f87e3419a20c2f4c48824c38fd30ac54b288f67bf7d32d5121379dbfc128a0ac504628f67c9b3af840f9f4f87c414e60a15163c8266c3b360af30af98232c3d56176b04f9827adabd2b5e91452a2da43e7db5e98ec687cfbabd31f9d05c9b7ba42d061e830ac18a29533d22c4d069f667a6cd9e40ef061c820e4155e17ef04b78766416b284e906b287f3c3cf215a5155082ae3bdd31f9d05c9bb3a43c7a0d230b9182c6595d209f7145295cd494ba40ef041c87abc103e69fd05ac9931cf5664f96e574c7f149f2e1e2705938316c3eb6085b069d824ec82067abb05b785cfc514a5654f674ca29571d25735252e903bc1872083934fea13a589d1a4e98668bf7c389d3275574b4613a61002d3a10bce6e3a61002179d507482c64589a56553367830e4107269fd4a54b4e844ea9a0e98fff82c64115a426effb4c30043f3a1fff0f4c826642b3209670b2b82c3c3b1e178f05278353c1b021f810eee820f556d2162d589496b5c191dab69d89487e3526d18b69f0f88b134107266cf7b4464da7cad21e9504ca856542e2aa9f1213787f142f6e1ff70647824b42d1ef9a904ad8276c2fc269cef2b4f15a411e6a9f0e2b4ee5a4163239d560846e5a61a26a969063cba5a6163294a8d4b4c2c6473aad128c4b4c256c2e8e08a7116a8e68322d308ed05ce8351c168e0c5b0b2d834ec2d0e1fc7055d85f1ce32dce69860087d2417261e5b0b1d9040c16920d495634b49a43c620b6905d087905a0020d71069d8bee418b609331283749a63e920b9305ed87f6c2cb60b5b04a387d1c173a09330ed482fb358d30c01153785f0500027caf0428751a62b26e3a12081b600348d3e1f105f98fa34e965f8698ee285f142ddec86904377a1a62f1655dd22ae721a62dd61eeb04f5877ac15e61ef30af985fcc1516084b046585dac3c56178b05f9a5ea35f530c010fa485ac43d6262570fcb75ea6125ae508cbd4c20042e921fff70f896eed9fc2158905f885fc4145216810b9682db4114a5cced9d4db4f4758a652ec9d4c2fc49889e3a98fffb87c43c7ea5a95538a1e437b53171d1eb8776a63e2a0a950f4aab6a612f20d7932ab636a6828ec8110f8a82a543d2a0d793f4b696a63ffe1e3f553885bfbf35342fb23066e6a6180215c10f78666a62e92e1f10bfc85ec410e20a29101082e2c3de61e2b2e77686a62f3a1d9360848344d29521f5d046e8288c2c461e2306a985a5c156e095d052982cfdc3e21d8d05819203d355289890f7b66aa61726e1f1056282784125a09bf0fc6b98a47206412f04ad833ec17f61d870b238349c847ad5610ff785abdd9c2b8e105e9b4185ee8194a9840085e75fe52df290fca8215418aa15e70f878287c2dbee1f10b3c8597c1606e0a94854c7634a975e0a984269b8dc125e628f37db7fca7c3e21e0f60f877ca62cf29f29860087e75b112d5290f2a8255416aa1de70aeb8277c2bba1fdd5d94876343cbdbb29d620909bda6521e5f5594c7e349876095b04238591d0de1d3298f2fa4ca7c3e274b31626a34a418260aef05a296cbc58f2b5112b9996cfdd6218d29e4948316c188e4116ea94c30043f3ae4290f4c826642b321667062b8313c3bba083d0fc6b44a3925309c304e38789cebd1b12985818323ba253412f04ad87bec17f615c70693ae8a4191e0b9304e182c0c2e06426f04c98564c125a168f2a1eb98a62e4effa1062d82bb44a0dfa2986098264b745317b7064782c0c4d32) (ReplayFast.packedGroup 6 0xd3f553896b5c3bfe162d0479bb214128acc84f642e3214158acc858fc6bf3e3190b16f70fc6bf3e413860b45046285fbc12ded085062d8216c1a7641033d5db60043c760b5b0ee385c0df451d0858609b24a3210b1f4905c987ffdcc0a166d0f36825b43c2e098f046f85efc1afe0b190b1faa9c4b5ae177f0b16823cc133a0d4705a385d1c3e8e0c5b0b2d8256c16b6085b06238331c3f0e09db0b1d87f6dfa0a1f8d58827f41610020c0170f8825143d2a1fc50ee285f1411ee15ef053782784125a49fb3217832fc7fa2d1190ed8821c4199a168126b982f042c4217e0d882f87c5dc0a08f70ec69040c1a920b497dcc8f8755e020d790ee77b8163f3a092d065f908f540c20b3d053182ef41199e605f2fcbf3e4128ac2f97afc82c6517729fd95538b40e42c5ab2050ec6b0563640b1f4905c9b5014124a0d25042f8297c11e60ac505a2823143cee08ef05d7aee4482060c13382475017a43208f37c02a64049f2e8ef90f137e0163e921f9d602482b14168a08c50f8a82a5412f20d7975fc820c537f2580f27099baec7722095b063b829dc19f60bfb0ec38591c1a4e916905269a5dcb0ae0c132e3a85c24bf3a16dd3f9a85ca337f34bab65fc7afe717f271d165fcc76354df18bf9ac079baec12b6163b067d82fec3b0e16470693959ec3f3a0c77053ba5e24b8ea0c130f7e90b7bebf31fff057f82c5c2d3ef238f2fcf87c43d1acc41417c8251585f2f039058c82135f4b2aa71681c858b582b2e1f9042fa8ae3c3f3d219047987e74172696f90518a52a41a4609dd0beeb24a51df30c5b05628216c820609f6cb7cf1be4158aa6f984fba8ae38df31f9d05c9b5e65f3421f1504bc8348c2e4609dd0beeb24a4168a0c5b040f85eec2bf6fbe0e17cec0e4111d82f9e91cad5e3f9f38cf9727c8215c121e084f581ca10e564f18cf9840082c042dce08976bf8ac9e3c9f3b8f90aeb8247c2bbed239593c6e3e78e72a8f90f9bac8e50e71a8f98fce82e4c3ffed2395abca5f642d061e8304c18560c3ba608ff0eff82c6411e60d3f61bc859854ef216f720818796c12b6e1f175c069de7c3e2e37939fd87634ae66a46906a3a924566b20c5b055785fbc1af60cd106b287ee3c6f3e1f10ac690f7b86f39d79049687afdc3e2bfd97abc675e7c3e216f70fe28dd3c1af2f579e73c87f3b6af3b639439cb15e42e321667441c715e63e920b930fffb87c564f20925059285b9c121e1e1f048f85a7c10be0a5f4bec82c654e7208f30b16a39e43f8a451706bc8333d9cf31d8d5780639e63cee092d0f8f87635c3e2af010f1789d55c3e226fb06689a1cc1a8e1dc5062d823bc1af6777b316e6c9e63ffea279057f82c5d9471a279860087e75c3e20b19543c87e543caa095505aa8779c2e1e17df041fa5f654e7208f30b16876355e0216cf06bca7ca43f8aab2906bb6a1e63f3a0b9365dc8248c1a460b230f278777c13ba17dd0bffa5f6411e6162d4c8085cfd6f721fc5208188a059251b7b984fb824b42b7e0c01137d9b1cc168e0d350b2d9631c3f0e15c105e082b339773f3b945dcf87c4adcdf3b9840085e75d5720855062a833743fbe08f376dc858b4175a6fe704bb7b6e62cbe1d8d70f8aa6e42b6a1eab0ed582bcc3be61d8b04c58d85529521fc504bb827847fa27a3ad4dcdd73ce756095b04ed8591c1a4e47a304bb824b412be64d72a6bb27441a8e0b47062d8596c1a76087b0b4387f1c15761e7b054385f1df572b13946d47eae7c3e254bb671c87a545ffdeab9f0f8b07c5f7b293d9539cb486411e61d8d415ca8ae7c3e274b3746c60ae6b01e6ebb2709981eca36a095b041d8211c2c8ed4b9725c993fba973e1f120819f8fbc9730c010fa49d61c73ba447b06a382d1c18b6165b043d87f1c2e4e0abb054385f1dae721e950b8a832542f8a8489328bae6a43c720c1d61f09631c1382093104688d3c3ae73d5290f8a82a555b51a739efecb1ce62c5a97d8c39cc20042e921fff04408320417920c57056b8575c1a6e16b70adba5f64163208f30b1690ed5a272580f375d9384c12b616470bebb5bc5ec7241030496820dc11da0b9d06a382d1c18b6165b069d821ec2d0e1fc70f3d82a1c2f8eb139eed4ae223a273fa596b78bd8e41112092d041bb98a4ca5e095b04edb38e47c2ad528e71cc7a54192ac098fb1cd5c8c2f2db6398fff87a359882c6390fc6834db8c73fa390b8ca20e3f4731fff4d1c87e342d3d9a398fc687ffc15feca3985c78337de4730adf71d46c8e78fe2d2398fffb90e43f2a1dd70f0f85d7c19be1edf0eef82c642cbe1f8d4a1c858b4165a09771c81a1b4328731d8d381a790e754e21fd7069fa10e6127e088f277f8340c3fce97d90b1685cfdbfb188398f87bfda3e07374b37a2c6c0e7c3e281f0e81cc7ffdfed25ad7047f82bfc2d3e0adf7ecc6ff661af29598efecc797d6d319fd98fff878fc3cbe0d3f0b1f87f5c2e7ef3d8ebecc2a5d83b197d9af0787ffc3c7e1fd70b9fbef66b5ae0d3f058f858fc3fce0b19213787e3527b1f3d9eb4ca4f643d1ada58c9ecc58b5fbb20d1f553885ab418bdfdd98b3cb87c4bc1e17d70f2f82c7c191e093f0ff3b476411120b191a4185ab5443209730f62980bc72ead5e12ed39985c7fa2ade116008598454f5d1d9f0f88ae15443209734b187076618021f490fff8310414821fe10f08824441a220d290fd387b9c2e2e0c9704cb8565db5b20817553885ab4172ddad98b3caab643b1a0816d56cf87c4e966da595538973ac172e08f3058ca7364125a0a170fb387e3412f2d9d0ce6cf87c4589a84d9050a8b1e413361d9b0579857cc11961eab04f5a2da309b3e1f12b99ad444aa3a1fd55b787a3674eb20a5f047982c65c1b21e770fe287e352d31e0d98600824b43e3e1e2f0fc6833444df6097925c38351c3e8e0c5b05ad8216c3fb61e41356bb8bc34eb3e1f17f4cbcfa411e657337aac822247da2092d058cb4d653e52b35985629d8fba6b309450f4a877141802e1f137ef96cfd49221f8d051787bbc19a2d9d125c395c9beab3))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8830f6f827fd484a0d3edb12f98943e1e094f7c1279897f44a1dd7045b87addc849fa258fffb28943efe0cff066fa90949dfdca25f9128265db849f225de128308db849d2258fff87f842f4e1667058b8225c3d2ebc258b3ca5f13b84b1fff621282f9c3bae1f0f0baf8337c3dbe1ddf0b3ca9b13c84b16797012690962cf2d344e212c59e5704af8258627bfda3704ba8250441b451416060d3ed412f3f15a04a1eff68a282c0c2e7dd025e012822ddc04bd145058187f5b804b1fff4fe287dfda28a0b03277f67f172f8ac1d905818205b9f8b1fff068b824dc2f7e0d7f4be2eef142ebe0c7f04bfb45141606163edde2c2005d78a0a81617c7af162f3a1d93476287d74144616230f1185a5c156e1f9f05ef82cfd54e20bff0479bd7143dee0d1905d687f150b89f5c5ca7082784158af9c56762858b4163285c598caa86a3f38be1f10ee285f143fde0d6f5fb0830e586c20cf30b79827cc15e61ef30af982a2c18561e2b0bc5a4ea47fa276ef04fca66a39d8b16ad41d063b161002a6c50f8087c5da28a0b030ff369b162f3a1d934ba285d7419060a830b9b8567c13be0c5d0f2eaa31415ee0d19049faa9c42bfe08f305d687f153e521d8d058185f0c1836161b0fc682bcc2be6652f067985bac1596095b1626a59c417de0b4539fe835e505e1a8c5849faa9c42bfe08f3058c87634160609e1056285f0cbc1e0c1b0b0d858b415e615f3067982b2c10720c3934778bc553e519745c3a28787da28a0b03058f61d17268af34569a2820042f3a1f95042a831541606dd44f9a2c20041902d3458581b4513268b17d70f2faf5142cbed6990b568b5437a8b165f68a2775162cbead4548a287f7b5a8b0d13047985ab5c3e20b1974a2825dc158a09e15abc8b1e413360af30f55876343b69e9458fe2a86a4152ab14504269de5b628be1f1485474517428afe44c8a2c5b1412e6d238d0a2c7d2416521e676bec7f917c3e28f850539825cc142a0915163c8266c3b360af30af982a2c11961eab0bb5827cc13d6ca450b9885e9c14ae9f850feb72917c3e2ef856e789783c2c5aff85058ca7115e88a15b70ecb8297c2efed218ce22c2e4c2ba61dd3044b87cdde7d1f445c5dc82e4d088ad8450f698274c2d6ef3e8c222c575c123e08df6af476116100217494fc287cc411620ad70b1bb01143b1a89090fc68e40d6dc1c0458bcb89c942b11ff858fff82c5c1a6e9f858ec6a2da3df0b5ddb0ff385f5d3fb18f85840087ffd3b0a08810b9882b5c2bae1637069b87cdc2d6e0b190bebaa9c4bc1e15b75abc858b411e609456a9487c54158a0b45046285e5c3eae9b9105ab6761618021f490fffbea142c8216b10f58856c43c520929052b82cdc196e09b704c085e0416321fd7553896b5c3b6e162d0479a06155f52163b04ad85d1d8c8181858444824b4186e1f8d0fceb7a6593a2095b04ed8211c2c8e0ac70693b93843d2a17e171788355bf50b1f9d05c987ffd210a0a3d0ae98774c109e1edd05ee823fc1632) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc2505128589415ce1ee70b6b8343c143e161f044f82a7c3d3e099f05cf85e7c18a60d1f55388317c11e616795370b6495f24a0945056282d14118a16770fb7876bc1a320bad6c4487c553721f925858c97c2de249d92584f0859dc16320bad0fe297c2db111f125b5c3858b5b11217c50fe2877143b5e16776bd487dbb7c4b1f9d6912ad8942c7a) (ReplayFast.packedGroup 1 0x1fff605285c643cce0a570f0782e3c109e1e4f5e12702962e921fff7b9285cc42f921fa7062b834dc3e6e16b75e127dc962e921d930fffaf894104a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 107)) (b20 : f 20 = true) (b23 : f 23 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 46, 65, 77, 86, 113, 145, 168, 193, 200, 207, 215] := by
    by_contra hno
    have : (neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 46 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 86 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h46 : (2 ^ 46 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h46, h65, h77, h86, h113, h145, h168, h193, h200, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b23 b32 b38 b43 b56 b72 b84 b96 b100 b103 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
