import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,false,true),(61,true,true),(31,true,true),(31,false,true),(55,true,true),(41,true,false),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(61,true,true),(31,true,true),(31,false,true),(55,true,true),(41,true,false),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  (∀ z ∈ ([(7,false,true),(59,false,true),(61,true,true),(31,true,true),(31,false,true),(55,true,true),(41,true,false),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(7,false,false),(59,false,true),(61,true,true),(31,true,true),(31,false,true),(55,true,true),(41,true,false),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R1

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 745539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210971) (leaf 4210947)))) (.fork (.fork (leaf 26) (.fork (leaf 2) (leaf 4292891))) (.fork (leaf 4301323) (.fork (leaf 4276483) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 11274838056) (.fork (leaf 11274772520) (leaf 120899075936032527735685256))) (.fork (leaf 85221748859011) (.fork (leaf 85221614641283) (leaf 154)))) (.fork (.fork (leaf 130) (.fork (leaf 15771992108) (leaf 129363770408741611182047396))) (.fork (leaf 138004481728683) (.fork (leaf 138004616012003) (leaf 250)))))) (.fork (.fork (.fork (.fork (leaf 226) (.fork (leaf 1193447346517305449837751713954) (leaf 128108474212521))) (.fork (leaf 128108608643239) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4407779) (leaf 4497955))) (.fork (leaf 4432411) (.fork (leaf 4489617) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4473219) (leaf 1015176725534081272640691126410))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 112710479126669) (leaf 112709673787525)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 113809185431687) (leaf 120900256599719085723451528))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 117273036364967636236304517) (leaf 125907840311429))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (.fork (leaf 4465183) (leaf 4456857))) (.fork (leaf 4424089) (.fork (leaf 123318403422882320981590152) (leaf 99516071190661)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 4555235) (leaf 4424105))) (.fork (leaf 4563499) (.fork (leaf 4538755) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4530727) (leaf 91819355463811))) (.fork (leaf 136904835915945) (.fork (leaf 123318403422882320981606536) (leaf 86322065875085)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 83022725570691) (leaf 4522393))) (.fork (leaf 4407707) (.fork (leaf 99135754491495030974873608) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 137826103698209809360257160) (leaf 125907840344261))) (.fork (leaf 114912724066449) (.fork (leaf 111225898279994892218925104) (leaf 62129722466349)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 87421577519247) (leaf 136904835915977))) (.fork (leaf 136904835899593) (.fork (leaf 4473289) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109411004637315) (leaf 4506057))) (.fork (leaf 4473241) (.fork (leaf 87420906365063) (leaf 144476007398866557538517150)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 122609573945487) (leaf 122606218076303))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 142057860602721072089448598) (leaf 127008828350631)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 125905424130181) (leaf 90719172731011))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 4555257) (leaf 4407775)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4538777) (leaf 1843297))) (.fork (leaf 108311895646339) (.fork (leaf 81923079708803) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4235779) (leaf 13422362691))) (.fork (leaf 548923) (.fork (leaf 54430590853123) (leaf 54430456635395)))) (.fork (.fork (leaf 98) (.fork (leaf 13422362683) (leaf 13422518344))) (.fork (leaf 8255332411) (.fork (leaf 8255332443) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 61029808365639) (leaf 876496006111077417330701516834))) (.fork (leaf 62129722662957) (.fork (leaf 111225898279995991730552880) (leaf 4358499)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4227397) (leaf 4366867))) (.fork (leaf 4342019) (.fork (leaf 110511187435657) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 35737953542185) (leaf 89464347826477860678582280))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 61029808365607) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 98531217821735768159698950) (leaf 35737953558569))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 59930162520101) (leaf 59930162520133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913040483) (.fork (leaf 4260167) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4227365) (leaf 4268551)))) (.fork (.fork (leaf 4243715) (.fork (leaf 62126769446953) (leaf 68727060930661))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 67626341195803) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 86321931657349) (leaf 95117487743109))) (.fork (leaf 66528037642341) (.fork (leaf 66528037642343) (leaf 96218610196615)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129856897103) (leaf 99135754527527676485877768))) (.fork (leaf 114912858316945) (.fork (leaf 55530236715013) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 128108608430249) (.fork (leaf 127004935774343) (leaf 4473315))) (.fork (leaf 127005338443943) (.fork (leaf 4407727) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 4506027) (leaf 4522395))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 4260209) (leaf 4243757))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 81000833945388945089052676) (leaf 90671650296583557193433100))) (.fork (leaf 4227337) (.fork (leaf 4211043) (leaf 469803011)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 129968307114532419996532878) (leaf 124527476834463938610626700))) (.fork (leaf 106115557073053) (.fork (leaf 121510062301381) (leaf 140244250521373594172883144))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1974385)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 131405666967751) (leaf 112711552868493)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 4489681) (leaf 4440477))) (.fork (leaf 4407687) (.fork (leaf 4456873) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 95119098552453) (.fork (leaf 66528440279095) (leaf 129361999467265690067828876))) (.fork (leaf 4440493) (.fork (leaf 4456849) (leaf 125906229469349)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 4243811) (leaf 93696104730989123407855654))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 95119232770189) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 4260191) (leaf 93089501971846011145191444))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 1252872095844639916863203786938) (leaf 141304224751809)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4334095) (leaf 792320313167227029817276104736))) (.fork (leaf 4309361) (.fork (leaf 90673421238059478307651596) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4227393) (leaf 1109271653573455062324326301856))) (.fork (leaf 40133852209157) (.fork (leaf 40133852209159) (leaf 136903761928345)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 152334099125939478508273848) (leaf 4489723))) (.fork (leaf 4424185) (.fork (leaf 134705544192165) (leaf 118208171548823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227425) (.fork (leaf 20341569134595) (leaf 4276521))) (.fork (leaf 4292977) (.fork (leaf 89464347826477860678582308) (leaf 22541666164741)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 4292929) (leaf 53330676293657))) (.fork (leaf 114912858284177) (.fork (leaf 119311441666201) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 4260151) (.fork (leaf 4210999) (leaf 4260137))) (.fork (leaf 100615985504407) (.fork (leaf 136905775308983) (leaf 4407803)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 99516339658901) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 4227449) (leaf 140204444672183)))))) (.fork (.fork (.fork (.fork (leaf 139104933028069) (.fork (leaf 137825513366366805143617672) (leaf 128108474425541))) (.fork (leaf 118207768879239) (.fork (leaf 131781917195880447467733140) (leaf 17248559293)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 4440501) (leaf 16308944950))) (.fork (leaf 16308928564) (.fork (leaf 138005018599603) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 100067638165556) (leaf 136905641205941))) (.fork (leaf 4424137) (.fork (leaf 91277957943850287122137102) (leaf 4210991)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 129363770408741611182047372) (leaf 21441080778755))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 139035177109789777520525452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601378972) (.fork (leaf 4276601) (leaf 106115557138589))) (.fork (leaf 17043571204103) (.fork (leaf 100344827939109294114947084) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4211019) (leaf 4260193))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 106114751783081) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 62129454243881) (.fork (leaf 90068884532267569981440010) (leaf 4210987))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 99740291233316286277107722) (leaf 4211023)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 103972048106303450790821912) (leaf 4325659))) (.fork (leaf 4309291) (.fork (leaf 35738356211743) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 29140078370853) (leaf 35738221977645))) (.fork (leaf 39035280089091) (.fork (leaf 68727060930605) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 68725987057741) (leaf 129968307114532419996565646))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 4227345) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 129363770408739961713229964) (leaf 90719709601923))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 42334217805837) (leaf 4243741)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 112713432342661) (leaf 4440525))) (.fork (leaf 4424141) (.fork (leaf 106113677893777) (leaf 106113677910161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (.fork (leaf 4456911) (leaf 4407759))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 113812943986823) (leaf 1286173)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 1171471) (leaf 84628054252200188107194376))) (.fork (leaf 15944596496389) (.fork (leaf 56627600613383) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 24741763391493) (.fork (leaf 24740957921293) (leaf 24740152582149))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 4276579) (leaf 4342033)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4292881) (leaf 110511187370119))) (.fork (leaf 110511187370117) (.fork (leaf 15944059559941) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 52228882915351) (leaf 84628054252200188107210760))) (.fork (leaf 106113677861009) (.fork (leaf 139639713815582235803861190) (leaf 118211393167559)))) (.fork (.fork (leaf 4276505) (.fork (leaf 106113677893785) (leaf 106113677910169))) (.fork (leaf 13745036271623) (.fork (leaf 13745036271621) (leaf 4456905))))) (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 22541129293831) (leaf 82209907429036952849072140))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 34638307680295) (leaf 62129856897071)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 68727732019293) (leaf 35737953443865))) (.fork (leaf 8246941245443) (.fork (leaf 93696104703966975552176150) (leaf 92487031319405306755432466)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1630279)) (.fork (leaf 68725987057693) (.fork (leaf 15772008494) (leaf 51129237069845)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 57731273482311) (leaf 111225898279995991998988336))) (.fork (leaf 61029271330831) (.fork (leaf 43432789811215) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 108807751456828358694338600) (.fork (leaf 64328477483107) (leaf 66528306077785))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 62129856946281) (leaf 68727597867109)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 4276569) (leaf 4243837))) (.fork (leaf 53332689936415) (.fork (leaf 100948774286038799349235726) (leaf 39033266823171)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (.fork (leaf 4260175) (leaf 51129237069837))) (.fork (leaf 4309323) (.fork (leaf 100949364644900102929432590) (leaf 4243739)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 100949364644900102929465358) (leaf 51132458688525))) (.fork (leaf 59929625468941) (.fork (leaf 68727060930637) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 57731139264581) (.fork (leaf 61029271330891) (leaf 100344827939109294114897932))) (.fork (leaf 40133315338247) (.fork (leaf 7147429601283) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 33537051025421) (leaf 4309265))) (.fork (leaf 4276585) (.fork (leaf 97926681115941660810297348) (leaf 37934560485379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57730333745221) (.fork (leaf 4243781) (leaf 129968307114532419996565670))) (.fork (leaf 106115691372719) (.fork (leaf 100617059377319) (leaf 79791760605869320014209030)))) (.fork (.fork (leaf 79791760605869320014209028) (.fork (leaf 4325757) (leaf 4309325))) (.fork (leaf 4227405) (.fork (leaf 4260201) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 15772074038) (.fork (leaf 80999653353768227677749252) (leaf 110512261177481))) (.fork (leaf 68723839311925) (.fork (leaf 4362592317) (leaf 4362575929)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 69826572574799) (leaf 79791760605869319544422404))) (.fork (leaf 11545476112387) (.fork (leaf 48929945329673) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (.fork (leaf 4440451) (leaf 40133315338245))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 37934023614467) (leaf 52232104534031)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 106115288719529) (leaf 106115288604825))) (.fork (leaf 109961363914776) (.fork (leaf 95669054717996) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 13422977096) (.fork (leaf 12953559201) (leaf 129363770408741611181998220))) (.fork (leaf 4522489) (.fork (leaf 152333840858011647692439736) (leaf 16308863020)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 142057860602721072089546902) (leaf 136905775440087))) (.fork (leaf 66526963769369) (.fork (leaf 13422911560) (leaf 16309092424)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698479688) (.fork (leaf 13423304776) (leaf 92918464454789))) (.fork (leaf 92918464454791) (.fork (leaf 13423370312) (leaf 17248559265)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 138001394393243) (leaf 91277957943850287122169894))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 151125025714356761367576756) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 99517413531813) (.fork (leaf 4424181) (leaf 148707174052606756505026764))) (.fork (leaf 4440557) (.fork (leaf 139639713815581685712470158) (leaf 134706081079523)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 131407143526567) (leaf 142057860602720521998090390))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 14698512460) (leaf 62128917192783)))))) (.fork (.fork (.fork (.fork (leaf 14698528846) (.fork (leaf 4456919) (leaf 4456855))) (.fork (leaf 35738356211759) (.fork (leaf 62126769446959) (leaf 14698332214)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 127005875314855) (leaf 1368103))) (.fork (leaf 136903762043081) (.fork (leaf 132386453901671256282251430) (leaf 134702322573461))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 131407143526599) (leaf 135805726941411))) (.fork (leaf 130306155323589) (.fork (leaf 130307497500845) (leaf 56629748359175)))) (.fork (.fork (leaf 4276553) (.fork (leaf 12644987756547) (leaf 84628054252200188107210772))) (.fork (leaf 4227353) (.fork (leaf 4362543153) (leaf 111225898279995991999184976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804250415303) (.fork (leaf 1957999) (leaf 1220629))) (.fork (leaf 1777753) (.fork (leaf 130307497681093) (leaf 1876069)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 12953575585) (leaf 1318945))) (.fork (leaf 1712209) (.fork (leaf 120900256599710839184916616) (leaf 1089541))))) (.fork (.fork (.fork (leaf 4440565) (.fork (leaf 4407735) (leaf 4407723))) (.fork (leaf 4407703) (.fork (leaf 1941613) (leaf 16980599003)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 1794163) (leaf 1794115))) (.fork (leaf 1794107) (.fork (leaf 1794083) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (.fork (leaf 16846119099) (leaf 138003407790235))) (.fork (leaf 138003407855771) (.fork (leaf 138003676356763) (leaf 2089087)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 12550783022) (leaf 113263388508236))) (.fork (leaf 1826911) (.fork (leaf 81605370651179753903570950) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 4362592289) (leaf 112161863598126))) (.fork (leaf 11677319187) (.fork (leaf 14227767355) (leaf 4292907)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4260143) (leaf 4260111))) (.fork (leaf 112163608428616) (.fork (leaf 4211055) (leaf 1155085))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362477601) (.fork (leaf 13422362643) (leaf 13825064979))) (.fork (leaf 106390194929471084095537232) (.fork (leaf 13690953804) (leaf 1531995)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 140202699514015) (leaf 1531923))) (.fork (leaf 113261375242286) (.fork (leaf 109962840309806) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 12550602776) (leaf 13691740236))) (.fork (leaf 1695823) (.fork (leaf 105014032031895) (leaf 122608365592731)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 134804600693310393056346270) (leaf 139101174472877))) (.fork (leaf 17114833147) (.fork (leaf 138430640403998419151503498) (leaf 103915460010125)))))) (.fork (.fork (.fork (.fork (leaf 1531939) (.fork (leaf 1531971) (leaf 14228021332))) (.fork (leaf 13825368142) (.fork (leaf 1532019) (leaf 13825065027)))) (.fork (.fork (leaf 1892455) (.fork (leaf 4522451) (leaf 4489675))) (.fork (leaf 4456895) (.fork (leaf 4424145) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 132386453901671256282251414) (leaf 118209782210711))) (.fork (leaf 16309190740) (.fork (leaf 91277957943850287122169870) (leaf 113263120072776)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 95667712540696) (leaf 13825957966))) (.fork (leaf 127007486189767) (.fork (leaf 4440571) (leaf 4456887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113039213249465437307715638) (leaf 98531217821732469624815622))) (.fork (leaf 56631493189671) (.fork (leaf 91277957880799342247591950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 109963242962996) (leaf 109963377180726))) (.fork (leaf 109962437656616) (.fork (leaf 136902151184565) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1515577))) (.fork (leaf 64328209031237) (.fork (leaf 42333143965709) (leaf 53330676293649)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 4227453) (leaf 4227433))) (.fork (leaf 4227417) (.fork (leaf 4227341) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 139105067245789) (leaf 139104127393965))) (.fork (leaf 135805324288227) (.fork (leaf 131407277777123) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 12550733864) (leaf 138001528610971))) (.fork (leaf 68727732019261) (.fork (leaf 4227357) (leaf 2072701))))) (.fork (.fork (.fork (leaf 140204444672231) (.fork (leaf 127008023060679) (leaf 142057860602721072089546950))) (.fork (leaf 112711552835717) (.fork (leaf 137826103698205960868233352) (leaf 4538825)))) (.fork (.fork (leaf 4555177) (.fork (leaf 127007083520135) (leaf 4473337))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 57731273482279) (leaf 125132013540254747425161358)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456863) (.fork (leaf 86441664369572614550765582) (leaf 42332338626565))) (.fork (leaf 4210975) (.fork (leaf 1105927) (leaf 42333143932933)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 128154696961127348041973896) (leaf 1990819))) (.fork (leaf 1925283) (.fork (leaf 1794211) (leaf 1532067))))) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124805644050563) (leaf 4538779))) (.fork (leaf 4555259) (.fork (leaf 91818818592899) (leaf 11543928876)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 13087637548) (leaf 2007157))) (.fork (leaf 9060786307) (.fork (leaf 14228283476) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 105015105872015) (.fork (leaf 4489665) (leaf 4407719))) (.fork (leaf 15504007363) (.fork (leaf 13087334531) (leaf 1597587)))) (.fork (.fork (leaf 1597579) (.fork (leaf 124808731320451) (leaf 124807926014083))) (.fork (leaf 124807791796355) (.fork (leaf 4407763) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 1532051) (leaf 1532043))) (.fork (leaf 139105067245805) (.fork (leaf 11544059948) (leaf 124806046703747)))) (.fork (.fork (leaf 14698578004) (.fork (leaf 1990803) (leaf 1990795))) (.fork (leaf 16309313731) (.fork (leaf 15772319828) (leaf 13423108168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 140202699579551) (leaf 21441483431939))) (.fork (leaf 30238650343447) (.fork (leaf 100066832859176) (leaf 35737953558553)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 12550848566) (.fork (leaf 12214951990) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 10201751576) (.fork (leaf 123318403422878472489566344) (leaf 85222285795459))) (.fork (leaf 85222151577731) (.fork (leaf 64328209031205) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 65425170161715) (.fork (leaf 56628540137479) (leaf 56630151012359))) (.fork (leaf 29139004497941) (.fork (leaf 53332690051161) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 8523849851) (.fork (leaf 42336097181701) (leaf 42336231399437))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 64325255864341) (leaf 35737953558581)))) (.fork (.fork (leaf 112434528969722038816768052) (.fork (leaf 35737953542169) (leaf 79187223900077411688054791))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 48932092846103) (leaf 48932092846089))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 94300641405253634983526424) (leaf 52232104534087))) (.fork (leaf 68727329300533) (.fork (leaf 66528305946681) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 30238247673863) (leaf 84626873552489231146975240))) (.fork (leaf 15944730714125) (.fork (leaf 56628003266567) (leaf 48933166948361))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65425170161687) (leaf 66528440393817)) (.fork (leaf 4362592313) (.fork (leaf 4276537) (leaf 4243829)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4243749) (leaf 4211063))) (.fork (leaf 4211047) (.fork (leaf 4211007) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4210951) (leaf 68727732084797))) (.fork (leaf 69825498701903) (.fork (leaf 53332555702301) (leaf 2080612379)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 65427854876711) (leaf 66526963769417))) (.fork (leaf 40134925950983) (.fork (leaf 31338833174537) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 14227767331) (.fork (leaf 92919001325703) (leaf 92919001325701))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 146893563953245979992965286) (leaf 4407783)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 14844279480323) (leaf 14227767315))) (.fork (leaf 67624193450011) (.fork (leaf 67624059232283) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627817787491) (leaf 942099))) (.fork (leaf 50033081294923) (.fork (leaf 66527500640313) (leaf 4260185)))) (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 11275624488) (leaf 13087719478))) (.fork (leaf 13087653934) (.fork (leaf 13087604776) (leaf 1275109379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61028197556239) (.fork (leaf 4358465) (leaf 4276489))) (.fork (leaf 4210967) (.fork (leaf 4342113) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 10200743947) (leaf 738254851))) (.fork (leaf 1990667) (.fork (leaf 1597451) (leaf 1204235))))) (.fork (.fork (.fork (leaf 13422362635) (.fork (leaf 11274616851) (leaf 110512261243017))) (.fork (leaf 10200743955) (.fork (leaf 11274616843) (leaf 6913024067)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 135804116066455) (leaf 548883))) (.fork (leaf 548875) (.fork (leaf 66528037642281) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (.fork (leaf 10201030680) (leaf 92369177608216))) (.fork (leaf 10201096216) (.fork (leaf 55530505183301) (leaf 25841275035655)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 4260169) (leaf 1335363))) (.fork (leaf 1204291) (.fork (leaf 1138755) (leaf 1597507))))) (.fork (.fork (.fork (leaf 10201292824) (.fork (leaf 10200834072) (leaf 11543273516))) (.fork (leaf 11677491246) (.fork (leaf 57730333745161) (leaf 4358445)))) (.fork (.fork (leaf 4342093) (.fork (leaf 1990723) (leaf 1925187))) (.fork (leaf 6644326435) (.fork (leaf 942091) (leaf 7718330403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718330435) (.fork (leaf 12214255635) (leaf 93694038668630720082395158))) (.fork (leaf 14227767363) (.fork (leaf 116561655005256) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 110512261111943) (leaf 110512261111941))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 106115691372703) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 4496351235) (.fork (leaf 4496334851) (leaf 12080021539))) (.fork (leaf 745507) (.fork (leaf 483363) (leaf 4496580611)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 113039213253971786519593014) (leaf 12214255651))) (.fork (leaf 12214558774) (.fork (leaf 12214296630) (leaf 4496384003)))))) (.fork (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 12215017526) (leaf 12215148598))) (.fork (leaf 11678146606) (.fork (leaf 14698111123) (leaf 12550627475)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 1302559) (leaf 1548349))) (.fork (leaf 57731139264549) (.fork (leaf 110510650499207) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 84628054144109948558278664) (leaf 1122313))) (.fork (leaf 53332287234073) (.fork (leaf 1646665) (leaf 11274616867)))) (.fork (.fork (leaf 2039929) (.fork (leaf 79791760605864921497911300) (leaf 106114751783085))) (.fork (leaf 11677319203) (.fork (leaf 11543085091) (leaf 6913024035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6778806307) (.fork (leaf 2348867587) (leaf 2348851203))) (.fork (leaf 1990691) (.fork (leaf 1925155) (leaf 1597475)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1138723) (leaf 54429248413699))) (.fork (leaf 54428711542787) (.fork (leaf 54428308889603) (leaf 1335331))))) (.fork (.fork (.fork (leaf 6107144219) (.fork (leaf 3959660571) (leaf 1946378251))) (.fork (leaf 84122371432583) (.fork (leaf 84122371432581) (leaf 43433863536647)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 12080341044) (leaf 57727112241189))) (.fork (leaf 4325683) (.fork (leaf 4260215) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (.fork (leaf 11677687854) (leaf 8523833435))) (.fork (leaf 1597531) (.fork (leaf 1335387) (leaf 1204315)))) (.fork (.fork (leaf 745491) (.fork (leaf 1138779) (leaf 745483))) (.fork (leaf 1794139) (.fork (leaf 53332690018337) (leaf 53332555800609))))) (.fork (.fork (.fork (leaf 1990747) (.fork (leaf 1990715) (leaf 1990675))) (.fork (leaf 1925211) (.fork (leaf 1925139) (leaf 1925131)))) (.fork (.fork (leaf 286739) (.fork (leaf 286731) (leaf 1925179))) (.fork (leaf 4362543137) (.fork (leaf 4362575905) (leaf 20342374440963))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593337380) (leaf 105785658223678075989245982))) (.fork (leaf 4211039) (.fork (leaf 37935634227203) (leaf 106114751766673)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 83418980732527781374738436) (leaf 61027123585063))) (.fork (leaf 125907571875973) (.fork (leaf 131177380490087439629828242) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 136905775440055) (.fork (leaf 113810124955783) (leaf 88859811120682653817520134))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 127008023109831) (leaf 134705812644067)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 4243733) (leaf 68727731888189))) (.fork (leaf 55528088969221) (.fork (leaf 126945623585573977877397636) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 14844950634499) (leaf 14844816416771))) (.fork (leaf 34638307581975) (.fork (leaf 20341837570051) (leaf 34636696870927)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 1253401) (leaf 83418980840616371454885892))) (.fork (leaf 34636696870935) (.fork (leaf 4260159) (leaf 4260119))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 123318403422882320981606548) (leaf 81922811273347))) (.fork (leaf 16309330147) (.fork (leaf 120900256599719085723467916) (leaf 69827243663455)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 125905692565637) (leaf 99135754527527676485877828))) (.fork (leaf 8389615675) (.fork (leaf 4276549) (leaf 114912858317001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (.fork (leaf 13825761358) (leaf 100344827885064449117683724))) (.fork (leaf 40134926016521) (.fork (leaf 139104933028021) (leaf 13825630286)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 88520417976457) (leaf 128154696997159993552978084))) (.fork (leaf 4489645) (.fork (leaf 4456953) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 4424117) (leaf 131779851142528144019587220))) (.fork (leaf 11275493416) (.fork (leaf 12080799796) (leaf 136904835670185)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 12645390409731) (leaf 116558433779736))) (.fork (leaf 136903762043033) (.fork (leaf 113643749955258445950943320) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 68727732084845) (.fork (leaf 4496449539) (leaf 2348965891))) (.fork (leaf 112160387203096) (.fork (leaf 10201686040) (leaf 13087473688)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 16308699160) (leaf 10939990040))) (.fork (leaf 1925267) (.fork (leaf 16308830248) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 1990843) (.fork (leaf 1925307) (leaf 134702322458773))) (.fork (leaf 17248559281) (.fork (leaf 12953460897) (leaf 12080734260)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 94018647187587) (leaf 122606218076311))) (.fork (leaf 4456927) (.fork (leaf 17114816699) (leaf 12550660251)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550832180) (.fork (leaf 14698315828) (leaf 83022322917507))) (.fork (leaf 122609976598687) (.fork (leaf 4358521) (leaf 4342041)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 13422362659) (leaf 13422714952))) (.fork (leaf 11275231272) (.fork (leaf 25840603766799) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 15771959336) (leaf 39034206347267))) (.fork (leaf 4227349) (.fork (leaf 12080078900) (leaf 1335355)))) (.fork (.fork (leaf 1531963) (.fork (leaf 12080021523) (leaf 1335315))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 1335307) (leaf 1925235)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (.fork (leaf 90718904295555) (leaf 17044242358287))) (.fork (leaf 48932092846101) (.fork (leaf 69823350956087) (leaf 53332555800657)))) (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 89462576903014139050622984) (leaf 33538661834773))) (.fork (leaf 29139809902597) (.fork (leaf 62128917192721) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 61029942616163) (.fork (leaf 48929945346069) (leaf 4211015))) (.fork (leaf 4260113) (.fork (leaf 14228611156) (leaf 14698250284)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 116559775957036) (leaf 11678277678))) (.fork (leaf 1335443) (.fork (leaf 1335435) (leaf 13087703092))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34638307680279) (.fork (leaf 1237015) (leaf 4227381))) (.fork (leaf 48929945346057) (.fork (leaf 34637770743823) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 35738221977629) (leaf 100344237589254090412032012))) (.fork (leaf 65427989127267) (.fork (leaf 4309251) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (.fork (leaf 116560312827956) (leaf 138003542139035))) (.fork (leaf 1990851) (.fork (leaf 1925315) (leaf 1794243)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 98416693764227) (leaf 7718363235))) (.fork (leaf 4424073) (.fork (leaf 4407711) (leaf 14228414548)))))) (.fork (.fork (.fork (.fork (leaf 14698217512) (.fork (leaf 66524816023577) (leaf 116562057658446))) (.fork (leaf 116561923440716) (.fork (leaf 134705544192197) (leaf 116560447045686)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 1482805) (leaf 127550160255335989672951942))) (.fork (leaf 139101174472885) (.fork (leaf 122606352326811) (leaf 4473299))))) (.fork (.fork (.fork (leaf 15772270670) (.fork (leaf 138004481728715) (leaf 138004750229731))) (.fork (leaf 51131384569883) (.fork (leaf 4227445) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 13691805772) (leaf 124808194449539))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 139639713815582235803828366) (leaf 4407791)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 54428443107331)) (.fork (leaf 4260121) (.fork (leaf 4260105) (leaf 106115288703145)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4325657) (leaf 137826103698209809360273604))) (.fork (leaf 12214755382) (.fork (leaf 12080537652) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 12953575609) (.fork (leaf 12953526433) (leaf 12953526449))) (.fork (leaf 13691543628) (.fork (leaf 128106595147973) (leaf 16309141582)))) (.fork (.fork (leaf 113261241024556) (.fork (leaf 15772254284) (leaf 138005018599635))) (.fork (leaf 1810525) (.fork (leaf 139034586759936223286427788) (leaf 138430640403999518663131274)))))) (.fork (.fork (.fork (.fork (leaf 4538829) (.fork (leaf 4407755) (leaf 4555181))) (.fork (leaf 128106595147913) (.fork (leaf 128106595131529) (leaf 1351717)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 138001260109979) (leaf 4538839))) (.fork (leaf 4440531) (.fork (leaf 4555191) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 124806583574659) (leaf 1990875))) (.fork (leaf 1925339) (.fork (leaf 1794187) (leaf 4506089)))) (.fork (.fork (leaf 4424169) (.fork (leaf 15504007331) (leaf 15369789603))) (.fork (leaf 13087563907) (.fork (leaf 153543024963568506460930236) (leaf 139104127590605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292959) (.fork (leaf 118482109776551452418818180) (leaf 91818415939715))) (.fork (leaf 17248559295) (.fork (leaf 140200686117047) (leaf 4473267)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 122109330011296305306026116) (leaf 4424093))) (.fork (leaf 4424085) (.fork (leaf 122109330011298504329281668) (leaf 143871470702081848601379020))))) (.fork (.fork (.fork (leaf 4424157) (.fork (leaf 1679437) (leaf 4276501))) (.fork (leaf 106115288703129) (.fork (leaf 4276599) (leaf 48933166964805)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 43435608825863) (leaf 56630151028807))) (.fork (leaf 4243813) (.fork (leaf 113261777895476) (leaf 112162266251316)))))) (.fork (.fork (.fork (.fork (leaf 98967589650476) (.fork (leaf 16309346531) (leaf 15772057652))) (.fork (leaf 112162400469046) (.fork (leaf 4522419) (leaf 14227824724)))) (.fork (.fork (leaf 1384489) (.fork (leaf 128759233702948603344208010) (leaf 4489643))) (.fork (leaf 134702859460787) (.fork (leaf 111225898279995991999184944) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 57727112224777) (leaf 105015105904807))) (.fork (leaf 4309321) (.fork (leaf 61029271330887) (leaf 62126769446929)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 1450033) (leaf 113643749955258445145505848))) (.fork (leaf 69827243728991) (.fork (leaf 17114816731) (leaf 1794195)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825564750) (.fork (leaf 1925259) (leaf 29138736029701))) (.fork (leaf 17044108140551) (.fork (leaf 10671595675) (leaf 17114816755)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13825064995) (leaf 4210959))) (.fork (leaf 13690830915) (.fork (leaf 14698111115) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 13087367299) (.fork (leaf 113260972589096) (leaf 116008879808643))) (.fork (leaf 134702859460773) (.fork (leaf 13087432835) (leaf 66528306044981)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 95668786282536) (leaf 94569274638376))) (.fork (leaf 128104447402149) (.fork (leaf 81605370723237347941498886) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 13691412556) (.fork (leaf 139035177109791426989342860) (leaf 16846250203))) (.fork (leaf 94568200896536) (.fork (leaf 123318403314792081432674440) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 79791760533807327459983364) (leaf 127550160291368085293949090))) (.fork (leaf 130307766132963) (.fork (leaf 128108474425509) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 4424133) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 23641312026627) (.fork (leaf 4456871) (leaf 13745439023113)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 30239724216359) (leaf 40134926082057))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 131407143362735) (leaf 126943852662114104741478532))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (.fork (leaf 108312969388163) (leaf 130307497681061))) (.fork (leaf 15369789635) (.fork (leaf 53332690018385) (leaf 13087318147)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 126945623585576177102004386) (leaf 112161729380396))) (.fork (leaf 140203773255855) (.fork (leaf 4440573) (leaf 136905775456441))))) (.fork (.fork (.fork (leaf 100067101294636) (.fork (leaf 113261912113206) (leaf 109412615250051))) (.fork (leaf 24740957888517) (.fork (leaf 136904835801273) (leaf 130305886871749)))) (.fork (.fork (leaf 1433647) (.fork (leaf 1417261) (leaf 12953559225))) (.fork (leaf 17248559289) (.fork (leaf 1564735) (leaf 140203773452495)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (.fork (leaf 4440469) (leaf 4506001))) (.fork (leaf 1499191) (.fork (leaf 61027123585067) (leaf 61026049810471)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 66524816023605) (leaf 66524816023607))) (.fork (leaf 42334217674757) (.fork (leaf 140202699579599) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 65427854876743) (.fork (leaf 13690830867) (leaf 11543085075))) (.fork (leaf 13690830859) (.fork (leaf 1138747) (leaf 1138707)))) (.fork (.fork (leaf 1138699) (.fork (leaf 101716168335525) (leaf 12080021515))) (.fork (leaf 11543085067) (.fork (leaf 68727597867061) (leaf 2023543))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 483347) (leaf 483339))) (.fork (leaf 67623924949019) (.fork (leaf 11677425710) (leaf 11543207980)))) (.fork (.fork (leaf 1597499) (.fork (leaf 4260217) (leaf 98966247473176))) (.fork (leaf 4325753) (.fork (leaf 79790579942186610048679940) (leaf 4309257))))) (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 1597459) (leaf 11543470124))) (.fork (leaf 1204283) (.fork (leaf 1204243) (leaf 4362575921)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 3959644179) (leaf 738238467))) (.fork (leaf 11677319179) (.fork (leaf 4424069) (leaf 13691347020)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 10939883651) (leaf 1946378259))) (.fork (leaf 10939949187) (.fork (leaf 2080595987) (leaf 96218744414351)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 67623924883483) (leaf 14698373275))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1613893) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 942171) (.fork (leaf 135804116164807) (leaf 135804653068487))) (.fork (leaf 13825065019) (.fork (leaf 13690830907) (leaf 4456959)))) (.fork (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 4292909))) (.fork (leaf 69823350956079) (.fork (leaf 14844413698051) (leaf 12080144436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (.fork (leaf 57728185999369) (leaf 121509793849541))) (.fork (leaf 113811198697607) (.fork (leaf 4424189) (leaf 4506083)))) (.fork (.fork (leaf 942139) (.fork (leaf 62129856913457) (leaf 10537361547))) (.fork (leaf 9329221763) (.fork (leaf 1597555) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990771) (.fork (leaf 1138803) (leaf 16309313699))) (.fork (leaf 4292941) (.fork (leaf 16846315739) (leaf 140204578889919)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 9866109059) (leaf 9866092675))) (.fork (leaf 10403078283) (.fork (leaf 3959676955) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 11543666732) (.fork (leaf 12953575601) (leaf 59929625468997))) (.fork (leaf 69826572574823) (.fork (leaf 57730333745223) (leaf 83572547584016)))) (.fork (.fork (leaf 109960827043856) (.fork (leaf 140244250521373594172883088) (leaf 16308633616))) (.fork (leaf 13087408144) (.fork (leaf 94567664025616) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 14698020880) (.fork (leaf 12550537232) (leaf 43433863667727))) (.fork (leaf 95667175669776) (.fork (leaf 114912724033677) (leaf 100065222246416)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 66528037642313) (leaf 43432789794823))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 4440549) (leaf 119311039013061)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 88521357615255) (leaf 119311039013063))) (.fork (leaf 103915460059277) (.fork (leaf 140244250521373594172850320) (leaf 149311710749391465442230478)))) (.fork (.fork (leaf 4440541) (.fork (leaf 140203773452463) (leaf 92368640737296))) (.fork (leaf 10939924496) (.fork (leaf 9866182672) (leaf 15771762704))))) (.fork (.fork (.fork (leaf 9663963152) (.fork (leaf 9664421904) (leaf 125736550106432867944038544))) (.fork (leaf 4456865) (.fork (leaf 98965710602256) (leaf 125906229502117)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 9664159760) (leaf 9663832080))) (.fork (leaf 9663807499) (.fork (leaf 9664618512) (leaf 8389615731)))))) (.fork (.fork (.fork (.fork (leaf 69825498701855) (.fork (leaf 10671579283) (leaf 127008023044231))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 139104664461493) (leaf 100617059360903)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 61026049810447) (leaf 136905775554777))) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 4309293) (.fork (leaf 42334217707533) (leaf 122109330011298504530632850))) (.fork (leaf 4292975) (.fork (leaf 2080595979) (leaf 6107160603)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 147498100659037338362216616) (leaf 136352864600136))) (.fork (leaf 136349106503696) (.fork (leaf 136350717116456) (leaf 136353669906516))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981323) (.fork (leaf 16643981371) (leaf 16643981347))) (.fork (leaf 16643981379) (.fork (leaf 16643981403) (leaf 136351522422836)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 136351119769646) (leaf 136350985551916))) (.fork (leaf 136351656640566) (.fork (leaf 16644989048) (leaf 16644923512))))) (.fork (.fork (.fork (leaf 16644595832) (.fork (leaf 16644137080) (leaf 16644202616))) (.fork (leaf 16644333688) (.fork (leaf 136349643374616) (leaf 136353133035596)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 16644792440) (leaf 136353267253326))) (.fork (leaf 16643981331) (.fork (leaf 16643981427) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 4473321) (.fork (leaf 15772459235) (leaf 65425170161703))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 140204310323415) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 4407799) (.fork (leaf 106115288719513) (leaf 33538124849165))) (.fork (leaf 4555241) (.fork (leaf 4243763) (leaf 4243755))))) (.fork (.fork (.fork (leaf 22542605918217) (.fork (leaf 10537361555) (leaf 120295719893927177397289094))) (.fork (leaf 4456847) (.fork (leaf 113643749955258445950812216) (leaf 4292877)))) (.fork (.fork (leaf 53332287299617) (.fork (leaf 131404458746027) (leaf 128107668971721))) (.fork (leaf 139105067180253) (.fork (leaf 140204578889951) (leaf 113813078204559)))))))))))) (leaf 698225385127853240133640929290))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1841051081a04108206410f2082b441842058101688710439a20cd08123c007c00c502438e0081a8412421aa10150872840175002781808009c3a01023f8e0081002047704d1011bc3504082204410340818420467030100408017c0f020681074082a043502088102e083b0431a20d4100e082342045f1f0100bf82e440f8200d10fa8832420457012307a84089e1a820441051081a040c821d510610806ba04470a01019081d4436a218a102008087e3942021b8d5081a82042f1a810dc8805fa042705510107c2d44388200228105c0d44314102078220828840d0206410ea88308402fe0d5103e04080e3a020d4106208154412c2198080ffc314433c2016b80b58654203f71f910cc0407de124202a080f9c254402a209210e3080a84162200ba80f7c79441ca20d4080f5c130403cf1c110dc04078e0ca201df800881e0203b70a010d2886a4413220a51049081804380218510cd08074e04a21c5102004075e03ae0c510230861441242060106f081144017501d785008075c01760de10e50824843542046103508074a03af0a01015081144124206010e008614403a70401042886682039f092100284072e12420a9106f081a44017501c78fc88350203871d110188806fe110201bb847081602036f0291066082a440d2101b38f20826040d021a8103c886e44035f017f03e0406ae0602008100d58220432820a810075c03ac1a8101ab81808020403361d910e408028c1102082107c8816043c820981034086a040f221b9100d3c05fc172101a382c080e443301019f8cb08644203371d91001f4065e1b22059102004064e02fe199080c7c0c84132201910490871841bc21e910f708628413c204a107484062e0d2201878d4882a44052101838cc08058401ed017f8f808724407820c9080bdc12443121001f800f8638202cf01670448403ce01020881009f803ca02ef06810f40403ce3a02008104408053c012218e1010882104350219010f888060407c20f110079405ce0e221b1080b7c0a841981016b8e3087b8202cf1c6105884058e06221d1100a54057e0216058080adc6a0431c101578e8087a041a220681042081d040a22198103f08644202a709110c504053e060200810088878440297058100a3c220402870e41032082902026f03010e808204434420c810d208384405020681042086a043c82061103a08338400821a11074082844026605810108804da027f1e81009dc1a04150101378c8081e04025e03e10e08866043fc20341060881042026703010e808204434421961005386404370206210008805843fc2198107f081f8437c1012f8e808640417c203e101708660202571de104f04049e1d021b808091c6284023f092106f04046e3802092102f04045e33c201e10e6082782007f003f00894028e06021d01054086384148206810d40819043d02044100c083904014501138180874043482028100a081a04350209410f2081d041d021b410051c16041a820c4107108028a021f1a4102104042e3c820107834086902020701e10660803fe3dc21c610770403ee330206e10d708250415c100a384b08028a01ef1d0103a08338401e7198101708738201df0a810075c1a04088100e7834083382007f1a41001f8038e0d020740806fc1384110100db8540863840d021a8102208060401af0d410069c0d04330100bb805d80c82019f0b610c504032e11c208808063c0204310200e10440402fe140203210fb086d84017e08a1020083d84314100c383b0800aa017f03210e0081a8412421aa1009080a8439421b6106508330411421fa10c50402ee19420cc105b080d84314100b78eb08108201671e810057c1a043c8100ab8190835840ac218a08053c740432c20f810c808258402c219808051c660415821900804bc08043e421e6107308198201171a610c504003e140203210f5083a84001e0a6100458025c08021c010130838040d4209210e308180435420c61023080484054218610430868043942008f0049803043e82009f865083304013600610fd083e84009607a102d086e84174203a10ed04026e064218a106d081684334209a100d04025e140203210f5083a84001e008b0200870041c0206a104908180435420aa1009080a8434021ca10047803043e820ca106608014c094200930c50822840142004a8049c08043e420f21039080002011f02010d9082c840001008b850080c843a420d210290864840006004b049080482010f03010043831040b821b410d40825041d0219c10dc087884118100878180838840c4200838dc0801ac1181007f81808740401021a2106a0811040b821b41051081a043502094103208790404421c21054083a0402820c2102c08720408421821041086e0432020881001087f041f8207c10de082f0407821dc0803dc74043702078106c0801de1b8219808039c0c0400e60d4102e086d04350209410740867040f0209c10f60401ce06020b4100e0801be0f021ec10035c3a0400cf1a8107604018e010206c10d608220200bf03010f40811040f020b4106a04016e3c820981034086a043d02044100c08015e1a820c410e8086e040f021d4105608660200a702c10e6083302009f04c10c6082302009700c10fa083d02008f03010040800ec0d021e4103a082a040b02003f0e408010e048205410440400fe06021d0101408050435020941074086d041a820c4105a080d0432021d410cc0400ee060204410d208350439020c8102a08650400660580801bc2504028100338040879041c82068103208690414821c81012082202005f1d810e2083104010204410c2081a0410820a810020822043f020f808015c0c043a0207810dc082e04070200278ec083604004705810cc082604003f1a8100c04006e01021e81074081a0435020a81014087204190204810c4082202002f00810f8083c040e021b0105804004e06021d010680814043201000f850080804120201010f00810040017000107008001e0c021a008001c280404021c010600810041002) (ReplayFast.packedGroup 6 0x2e7817381602098706810d4086904130218e10e40812fe0b0208210440412ee339209c90c80412de329201c88259c2a04110104af834081e420957030b0c804129e1c621ec907644128e32921ea103644127e35920ac901644107e1fa20a9103488107a09371d6102c04125e140203210330873241d121a09077087184109202310f44830c403120493866483e22091f1d4906a48132208ef032101c48762431420de10490801440542041f0684811da09170a010f0480d0c080218c903584121e3c8208c903408210401921f110241c2f443e921ab0823fc28040d6205b107a481d2436910173850080c8407420b6105a483424088e0c090c508762412120ab1028480d243a920d49018480a240a92194904a487fc408c61de100a48792402e5047b833081c2413120c310324808c4349209210e3082a4418020e4905248104a08ef03210ec4862841bc20921032482ac4066200490239c198413121e888237c080418020ab1033081c24131200010f4482e24349205090235c2a441491046781248778438910463862481124084203fb0c244117e140202010190830041d121a090770871843b620849011882ac40cc203310cc481c2400920189000080c240b62045b8fc483e2208af0a310e98837841a6203f68229c2804040203210028868c40fa20fd10490871840c020a910e008300414621d3106f086c240f121b890348834c40156057101fb8362416c20d090200804243e120909078481c24000203df05c481422089f0a01019080e243b1218a106f08728412421aa1075881a8433e2057106c48112e0b1204008223c0c8416c20d090c508062408870ab10cc4410fe1802043b8000810de0e120433855881982085f0201019081c24131200010d00818041ae218a100c4810ae15621e888151c080405460709000083004084f09210211c0a84083f0e890d0440a8e0cc206890d4486824151203d781eb80a820537028900f04105e06421a090104862841412041701c58098405360e00820bc7c84082e08890e30872240546041b85f88198205470201038480a8a082f02010298832241a620709024482a44366202a38000862240545029b8e308180411120089014d4104e0402000101ef80c24081f0407019840fde07ee03208205c2804040203210e008300414621d3101c5810041a6203ef0f8483c241dc20451029881c2438c2060105b080f7c00021b09058486284066203090d30814243a120b308203c0c841a1205090c8482424021103438500808043c120e0901a14100e0c1203ff82048198207f70107067040fde0a621a09050480824314103f38eb886a8406e203ef81908328419820b61004540fae0402033101f3c702434e103e38d588302207bf0201060080f6e08120000814fc234411820809000483284053e02a081e5c0f2c0d6103d78490874c207a71d0102c087904130206810d4081104030201fb80fd83502079f1ff107f84035e06021d0102e8867040d0209410f2081d04368200d702c040b3e059e1c0081e5c1fc433e1039b850087004080202cb03f880e6a078f030105d883884078708c1062080efe338209410da040eee37e203b7816780c9a076700af02c040ebe17e2033081d5c0fc40b010383802883f4412420a9106f081a44070501d380e982802074f00010003c001c1ae103a38ef88022a073f0df102f840e6e33e2039781b886a843ae103938500827c403e2040081c7c6ec410821ef08069c034c0b0100e3807180c2a07170a01077881bc4080103878d7882bc433010383805580b2a06ff08410c2040dee0a220841070840d9e3d820367023840cde00a2092106f08082c066d03778c7880dce0c0202f081b7c73c419e2036b8f6080d9e049e187081b1c0a040841035f8ec8813c405ef0073017b40d6e1fa20357854881a440595035385a883102069f0ac106a040d2e31e208f1007840d1e06021c81021080c443ee2058081a1c00041ee20400819fc0c040ee21b7102c040cde064207d107e88180415221851034880cda0677032105b8875c40c021aa10c2880dc4066f19a103d08330419420da10199c3e843141032b8eb880caa065f0a010100837841ae21ca104908180435420eb10d0081a84065705710358865c412e202828193c280406421c0106f080b2c08a206010c2881e84334201710f388100406470e710c5040c7e00a20fd1049082a441bc20691018dc082c059503178000819c434e103138638811c2061f02010e80829c407020dd10cc0809c438e200008185c0c2c3a0103078e8080c1c17020c710238861c410e20681042087a0400e2002b0185c7ec41f6219808183c0c043a0202ff001587ec41f6200270cc081d04030206810d4081ec4130203b10181c2ec40b0102ff818087a041a22068104208790437620581017dc2ec43b0203b0817bc0c0400b6008702c040bce040202a107708248438c20c010ed880b5c00020db102d840bbe06020e210cd880bae136201b10f5840b9e02221c808171c24841d6206b0816fc0044356102db855880cc205af02010158872c4000102d3860080b3e124202a10165c32c4198102c7866081e8405870451030086142057f04b1002540aee316208b10d4880ade13220a510490818041bc21851010583142056700b10157c09dc08a102ab810087cc4132201e10d48824c41e620731000082a44366102a784908264205470b31019840a7e12420a310e9880a6e1a620530814bc248438c219310f7080a4e126219e08105c0c840262020a8147c72043c620e31031840a2e38c202308143c0144346209210e30828c404621c31061840a0e000204310200409fe039e0de080e5c014403960fd0813dc60c437c102778300820c204e700310fe8409be0d22026b854883f4204cf060103e84098e18a21bd103d04097e0fc20bd0812dc0f44390102578490877441ba1025384608093e0d0205d08109c08bc02fe0b910ce882742049703010e80802043e0201d10f6883b440da21ad101258350404260c408125c0c040882)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa010190816c433120559022d416ce140205b30190416fe01e2070902d3416ee0642195904ac805643cb20e5903648196434b20a5900e9866840f420751012c862820b6f03190e2c416ce07420c590298811640962185882d7c7844390105ab842c80162032709690fcc81a0410821e9907cc8064a0b4f02a102b78163e124203de82afc02ac01620fa901f74167e0b36038102c5819440b461b8107d88167c0abe058f026387b04009e079902954157e060205d10f7881a0410821e410cb4814440b02011102af4167e0b3e1d0082d1c7404382203e102cfc3ca43232198082cdc02a437321ae90ecc8165e061601ea82c9c13043701058f82c781aa43b31058f83548162e0fd2002904148161e061600c28173c0c040e820181034086a043482098101734160e0a661d9105cc800440731057f8190869840a360cc082bdc2ac40add0577816b803c20aaf036102ab415ce0be2189082b7c0a840d2209210548830041fa202d70198415ae05b60321002883f4412420a9106f081a4431421d8901b087ea20acf0ab1074480cc404de1fa882b1c32a4083d055f8e8087c04002206510dc082724322202290370414ce3b320011070c4110e32621dd10314836620a271c290185806a4095f04af03a04155e3b120cc0828bc16640a8d04bb800c80b5c09760ca08265c6664133105478180802040a8e04cb028b8160408d21e4104648260403320681042086a0412821a410f4c83a6412520791034c821c4115201810d4c86e4415321c8102108140c029e01290f0886aa416520aa9014c800843f82055702898156e0cd202c1073481e043822191901854144e3a02051302ad8110c113205330e4c4156e3a020c99024c814ce02fe030b0c808704407c21f19078c8660433221d1906944144e0a321899040886884088608990185864040f021c1102894155e3a0208110d108026402fe030b0c8081e04382203e10f8c83c64330219910e8c834a40a2706a90ff04110e3e0204430e08864043852030b0289806a208871d010f8083c6408860557038c878a436321c91018586644163203190e8c834643651053f849081ea2097701f706004155e0aae0519025d82ba432320ca901d0814fc0857041f016d414fe10221a210d34869440f0209190ec887f820977017f0714806a20aaf1d010f808155c09760119029f8786209770de9025d80c840856054b0299862840ab6047103288698434121fa90654876241c31055b830c86ba4195203610d04414ce1bc209210028814ca0a970321000c80b5c34120ca10d00808240c020d710c50412ee0976054a82abc74043e021a190c0c814fe1922030b029f864041432055381f0866020977042b0d30812ea085702a103488248415220c0107e880b5c0a650443810087c843cc20e61010c870641832041901858141c3fd21900825dc152c1bd204bb02f486064195204710328833043b120818825dc0c8409761a69000c80b5c32020cc1060087fa43b12018904908143c0c920442825dc0c840a6600510d188248438c20a3107f4808c4386204bb0654833043b12018902158143e35d207e90328811c20a5f0921002880b6a0a9703210c508378416220d710490871840c0200510df482fa407d21a010ef4837a40c52054b01d0817a433d202d7016d4152e140204bb0654814cc056209e9016b807a43dd20ee88299c03c4066206e90558814cc35d104bb8f8082ba405d21ce906484151e06021d01004087c0419d204e90c74823a401d21f6907b481da436d20b6901b4875a40a8e1a41070880a04028204bb0340821043502094106b4879040ad219690670825a430e2022100208144402d20a1102e4816043cd219610088839a4320206690d34870a414d209c902788644404d206e102a5814bc0a1e1c69029d874a418d206510234806a41f0200290c348153c0aa608690034834a20aa70a010190868243f520fa901c4862841bc21ca1049086a840f5206a10dd4869c41752040082a7c2804064202a10228824840c021c0106f080ea4080218a106c880e243b521b6082a5c02041b5205a9029583e0409c20be10cd4826a403520e290f5486ca41d5207288287c20443442052f0ff081aa40a7505478180802043902042102818053c02221aa9055482ca43f82002101548160439520ca9025482324108218a90438822a41a5200a90f9480e840a8e1c11079483a24341202a10490864c43ba2050e82a3c640409e207290d944150e06021e81074081a0435021e41014080b9a0a7f00810297814cc16520420829dc0c04010203290f08800cc39020581014080504097619610d40825043a520e8102e4864040a6f1c2905c8414ce060200810295814bc39020421008887f040b020d2904648210410e1052f840883844097608410294864a20a57008100a78220439020527808382a020a47005101508198413121a08825dc0c0434820e11014081a0410821a810f20814441d0205810cb0804440975051f81908682416c20ab10c508146e12120508828bc0c0401021f010265816043c8206810d20824a40f221c8102108053c02521e110010806cc1b9205138f14838a20a1f06290d144142e3862092105184141e064200510d188248438c20de101188628406c20c308265c74043e0219610088872041c2204cb0420828a4045205110c884140e3902042102708053a099703010d2080a040d021a810f2081d041d0204ca827fc02ac0ac20de1049082a840c9204fb87c487a2209ef1c2903e04137e13020e410d408190409bd04f38ca4830a209df030102148652430520829001487f241f9204eb82c08139e3c820981072081a043502064103c88137e37220a41026f4138e015607c900e7c3784039e0330826fc02043e0201b300bf86f2407920b91026dc220409af00d106484134e01021f01011082a043aa20bc90440805fc07921e1106488720401a2014105c88133e128205c88265c1604061619610c804131e060200810f80807443da21dc906e481e440b92068104a0879040282) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6810e48809e40c8d04b38040869040d3606810de4812ca0d9f030100408758409c20581044080e44150201770c8041b2e1e621c79023c813220d8f00210440417ae0102074100c0864e40d021a81032081e4431c2053902f541b0e140219590f2c831e41e6204790264820e430f21e488353c0c843142010906f08248436b1065b843c8660203ef0159026f414ee15620661019881ba40e120469035d81a4c05b203d1029d4037e00f20c90829dc05640a7604b7027981adc1f7204ee835bc65243f71053b829d838e40c721a39035b414ee01021f0107dc814ec0d2f07b90f6886ee41772069702e9414ee077206b78180802043e0206b70351c24e43b720db90f1c81a8c390203c90d2083844028206810420825043aa2051102e48324402fe1b1905c8816e4360106b78e8080c843e0206b70514808a4337209b900dc87ae41052053b006f80a643142020904848682403ee065a806fc0c040d0e0d3901f882d0408421a4102dbc1a041d72022102db41a1e0602014f01bd800cc0d0d06b781808740401021f01035b8037c0d721ab9055c80ae439720c29065c812e41bb205d10760877640d021a81032081d04317202210ea883a04117203d901858676402fe042106a880f240c620c910d8c86644017202e103534037e3e7200de81bdc720406f61910806fc3ce405ce00df029d41afe14221a8101404037e060203210f80812ac01be0739008887204348201410340825043aa205c900bf82e443672065b049080a84341202090c5080a640a5606b3806880f241921065b81008300408be0001074482e240cb500df8100874041d121a09015082484180200010e388660406020dc10275412ae0602069b00d98720408420111069c816020d6f0301019080204167203390e9c8139c0d6e0a71025581a6c390204210d54834e40b020821006f8248405421a09010486284053206b2806fc020432621dd10314831643db20ec903078037a09570a0101808080401021f010de480f24084609210e008300408be00010e1c87b6408020c910307830e43aa2088102c081a0410421a410e4041ade0d6e03c9021387c043db2045f064887fa43aa205390340819043d021939025541ade0d3601b30e4081adc084106bb810087304341202a104908300400020db1022f41ade06020081034981a5c1d9204e10eb081604104206b3844081abe1502060f0340872440f2207c08355c14e40c8219388353c111c330106a3818080204127201390f1c838e40c721a39051c805640d35069f8ee082f220d371a4102e38050206c70e8102f186a0409c2036282e9c02043e0201d10263808e41b921d6102e4800dc08410447818580f843201053b8500808040642042b02348108c12421c01060082ac40cc20709022f8000417121c39032f8100431420c39014c814ec0a5502a385008080406420b61068480a8c00a21a3107e88248438c20a910e008300408720de1011886c24371206910c508111c1562183901a1835640afe040102b880004085e0d4905d4820e205470321015186284031209090237824840c9202a105588174a05470de106b8824840c021a01032180a8c086504978420800e43fb105eb8440805fc0bd5046f823782ac408f50697810080c841562069704908300432621dd10000818a4092e0309062c8197c1fb218a0834bc192405420e8902e941a4e084e0de08347c1f6430b205308345c02043d020e81034086a0415021d510dec808bc110106878cb0816020d0704c101af419fe019601ea833dc01440c3e0330833bc03c4066203db838480f6a0ce7030100408013c11821ec1044082ec417b205808337c0c040cd6010f06d4863043c221c8100198384407b20841032086ec43bb21fd106ec817640755066b827086f2413b204210cec869040ccf068101104198e1b521e110e4080dec3601065f8190808241212065b8d048173e0a1205cf07704187e3e4202a1030f4195e379208808329c27641101064f83198188a0c9704cf0ce0417de0416061b06f0835c439420921030086a841d621a010350817da0c8f1e990cc84114e08a619f08321c18ec0401063f8648805fc03b207c0831dc382408060000831bc0c843e421f01002880a843412020905f8862843db20331014c811a40bfe010e8319c080406421f2106f082c441ae21ca10490871840c021aa102f083ac41db200510dac80a8411121a01004481a8434120d31010482fc40db20109033080cc41412070902988000408ff1e0901a1811fa021f00810440814ac021e0a808317c122c089d05178e8087c0435b20229056c8032c0a2e1d6101fdc108407f61ce08315c7624071218a08313c21043761062381508172a0c3f0bf10d044186e0416021f01c9417de0bee0570830bc082c05b106138184816c20bff1e110e40869040282068104a0875440b9205fe8307c7c040c170a810c7081a04350207910dc8817fa0c0f00f1019881c2407bd0603818081f04036605c904a08050403771c81021080444037501c782e08071a0bff017f02fdc3244079207c08065c3a040bc605430d408238406c502e7804081d04030202e7034086a04348218e10e40810843c2200ca82fbc0d0c0d6105e781808740401021f0104088736419b20481026c82f8405a21f490fac80b84192219810c6c8236437c21fd102f3867220be71c110255417be0e8202e70087c1a043ac2010e82f5c6f240f8105e78cd8803620bc700810f4083a040d021a81054080a040bbf05af04404176e3eb20c9082ebc740410221a2100b08084433020543028180f84370202810ff086a04142105d381908148c34121e8905b080624314105cf8e3086c2205470eb103248014433e20d59015182d841a12042e82e5c280404020f59075881d6400a21b5905ac815c433e20d8901ac82e24082e188905b08103a0b8f068104a0875440b9201ae821fc28043ab205710cf883624087e03ef0205c0a840d220921054883f440815043f8100802ec03960d59015082484087d05c381848142208b7) (ReplayFast.packedGroup 6 0x1b450290820040e66064901188248438c21a31077080cc43412190902374123e0e260097033080cc40dd205050384811a4091e076783b381ccc04621c610ec282cc20edf05d103c8814e41bb2017f05a281f020ed71a81074041d9e04160de1049081d641661048f819081c2c091e047383978064405221c610548808c40d221a09023982d84031206a68385c0c84068a1d4503998042404621c6107244123e091e070b03af81c0c0ec70a450ca2835120ebf05450ca282512091f0145040c811ea0e171a85050080c840e0606fb8f228391401d206450d22829140e3606490118869240e8e09210e3082a4400c20189037d8111412a21a050770829240e2202450e2281c2c091e057e8389c0c8400a21a3103e883f44188a09210e308180415221aa1022283004087201050f0282544340a1e91011886c24308a1b890348821140e3607330d0481cbc0e7e03a105a482d8406a201890f44866240b0a004504c4815fc1a92030902a480a240e260a0104a480a8c0ae21ee90da441c4e140202010ef087e143c9200010ff881c4c1071075b8180802040d721ab907c281e14370a0dd9033581d5e3bb2064101ec41d4e06020081049c876e4170a0db9025380dea0e2707110d8880e120a771d49029d4146e05160ee0829dc14ec38c20231058886c240e66189901908146c064218a1039f81c4c0661053b8ec2868c406620d85059841bce060204e70379871040b01073f8190801441fa209210548837840d22073e83a7c1d3c3d1202310e30868c4012e053a83a7c161408f6074b8d1887184361205088291c24840a450747819081924046209210e30837841dc2073f8c5082d84341106f38f2881bca0e470cc10770811440d221c61030082a4404621b090584820c405220fd1004b80cc40e3607330391875240e7d074380fc827e20e7f0b3106fc814220e771985004941cde3ca201ef06a8811040d0206f68391c1cbc06421f21059881c8c130a0185002c41cce140203210e9087a143d11072f810087c841d0a06850d4841cae00b20b308393c28043d120cc9061841c8e350a01f2838fc75441921071b850080804150a0285061841c5e01020a810e428220413b20c848389c2d841ac21a090598811440c020b088387c0d4438c20ee1066041c1e090a0cd08091c0c84024607068385c682408e603a1032487924124201048383c2a840c9202a107c4811ca0e0702db00f98021408f506ef810080814109202310e0286c241f1205090377866220dff0e890239c11cc341106fb8f28835440dee0681022081e4409ee01ee837bc3ae40442031905e441bce040e0978822dc35440d3502438121838420cd70e31033541b9e06021885044281602048708410568407ce03ae06d702e1807cc010a06ea80f9c2804040203210ea48021403e602430373802ec3e0a1bf104d083b8408a21c610300876c4109202310e0286c2407520b09074482ac40cc2050903848000408b60401037983c141ce204b10c508156400960b308379c0c8405f20b3106bc81c140b4102f38220828840d0206410ea88308402fe02d082e1c05bc180106ef83fc8624405f106d78c28810de0c020451021dc3a24198106eb850080804064201f3012181b9c017602a107708114412421c610300830043b620849011886c2430a20b090375810ec314204370000834141d12030902848116c08020e710cd08074c0e0a0b30821dc080406c2043b0190834140dae0309036f835e40a1106eb8d8281bac06c206ef0682874240b8506ef821d808020dd7032103758628203af0de100b7c24841d12016e8375c080406420b61065080a841dc2045103488248438c206010548830041c0a1d3103028212404621b090c28820c4052206eb00eb81d44160a0305002c810ec04021f210e82834140cc205050efc86414352106eb8500808043bc20e710dbc83e243af219a1040281fc419120e89055881c243312050905c4800020dcf0a01010080c840dc60e890558833040cc202a10770811440d2207090490871840c020a91048283004020a19310ee8878141c0a1d3106f081814340a1db1050280814109202310e0286c2405e20c0501d482c240522000101848142408b604010373810140dd6006105b086de40dde08050ebc83fe416f21df88377c1bbc16f21d79000280de405e602f90598805ec33120c310ffc8732435f1017b8100836c40ff2017a8179c0bcc05f106ef827c877e41ff21d788375c2804040203210c50817e43a1205590ff881c44331204730f44836c40ff219f90e64818a40dd60f41059886fe417f203f9062c877e20dd70a0105d486f4418b20ff10efc41b9e140203210d48837e40dce18a10388817e40ab21ff10cc4811cc3d120db10cfc873240c520d990375827e416620f4105d486f4403f106eb8f7c871e41df206f90d7c41b9e0642006105b086de40dce06eb0ebc813e439f202f88375c280437a20f41017c82be4166106e7850080be439f20cf9027c816c43af218f90c3c814c208b71c390cc4823e408b506e3807c87c820dbf0a0103d08314437a206db8fbc8100205e70a01010081c241ef2000102a481de4352202f302d8870e4080204910dbc82de4312203790ebc41b5e040203210558819840e1200010184814241af20b310369c074c0f41047b85008002408ee053b0249c082c06a20de1049082a840c920693068482ac40a4604730249830c20a770321029d8191e16c20d0903238280401560de10490819241562047b0291811cc199204fe8365c0c043a0205790cbc825e402f106478353806241212046f049081924156204728293c13840841066b8624810820d9f1d01004087c040d9e0ce90274800a405521ca903358312411020527021041b3e08c60ae90f3c81b3a08c70463025981b3c08420c49073c4118e3a021f0101148118c0cf106cf81808740409ce05eb01858660409661c81021086aa40d9e064702c087dc40d961a788323c044406220ec9053c862c403c106cf8040813840d9e0881005c82a040c1e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f383798191433ca09e500f28147a0de70de903794066e11f204008379c080406421f2103ad811a43dca0ee5041981b9404321ae5057280b9439ca0ce50e0c8139431ca01c50417833043412000901d082d8411ca00e503a3825640de6020b0315862843c021b210e3487a84033604210270806aa0de70a0101908378416220d710fb28728412421c61030082a4435420f590f988192436b2015107b2877a40eca06a10393830c43d1209310200825240312004900f0830e402121b210db2822c41d421ff105b281c440de61b11039241d1e01561b0502b0837840e8e0921039387a2415420f888417c0c8405420ee104908718432621d3106f087a443dc202310393830c43d12000304a4820bc126201e101b28628416c21b7901eb420be07421d650544420ce10660cc10770871840462071b041741e8e0f460062841fc31041a821c41041dc13440b0108338419820ba0eb70837010080c843e421e610730808640eb60418841bc0894105d0833819081c6c34920747054882424149205088417c6a140a3f0201000083004340205c304908180405420b5906b88147a0c57062b0190420ae1aca056502c04123e091e18990d4281ffa104f1ba90377c0cc40ea70267017841ffe14020201019081ffc3a0a196504b2805941a0a07530e92879941cca06650d328299404ca00990e3283da418ca04650c328219400ca1fa5038180144346207d107e88248438c20601054880c24088a1db10f7080814380a1b09017881e240d22041f00f081424198203a107d2800240f4a1ba503774175e174a1a708377c0e940f2e06ef0ed2804241b4a05a5040d816c43fd205d70cd28208e134a1a710e3c806920baf00cb017380c2c0bad081f8c14810a40b01081b83bc80be20ddf1bf10fa081bba0f2f1959072c864940ef2189083a9c1d4c0e06079703a7c002403950797819081c0c0f2e073f00e58062412120351018481d3a0d9f03c9003c41aae330206ab06484118e06021ea50752816020fff07ff02318148410020753840181f4a08c70201019087c8408c601738f30808640a4a009703adc072c3462073f0e308062404621e888231c02141bd207f385008080406421f2103f981e5c0e0600510d1881f440e7e01cb0490871840c0200610e3481a940312090900048158406a200f9055883004087201050c988781412a20de10d0287a443dc202310d8480bc40e9e041f000087a2433121aa50ea4835240512086901d080a8c085e0aa5002287fa40c520949041c83624054a04790d3881c4408d202d90e8080f4408c6075b00b981d4c0d9e1ca5065282ee4096e04a50259819aa0ea706b703a9405ce01021f010380805ca0d9f00810f80813bc0d9e080f8f6886ee40ba5075b8614813cc0eb504638c5286e1402921ad10e548229434f204ef023141fce14020201054280a140fa60507819081cfc00c20ab1028341ffe1402195903ff81c3e014a1f250387805641a89070f855881c6c0462070f03a341ffe0ffe07fb03f982484180204390082825441bc21a0504098203c102f0d25079281fdc159209008409c79640e49080f8100800040e1207030361c3f441522069106608682407420b4905b081b0c3cb21b248361c02ac04160b2500ac81b0a0ff71e59019241ffe1402020100ac839640ffe1d25069281494324a07f3038181dee12420c45060086a840a920001042281dea0fff080b03f981ffc124200090e00837840ff61e01048081e4a10170a01029082494024a0803055881ccc0cc2064903848201e124200028401c68c438c20ab1011881cca0fff032103f98248438020de103fd8780412021e25038181e5c0e7e01cb0558815240bf2018903a741fee03a607ef03fbc1cbc041601b683f7c0cdc0fdd07f384c8801440e5e07ef804b81c0a0fd70d510712866640c4907e78180802041c621c810210813843ac204be8333c199c0ba107e383a0866020fbf1b5105fc83fc20fb703010d12828940b01048f85588123a0fa7022503e940f5e341203d70e1240e1e070e1d0083ebc7644184907d3821286a140e0507cf8f80830840a72063e83e1c60e40d6105df819f8390409ce052383208290400c507bb8e7c862c4352107cb8c1282092091f048f03e581eec11321b69029141eee064207bb02ef41f2e0efe095903e54148e06420523001281eee3f8a0fc503dd4148e0402032103e58177c0f8f1ec503e281d141d8a1b45036286b140a4208010de282f140e660649011886924078a09210e3082a4435420c010c98868c41dc20a490ee28198406620cc10d0481c2408d21f4106e280e840002010103e3824c40b8a1ed901848148c1c6205090ce286ce40f8505df80428177a0f9709c502a282914118a01c5026281e5a0f8f0a01019087b143a420d21076281b14358a0733011887184158a02c5002583d0408d20101000481eaa0bbf0a01010081eec0f3f0a85038d81e7c0e8d07bb8c4c837a4350a07ba83e1c02043e0207a3002181f0c0d021d5100bf832440792069b03018177a0f8700810d2081e4439020dc90f088195a00870043004041e8e3e020a810c7081a04350207910dc8805fc0f460c9083dfc280405420371049086a8438021d710200878240ae107bb83db81a4415220fd1004b81e5a0f6f0477066041ece3712026b033041ebe3c82058083d5c139c0dcd07a78da8873143bf10047818080204008e1c81039c809040146088083d1c0f2405a1079f82ab833141dc2028b0cc441e5e0f2e073f038141e6e0a360c3083cbc76240f2701cb038141e0e016e050282ebc175c3201048f804281c8c0012053b024781e0c0f1f0959026241e0e0f06078683c5c291435920d4483c3c256402b218c483c1c0d440efe073f004b825640a8a0a450462811ea0eff095900624123e3132048e83bdc3cc4352107778220828840d0206410ea883084034d077381c9815c20a471f4506d883a42091f048f0237c35841e8a0561023781cfc0247032103a38628402460de1029181c9a08df0a010190874840e8a) (ReplayFast.packedGroup 6 0x9bf83818215213770a0101008186c0ee606b10141c1f0c1ab2028284dbc0004362a03150d48426ce064219210047826be000e18a084d5c0a8408a2092103008700430a2089b83d08226c334100df8f808754400aa00de8395c265c0e5509a786a48245a13471cf104cfc7e5411a1071f834081c7a057f1f21016b80fbc01f20bf1015f8239a12470923060041b7e054204510490818043802185101d481b7a13371a6106604265e064204610150866841b420ca0849dc0c8405ae04bb0600836841275072b8f90803e40f2a0993066080a841dc204510490871840c021c010600804143c0a0e050518874c41bc21a050ed88281430a203a90584820c405ae07a10cd0823bc1a92072a84c9c0c843e421a61036c82fc431420de10588835c4394209210e308180435420ed90230826441d2a1a01035081e84334202d7048dc246c352102bf847d819820dbf06df015f86682131f07e10cc040afe14020321038a80d94057e040084c5c740402c21f590cc081f843321098780318638411961a8100c080e1a11af02010f9082fc4362a0cc103488169c1522029107e88235c352108fb847d80802130702d702d38300439121a0106608248438c2060105f88014411220d71020c80fbc3029097f83138344212f71f610db0812c4182a0400836dc1b6c1401096f8190861441f2a03a904b781b7a12d71f210198803c40f2a02010f90825ac12420bf10d8a80f7c1982031500c5425ae12d61f2084bbc7c8412c6092104b54258e04021f210198803c412c603de84b9c0ebc1981095b819b87de412b5096f87d0862841b4208a10429802843729096b81508259e17e20cc084b1c0c54052a08e7013b802c212b70a01002880cdc1242095a84afc0c0401021e81068881a0410821e410cb482a040a2205810370822040bb20b9506d480baa12b70705011f4255e00a20933019b4254e00c61ec084a7c3864374a039484a5c03e405d109478eca80ba206770eb1008f80cea128707610e088365202670d650099424fe13421ba104e8424ee124204610cd0424de01021f010408807443da205950e6c83722126709210e0080e4a125f030106a0866541329092b834080322124f18b906708065417c10923849081182123f0bf10f90423ae14020c010e448680412421c61030081ea43d2a0e95070081e9c08021fe5048340c9e0c020d7083a9c63c40ea600f0848bc2804064202a10770811440d2209210e308180415221c010600804143c0a0e050518874c41bc21a05058a876c4140a02f10c2880ea41612083107e881e8433420097073281b8c044a0917047f8246c31320a01010080c8407be0409018a81a5401e203270dfc87f9406471a9502008096406450917854a8245c31321a850395c246c1ef2032785008080406421f21019380f7c081202950558809c41e621c950698817c41126072b003080d943b4204b1078483d0411d5072b81908628410e60459058283d040e55091b8500808040cc20315000081e9c08021fe5064a816c211370a010358815c4192a089a848bc080401e20331018a86a1407bd0913826083a84121f0c410dc08242e0ed605c08483c6fe4092a01a48481c148c1c81024783c087b04048e030a847fc280404021895044a86fe40a89089781808016c0f021e81074081a043502074102e08080e1a820203004a8160211d71df904758225a11f703150c0a423de140203210150811441242060106f08614431420e6503d0423ce3e2a00c9078a8672211df0a01019087c8431421a61038a80d941af20cc1020081a4436a204b105488012c05221a910d8a815bc11d705ab05984239e3e420a51022886a4411c706d906604237e06420337004b8075c31420361066080a841dc204510490871840c020a31011886144386207a1055880d943d110893850082c54040a0892846dc22c431620814844bc0804112e08d7818a803c211a700810220808bc05e606810e8a83ae404420a81044083454119f0319028a4232e06021d01054086384148206810d40819040882018107208231e18820d410fc881344116f08b70cc04230e322a01e8845fc0d04122a1fd88107c0c04041e1d008117c020408820a2103408190415021d510610805fc0f82022f008a82202117718c1044041dbe18820d41026881dbc116f096102c0422ce18021c8904908718400a208910c0a803c2115f1d010f4083a040d021a8103a08170406a703530cc04089e3ca20d510113422ae33821ec08453c6744110108a38cc886c641921076f8180874043f2204d10cc081dbc0b01044381d0878540ae20eb104908110a113f0e1504cc41dbe0e82193902f581a040c82061503b741f3e0f9e0880844dc61e408010897802881f441fa20921030082a441fd2185103488668419421a1501744224e102a00150ff282852111f0a01010081f0c0ae20215021881984080200510445c248438010887810080a44108a0a910d5086e24188a05710441c08540cc1087f84c0816020db70705036d421ee382a065101af8018c358200a305c0808ca10ef0c7102c0421ce14020c1500d0421be38c202608435c105430290867875880a840ae2060906504218e03021a8104c0863840dce085f802180b9a10b70a0104288124210af0815000a87f94092100ef80778018a10a70a010cd08214418a106f38d4880a9c380103d783f586602108703f902004098e04c60a008247c123c34d202b10e58869443ab209e907f281f9410860cc1015082484180203d7039dc3f140e7503d7850080f5c014a1f250ef281bca07af03d70427c0f941a4a0525016b40f5e140203d70425c6d140a42092500928000a07af03d70df281bca10870de9050080c84108608478e92839940cca0be501f28149430ca0065016b8300412420f590f9882a840c920051015080784341209490558830c433120989020c801241f11084385008210c0e6707450da282494024a0003049081924156207328421c210c3bca0fc503794210e313203d78379837940bca051e80d5c24841801)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18148591c08043e42044f03158378416220d710e508248438c206010d5083ac400a202a1044880fa4340206a10358818bc16460215071a81984123e094b0d0442c8e04020b1f8f908000431120b1b833082c5e01f21814857fc0ac439621a51057b82c0c15fe0b13806287a840c690aff810082bfc161f09010f0083514128a03a7057d42bfe16160aff0f508151216171ea1052242bfe15fe0d710300868043d420b0784628071405ad0b038ed287a8413890aff850082bec0946062b049280494001e04c4857dc19640202062a857bc0d4402621f410d1a80514146a081904d94207e103e03008579c004412850aef81aa804a404690aeb846b80cc215cf18f101f5823c4000109778530825da15c71c35005886a8418690adf8180873c433b20515021a860d40e51082b841580c0215b70387006942b5e3f2a0ad38e7887b02157f0301055f81b24123204d5027381304159f0ac3034081744159708c10f6080eae176203aa8561c020415021d5100bf8229c0b9209410ce0823043d820ac78c608194a157f0a9707dc802043e020abf052c820d4006a04e7027882a3e0ede08cb054742afe3a021f01055f833a409d20f290014813c401020ac70340811040ba2083f0027823241c8208410320822a414820ac28563c02043c8202210540820fc368209410ce08013c158708810de48276433b10abf8e8087c0414061fd507ea86464105204f1004082aec0d021e41075c8088438420a81041f80c64368209410ce082adc009e0880855dc0204088205d103c883504107e08c900cc83904108209410320822a40faa0a99052080c64156e08810c60867441bb20b4506e442ade34421bc904ec867643d821f950ee04280e14060080832dc196c19210a738e8080204379208e10fe082aa433b205150dea81ca214ff03010040829fc13ce017f0e48875440c1e06810d20829ca14ff0301004081e4414fe05c88559c00441cd10aaf8180874041a020bd501ea8775406721ec9009480d5406f50aab8040870a41baa038703a0806040d021a810d2081e4431c21c81021081f0413c60b9083e7c3e4411010a038503870a4070e074100c0864e40d021a81032081e4431c20a028503c2a1c02fe0a8305038020408820791006982e44030219390ce883154350206410c7081f3a042f0981010b82a0a1537017f054d42a9e172204af01c34279e172209e7045342a8e1c820580854fc350418821f9102688083a114f08a7004042a6e3e0207c105c880f2418aa0c90854bc7404394a0ca5053542a4e119604e703b782a3e08820a2103bb81a040c821d510610805fc151707c101e48136e379204da83b7c1dbc06010a878ea886e440a7206810d4081904088209810c9c8034a140f068103a082a04140e00d38180874041a820c410e2082d4401a50a838040879041c820681032081e4414820a03850182e4214f70081053d817541506083f0f20839040d02064103c882904114d0a8380408110414420681032082a04184208a783e082e44379208a6853dc0c0401020a7b041f8110436820a7f834082504150201410539420fe107e0300853dc02043c820e4103408190408821a4103c88290418821c810e888675411021bc906e44273e060200810cdc826e4037209d500ea8646410520ad90ec880f4409e204c100398021c0b021e41072081a040c821a4102e8829040842004f04e787b0214ef04a307508196214e71c8100e181082140f0a2103208281a0aef0de106b8824840c0200510d00815da14df1bb905dc87b541daa1fc901e881a0a14d706d506aa81b2c08820a2103408190415020a068533c27e435210a4b8d6a82b5405aa1cd5013481b24318a0179048c8335409aa0b990ca48056407a204c105254045e1402032107328199430ca01168531c32c40a110a5f8fa2825c433c10a5b850080804064218d5046a86254112a18a10dd4814fe0a7e0de0852bc1a0412821e4100a080d1a05370cb1014d4294e3b220a448527c76440a890a4b852381e043702016101088009a148f1e81074081a0435021e41054080a040fcd0a4381738032c0616002a804dc28040726009b02d0828fe192a06b0809fc04fc0085052782938043a11471f010d2080a040d021a810ea8822e402fe08a28517c0c843e420cc1065082fc434c200d50198862840fa21f550300828ba0af70e8902bd8330214770201019087c8408a2069102b78169c0c020a91014a820c41fa20f55007882164042a1df1058283742146f1f210519c0144054209728517c20c41ea90a2b818586e02144f0395070c8696414b2065904a78112418920355009482f843392092b067041f5e0fae1b548511c1d540d5206c8850fc1d5436a90a1b8500808041ee207f9020082d5413490a1784b387c8214270a01010087c8417e20409066083b8408a205a70e308180411e20b15017880ea4134a1f610fc486a52141f1f610fd083302141709db0e404281e010207770501c315433a207ce8117c73e4045d09ff857c86fc41aaa055501aa8755413fd0977819b825da13ff00810e3c82be437e208a506aa815540252195504aa82b4402aa0681042086a0432d20a810ea8838443caa0e55032a805fc04b61a55055483124110206e10ce88644403520a5504fb427ee110219d100d4408be045e08a484fbc0954332109f3810a815c213df02a50200422ae38aa1f950da0873c4128208aa84f5c220413cf0c5503074278e1f2206c684efc669408aa06cb00778072213b71d1105548220213af02cb0195c2804040202a101b88248435421c01060080caa13a703210f9083304194208a10db082fc40752026701984112e3192044a84bbc25dc066109cf8fe0822021397033b04d5810ea00df0c7105c0801ba138f006b03c041b7e14020321015081144124206010e008378430a203a9036d866840dbe18a1073881164080208f9002541e6e0f360cc0828dc33040a36185484dfc2154039609be8041c74041182008302e883b0407c206810d4081d041d02198104e1c0e040f01) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc70221827fc12570009065081efe07e607bf07b881ac213ff059904ff42f1e1962032b0d0440b8e1d6202a1035882e2c3fd20f7104b88356414e2043f06b48131c1942000902cc81bfc13ff02d902538084c3e720fb9018087404184a0b6702bc82dd4194a09ff0e9c42d9e07720b67010b81f6c05c50b6785cf829e408920c4906a88139c16ce02e2837fc28043c2a03750c0a8100410de08908263c280410d21df105b08289c302a08910e308098408020c3902438131a16e71d55076a4121e3aaa02d88263c0b64094e02130f9c83ce4098d02138eba835d40aea0b390fda86e140f0a012906a8831240d361a548263c02043e0204c702cc81f6c3c820981072081a043502064103c886e4414820213038082c04090e0c088109c0204110203b901094131e098e0fb90e8087c0405c619750274863a416e60f288171c139c14fe0974821fc0c84341201b5066042f4e00a20fd1049082a4438021b8901c581bba176f1899019082edc00ca0bd30028868c41fa209210e3082a4407be1b090348815fa17a70b7b010087be417a6043f0c4480b8c07bd043f83308197c194202a107708114406e209210e308180435421c010600810543b6218450eb88605408fe0b8a85e9c080406420bd3068482424087e0921075886d6416b206b10c448101a087f041501ef819840a1218150d848100c38c205b505c542f4e17a60921020a8378407be06610c0a80fcc0806043e85e9c0a8413350bb7819080214314206a706f082c443942040904908718435420051044881a840cc2038b043386052175f008505d782edc31320bd30612419ee1402040100d080fe415690baf802882ebc177709210e0080e2a176f05a500ba82eaa17a7032105e980e2c3cea0ef10e00809841c020e7503508248438c20601054886a841d620c610f98861d413220aa103248014405420b5900a883a5411221a010ef4802240eca1ca105db80afc17761a090104862841f120fd9033a8193c0cf60d590682869d40dfe1c308327c7c840ef20a75006a832c409220274833dc7fc438ea067b04b887d1414be19f10d48831d41261067b8f90810240cf60661023a803e406120ff10c0a86a443bf21e15032742eee064201b50353810240612057e85bdc102406610bb783e4802ac145d0bd3850080c040402008105d782dbc08d207c905e980024176e1c010130838040d4209210e308180435420eb103d48318430ea0991015082d643d2a08910d00872840d620b8b010587fa41ee2097103fc82e2431120a710dfc82dec35220661043a82d54302a06e900d2815fc3c2a0643003a812443412189106b482eec178e1ab9055c83e143f6a0b390e2c8129c025203550110824ac33910bbb818080204127201390edc83ed40f6a1e39071c82e141b721bb501758129c01920681007b42f1e3e720bc7016c82ed4076a0f3901dc816641b6a0fb900ac8129c0c6d0b738eda819bc05510bc7879c8166405b203b906da83ee402b20ba285dbc2804040203210f9082edc178e0eb102da82dc437121d710490871840c020a910d50864c43ba20e050cda828c43a62041506f0876c4109202310d8481e2405220371010580f7c0cc20b730dfc87ad40ce21a9105dd8100216e709b5018482dca17a70bc305db82f1c1d621d71049086a84082a0de101b880fbc19420bcf85e580f7c0cc10bcb8f908765430290bc7810081ac4176607f90dfc42f0e38020261070081a8412421c61030086a84054208910d0082efe394202bf815f8330217771e350c0a815fc3c12010907c4806d40dfe045685dbc08043e4207a90178824840c020c01020a82dc414a206b105c582e2431120343059542dce35220a010f90816c40cc20f7104b8835643c6a04010314834c4302a0b5505fc82dca17670a01035882e2c1ee20b55020042ebe14020201002881f441fa20921030082a44380202f10dc481ac417160f7103fc8100416aa1bf885b7c2dbc17570201019880fac311202f103588180416e10b47875086d5217070309028486a440b620b8305a341e9e140202010f90870240ef21eb503388206c0cc21a910200878d40f4e0ab50284832c403410ba782a286fc411fd0ba3827381f6a173f1c79057c8274217370ea105cbc128c31890b93827381f6c05b10b5782738118a15ff0aff05ab82e3e3e820c2485c5c3ad40ae1039f855a80e7c312109078483810040d6a0ab485c3c6ad430490b83850086fe40b620b5502008241c192a0ab485a3c28041a120cb10744818a4056a0d3102d9877840d1d03e78100872d407cd0b5f85af87c8216af0b5705a342dfe14021f21015286fe405e20601052881f4435221b15033042dee14021bf90d4882d54196a01a485bbc7524096a05b085b9c16cc3bf10b6f802883f4412420a910e0086e240ddf020102b881ac414361889037742dae316a043104f7826920a7f053f031542d9e0602069b0d2a822d40b0218350312825a43f3201af8340821040f220f9900d74123e0a32048e8411c080400a207d107e8824840c020a91022280bc4371206b103fc8208a167709f3007842d5e16ae00b5064c87cd41676063485abc2d5c1e6a01190ef282cec1a890b5785ab8799401320c65059d8769216af0b57061242d8e0e6a0b5f8d8a86a4216af00c10ec480e240b4a0b3305ab86cd434320de504a28296c32b20af9040f8085c16690b5785ab82d6c066a1d35029086f940c56081f00ac83784042e0921069a8264415f2072e85adc109416a70b53031542d5e12020101057d82d4e1bc20b1106b8815dc12421c610300814d40f520aa10090801443d2a08610d0080cc4169f0a01010082d2c3a0a0d050e0480fac134a1c7900d287784326a00a1016242d2e140202010000823c40e1218f104d282be4352a1de10fc482e8405890b47859f82b64126a18c505c28256409ce082a85a1c7a8409890b3f8f5086b5405aa0919059dc207c02b204e6859bc08040ff20b89009a42cce10021b21004b809fc0c550b2f81c482c8a165706610593c6a443c6a) (ReplayFast.packedGroup 6 0x1d9903f48030c3d02068103a086604086a038105ef821d437f207a905068248415220de101068082c0b750c3b850080c84187607c9063583994101a0963060b431ae313207d2860bc280406420e650d328619410ca1da50e06864940ef20a750c488081438c20c0d0206868c4182d0c3b8c4c830ec17f50c6780ac8769215970159007a42fee02b202d8861dc30ec0f2f0a01019083994101a1a650fd2839643cb219250d92829d40f2e187501028248438c209510d028654403221a31055a86a44196a03df038880cc408ea0ff0861dc0afc03a60337061d80ee41f720db502cc83ce43e721e590e7a81e9c188e18f4861dc0c0401021ab900dc875d41cb21e590fda86e1414ea07a70091830ea0fd707eb0e3c8626417f50c1f81808020404b60421062fc7844022201be85fdc30bc17f6008507dc80bd418be0c1f0fdc800a410520c4a860fc652401ea0ad9060f4317e1b6a03b9062f4193e01020811032882b4c39e205d10eec81a040c821e410c3882a043fea03d9067881f9c08420b2903fa4317e3eea0c5f0180863d40b320f390f9c80b64184a03d10273829fc12ea0779053a8193c17ee0c63026082b2a075703ab04604318e0e0604f485fbc02040ba219c10eec81a041282064102b483ae404420a810ea88172407b2031900bf8096c08420a7303e782e420c9f0a010f9080144346207d107e88311412421c61030082a4435421db1050280814361202f103488211407be05b102bf81cfc0c9e00d506c482fda18bf0599079c87ce4184a0c478e788313e3a0200810f80820440ca20ad302e883b040d021a8103a083ae404421ff5062783a043302030b018c810d4070219d903c0866a4001a0c468625c30ac183e065883e9c1f240fa60051049080f7c0b4e0de10271828ba138705d1076081a0435020741074086604061609c285fdc0214057e01d3019b82fec0f4e0c4b06124316e06160942862bc7c8417961d95020a8264c18a7092104cb4313e3a0207410c3886604086a038107fa4312e3a02081101dc87dd405ea0599079c83ee43e7218f506da8194416ae1cf10569817441d8206810d4081d0430e20eb9011087fd41d021981018580c64086a03810cec83fd40f0203c90de48311e01ca07f485fdc1f2417f507a7862181c0c0f4d0c43861b8330419420b4905b08264a0f4f035103d3430fe01021f0100e887b441b910c3b818087404010206b90dfa80ae439720bf501fa83764098205d1034082e0e0e8218710cc080e040d1f04350efa40e7e186e043a83d3c28040402020b00988378416220d710fb28248438c20601054883d640f520ed906308118430ea099106fa82d6437d21e9505f483a5410c208890ef4802240eca0d3103d386fe417f2040101cf81a3c0bea0b828347c6a440952068f0204834240a11039f817c80c240d6a039f0d48430de14020451030086144334206d303a886d4411ee0c33838a8100202471f2106828198402460921007c8059a02470e89009141fae185e03b906da81faa02cf041506f086054041603ef00c3c1a44122e01868091c0a8416b2057f0660810fc3412020b00918059c17950c2f835483092183f0ed5049a8307a18470d51061140dbe01021f010cfa827d4126a01f50ca48194406dd0c2b825b813ba184f0d5102738308e0d5e069b06094307e170a0f8502aa80f5416ad024f85618093c3d81067b8500808043e421e350eca825dc124207a9063081184132202a10d48832843d6a0a750fa28082c06a21bf90588819ec38c21de10f4a8069212ef0a010100811141bc2020b0650811440d220601054880bc430a202910cd086a443d6a1bf901fc8069217f70f4505fd825da15a7065105694306e0ba21dd90340819043c820a8101ec8304a182f0ba501f54258e1e8a0c510230861441242060103e88258a17ff00e302e841f4e0f920b7a83f5c2fac31320fb90fba81fac0b8e1f3903e94171e060205c7004041f4e09ce1cf506a881a6c0d5e0f3902778304e0602008101e88096c181f0421055487dc4097d07eb83f58303c184a1f39060986fc40fa6026505ff86c9218270c7902aa82ffa181f0c0b004281f4a18171bf1057c87892180f0791052b8172207af074104b480f5a0b8f06b90d5c830a4370a04f306ec835440ba205c70ce041fae38ca0f850df881f4a17d71d01004087c0403a21ed1076886ee417720beb0d6841f4e0fa61f7503f54300e01ca1ce083f5c309412ea02f50f9c83ce41f721cf505ffc35443a020bff06e482a6c13d619d107cc86e4413b205eb042086a04330208a90f7a86664119d0bff8e8087c040f221bd9034086a040e8218b904b483ae404421d5105ff822e43302031900bf83bd410f21d190ccc81fac0a2a0c9104ec80fc40dea1af50072866420fa70af50fba83094010202d9079c87ce405ea0fb90e7a8139c1aa204630f6c81024057e01d3019b819840dd20bff0340817441252079106e4838a419ea004f06ec813d439e207d30c7a42ffe3a020741037b8666433010bfb80e980afe38020261070081a8412421c61030086a8400a202a10448868043942020b015f42fde0ef20a75000a82fce37f200750d4840b8e3e420baf0cac810143a9208f50df8871e415f200f9017142fbe00521d55007a42fae1b9207910265c1a040e8209690cc08389409950be7834081d04044219810ccc8145213d700810ce8827aa08b703010040824e4027218a5022d878c205c71f75017182f5e0b4a017505eb42f8e07521f6085efc74040e820f750fec8660217b71a4100a081a0412821d5102e4805fc035109ff8f2081a040ee90bd7810082f5c066209ff0c4481ac217af0a0105e982194104509ff875886e2412420a9107e880f7c066102e386da8280406420bb70dba87e940532040901718014434620fd105e98248438c20a91023487be438021db10dc481a4416ee0b8b021f87fa41ee209710538835a40802037504ff8289e00120ca104348121c144d02e381988198408d21ef9037480b8c1242041506f08605416c2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c1904ea8320c3742067906a88794418f609690fcc813de0d020841022081e4411920091019f8018c09ee0d40864fc0bd40e6f0c87054a81cdc192f0ae502f28025c00a207d107e880cdc1242060105488268437420de10c2880ea40d220b65039283284191e1b210fb08325c36c1073786f48320c13421ba1039b824fe1f721f39063f825d219371f210c28818040fa2045104b941cde04020c930150811440d220921030082a44180203a907e88000401e205bf055281ba40e6e1b61040483ee43e720c9b049f835443ca204f107e080884115206810420811041192082b06a04326e39ea18f50278816ee1aa21e5102dd4325e14020321005f82284096218a101b28168219271f2106608324c1bc20921002880eba0b770c6f02dd4324e184a0c7386398285c06610c8f829180cfc140600630540863840d021a810220806041917038701014148e1c820523010b4321e18ee0c87046286fc40e5e09910528824840c021c0103f54321e19061bf10daa4320e066e0aea8639c0c84141e0c72863bc0714012e1bf1019b41bde0dee19590df8826841e720a1f063b86d52034f0a810ea88018c034d07a3816883724392207a2863bc0ee40b320c768257c70a4070e04af0168431de06421f7506da80bd41f7209750f9c831fc18ee0c24863fc177c130e0a02863dc35443ca20998863bc2dec00a20fd105078248415220de10348831ce13a618a0839bc0ee439ea0c2505a3813c40e6d0a0f819081f441fa20601054880ea40d220a0e837bc0cdc16f5065b83a0875440cb606f68637c20ac0aca1e41010781a040882099484b1c3524122e0a168635c0e1c119505bb846982a7a120f1c710483430ee1196006284bdc6144075207a10cd0825ec140107eb850080bc430a208438d38863c40f4219a10ff28210a0697020103d480144069502e38e3880b8c38e207ea8475c30041242046103d0823ac334104d785c881f04079204d702f542b7e38e202e281ffc232c018d0c5784658010a02770441009d8132a00ef08cb027381dbc09970081022086d04144207770340825040c821d5100a08308402fe09e38e408108413c607c080e1c0c040386008084bbc194405ed09a7810a803c2048f0a010f8482e82137f0a010146802820407020301804112e08960a0085f3c1aa4042e0a7e84edc02040f4e0587012d8276c084105878d2080a040d021a8103a083a040b0d067b8e8087c043c820981072081a04350206410f4c81e4403021b910520866040616017f00218389403520c378cc887d440dea0c9080c3c1aa40ca21cf1027382b4c18360bde80b3c0804062a069503a94065e032e0a0080cdc280431e21f610c9a8066a10bf01810d408260431c2081f042f41e9e150218e10629c1a0435021e8100c08161a120f07eb0004862640fa501d7826080afa0fa70c25004281f4a090f1bf1062840afe060203d10ca48031c150218e1052081a04350206410f40806041c82030b0091c6e0400f6012283e9c1f4c185e02bf0df88121a058f1d5502aa40e7e3aaa03d4817fc7a0405fe0681044687c32057f1d550d6081b04057e02d881ddc0c04382a1b8103c0865841b820580815fc0afc03a6033701dd80e7c058e0f3901dc87ce403ad02c78e80802043e020a290114878e4037209d500ea87ae4323208810e0a870441502068100648644417a21c8d06b480b1a03af030100408075c09820907062981ae4357207a68483c0c043a020081075287a94191a048d03d38241c12721db9031c836e4382a1c110175803240a22188d0340821040c820741044683444011a030b0cc08365407021f0d00b38215205d71911017586a941ad20187066041e9e060200810dfa82ae416721c1103d380fd41706068103d883c340762070d06b481984198202a1061b824840cf6086a85c1c2e0c3a0107a78e8081e9c370a0d5100b382f9c0f610167878680ec40e1a0d690330833040a0a02a1049080c2402cd090781808740401021f0102c08232413020e41042086a040c8208a900c082904330206eb0f6886c3433b21bd5028a41bae01020fb904404075e01020bf50f6a82c340a1a0c5304408050c08c5039f81cf80b6c03ae06ea82cbc130411a205d1076081a043502074107408165a18a70c530483826fc098202470072870541d92030d01d081e9c194202a104908269c12ed02478123874340f4e04ca8123c0c043a02008107dc82204150218e105208310c0d021a8103208343417621e8102e8806041c820247003b8160209971d01004087c0403a21ed107688772435a21e59026587a040f2201eb0e1480b4218870301054086384148206810d40819043d0205d100c08390411a2030b01f886e0402471d8102c0426fe09ea070301cf4241e06020081049c804e43b72085506dc81e9c382a18a50f2c80f5c0d021e8100648241c137e050c8483c704403d609c90c8840f5e07ae1d008629c194439e21f75062981f7e382a0bb48629c270c0b320fb903cb40e7e1a0a039f0330819ec302a08df0629810520f2f1d01003182a0431c206810d4087a040302024701c086602138709c30e8042f7e060200810f60817441d8219c10eec81a0435020941032081d0431720a810ea883a040b9203d9018581f9c02fe0781021081f041a720021031841fae0fd619590c8682434021a0bdf0cd280e9402b20e590f2c830bc05b20a01019087c840f2e1fc504c2806143c1a0e0d030681de414ea00150c3a8081412421c610e008111412a2040d0ca8806440fbe09070d4841e5e0f2e0337015f8048c1852002907e4807243f920aff0d2c8310c186e0ca106608315c07fd0123875287a94077203010040873d43e7202f504ba83ce43eea0fb902cc81e9c14ea05810c7a8048c3c8208c900cc8390439e20651027a81a0410820941032081744315208a9054c82904341a03190c608195c15bd0bdf85ef830bc18750bdf8e80868d43f720c29001483f2403920829051a81f4c02b20e590f2c8196414b21a59015f81de414ea01d3019b81e9c0246) (ReplayFast.packedGroup 6 0x9690fcc81a0410820791067d40c8e06421f21066080a841dc204510490871840c0202950e00828c43a620de103a68614407520d3101918628416c21b4d0e1240c8e14020321019180d940e2a0f4105a68100206470a0102d080d341ec21d4d0200861e41e110cdf84208344219af0d0f05fa434de14020201019087c84066e03b704c980004154a0bb5069b8335c1a1600f904b181984062a07090473818041c02185101d482c241ae20d4d041881e84334208ef022c839c4060a07510200830540d6a004b052c81b241f9201c90414869640a9a0cde866bc1c0c132f08df05008265c12421c010518870c412c60cd6869bc0c0401020d37035c86ae405721cb900dc80c8c1396070300c5c0fd403160d170e0a8194439aa0785027883a84002209c7046840c8e17ea0d0b0e6a8343e382a0ea102cb4342e1402020101908258c0cc208f1018a8342c1a1e08e703d08668437f206010ff283804329a0d7101914335e0cc20cd70744818040f36185103d086684192a0e7102004062e12c60a0101008198411e20315046f8343c1d1208e704cb86fe419820601049083b8430a20a310e3081e8438621e910ff2825240f35096384b187c820bbf095902ef4258e17e21b1504b18062c1981065780408232c00c604e703b78110436820a2103bb81a04128206410ea8867041842017f06ec81f0419ea0656869bc0c043a021f010e0a834dc129a0d6f0d6c808a4337209b904ea807540fde051903288345c15d200110161833843e220681042087a040ba208c900488118c1cd2196102c0831c412a502c38d588300c10d21aa9065080b0c334107ef83f786e621adf0d6f07dc816641e720d62843dc13c412b2087a86b1c7ce41ac60fb106b98194439e2079686b1c35cc0ca21cf106b1435ce0fde18f486b7c02043e020ea1075287a941e721f3902318008c3c8203e103f081a040192059906b783c040e020bd086b7c688408c600230f20839041f6203e103f081a040c82064d0d26805341482006305ab83964149a1be10f6c879321ad7068106b3c7a041b290d6383cb80f841ab61b8086afc1e041ab71e81074081a0435020a8107608254a0f2f09c303cb87b021aaf01d10f6880b4207c700810f80867d40e0203e28011c0c0400461d0086a9c1d041a9e06810cb087a0437010d4f818081d04030206810d4087a041302078105c0816021a97001106044351e06021e4101108160409a20514869bc3ce40b320d3686a1c258410750d3787dc87ce41a6d0d3f80d3867541c990d3786da834dc1d4204f5069dc13041a5d0d37827a8704409821d01069783a943d4a04630f208232413020199072081a0410821a8104a0819040c9a1a4d0c54822a403021b91054c8290406161981018c8018c0fc20d338f8082d5c1cb21e59052681ca437c2070d012681984192206e901e482f221a5f0d2b00f580c2c0e820181034086a040ba209810c708349a1a571e81074081a0435021e41054083b041a4f006303394348e0f420d1f8cd0809640d6a0222868dc00440f021e81074081a0435020a8107608018c15a50d1781388239c11be060101828614433410d0b86858614209b704db03e04344e13a21e7100b88088a1a1f02f10685c180411cd0d078458833bc0f4109938600824840542099306604340e00220d94867fc705407c219108679c08043a0a1c7105e78656437e209a10dd0833ca1537074100c0864e40d021a81032081e4431c20539054d433ee01220f99054dc018c15350227861d8089a113f0a6901c3801c4030208410d4087e64389a089e8679c0ee43eea0f390daa836d40b32087f017a83ee43e720cf30e7a433de14621c308679c354419cd0cef8c28833ae0c0204510165421fe3e7202f507dc825d439ea0c5506a88794409e206ab032d81a0408820995054f87aa410560c7b0464821043f3106ab8e8087c041c4a0c4d03554064e0f2203d782ea80b4219cf04af01798339c0d0207910168873443ca203d68673c0c043a021e4103a0825a4040619810712815440c4a092f06734196e3a02065b0f8040f5e060202f3025783504125e03d7034081e4405a2044d02ea805fc03261b91031286a04309a087e81ebc0c043c8203d70673c61340b010c5b8064814440d02084103a08344418b50ce3815a816c213ff030102c0827fc10990cdf83f480e543b32094f070c830a4123707610008813c4128608970f40802bc10550cdb80bb82bca01cf00e70f4042f3e066e1f2105e7818041c02185106b881e8433420cdb066080a841dc2069104908718415220c010702876c405220409007c80c2412350cdb850080c843e420fa10c50836841ce20ca1020083b84192a1fe50e30876c417e2061285e7c013408a20ca106608264c12420bce84c9c7c84132e00f904c942f3e1bc203ef05e74335e040203150473432ee14020321065d8326e1cca080d064d8168219a7074100c081a043502044104c080cfc12f10ccf871287f6219970c010d00824840c0202a106b8831ca197706f7065d8331e32b20959063b81cdc19050cbb879c832ec194f0755063b81cdc19061bf1050f41cde0f2a1f20864fc7e341f190cbb865d8327c0dca0ce50e0c8139403ca0736864fc37a4190609a10dd080ee40602008104088327c0f1a013904c6878e40c721a390dc682e34031a18a506538330e1aa21e510f46825a43f320681042080e340f220f990e6c82a6a193f059906da8327a197f1b410510825040c821d8d0610824da19770c770657832cc196e0c9f0655c279419560ad4865bc74d419561ad48659c0cd4195609188657c1da404d20cab8df88320a194f1d010f808329c09ef06e50674813a41b1a0e3903b481634331a0c830dd0872a41aa21e5105e48088409ee08a88653c16640602008106538233e0272098d07da874d43c720ce5031c8320c13421ba100c6862941aa21e510f46825a43f320e8d0340821040c82044103c8801c40d1a0f990d4680e1c15360d4102468233a194f1d010f8081cdc194703350d6c82a343372)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92106f0802ac3f520e0f806a802c20b1f0a4103d3819041c82081e8701c37cc1c06057680b3c0cc401e206e900b38382e1c160ae702c781ea21c171f210d00822cc0c0207cd06b8837da1b8f0f5100d58371a1c0f1f2103e881804106200d502af4380e14c20df306ffc0cdc1bc20d710490818040f521a010573437ee3c820e8102c080e4437010df7805586f321be702cd05308082c19e50def81c881eba1bc70a010f9080b6c1a620bf102988682416aa0ca90ee681f6202cf02010f908059c11e207090c7880bc40c020a5103e880cc415621b1505f886a443f520bcd065480f3414c21dcd00048378c185e0f3901dc87ce40b320def0f1c806e415b21eb9057486e641052194900ac800440a2d0def8180802043eea0def035c86ae41f0a04f3061482fd40b2e0b3886f7c2fec1bd70c4b016c8379c3b3207e901ca81d8414850de780c3863d21bc70349035480dba1bbf0a01019087c8418021c890490871840f5200510430863c4066219350c2c828241bb70bf10fd4408fe1402023f06008680412420601029a81ea430ea012100288380434e218f106e980cc407d60ddb05a987d8436c21f890c9a810021bb70a0101908399434ca18650f9086a54362a0295040a408fe1b960dd30042808fa1b3f0a6106cf4375e040218b503ec4374e140203210e90834840589023f819087c8416a61f610db087ea43f4203af050080144346207d10490871840c021c01042480bc434e2019b0fc4802821b9f032105a987d8436c20dcf045083734047d0b538ec480e2416a50dcf819087c843ec21b610450808fc3b2a02e907f4824840f5200510573408fe140203210078815dc0ea600510c50864d412420f61011f4372e075205cd030082a441b2f07d105068365a1b8f0831061a81804354207d10e1a8365a00d7006b05694370e06020a47017381e0c34820e11014081a0410821a810f208010434220a1100998160404221d610c808111c026e0f11007b404ce0222013286dfc28041b12028d0c2a436ee030202e70d4086384018d0db7849080d2a1b671d0101aa804a433221a5501708673419fe19808481c118c12060b5686d7c1b6c1b450dab8d208260431c200c703f34369e12861c11057980e040dc20023012f81f8419fe0da9078a4340e01ca0d0286d1c03041b3f1f41069b4366e054204510348824840c020a91060080bc41fa20d978573803c21b2701970573425ee3e8206db04bd4363e139a1c5104f0807320387042100e18720218a71e410629826021b1700630ec8835fa1b0f0c010d00824840c0207a907008074c34e10d8383cc87b321aff0d2b006180c2c1f62018104e186a041302067286bdc3b3405420c6f02284241e04021d050483401de1556007686bbc0044088d0d738f408032c1ac7068105408010a12a70d8901ac41fbe06420801004b8089e04fe18a0859dc08041d620051059d40f5e04020de106b8824840c020eb104c88680417161a910e4a8000210af0857050040bce3eaa18a08637c24840c021c010191c074c0fd5088b8397833cc1322088b036d4050e018e014303ed4130e060200810ea88130c37210bdb8f8082f6c18aa0c910626866440d9a0ea88607c0c040102074100c081a0435021a4104c086384181e1c8080a3c02043902042101a3874441552014686b7c1b8413021a810d664271e159a1ce081a9c335c399a06a90612828dc1996092106f0831cc08a2069102b781804152202f107e8803c436aa087f857382be414250cd7854a8287a15cf0ae70100434de059a0cf3865d811a41bd200850e66833cc07721f75069b8656437e209a10dd08335c0f261b5506da821fc39e9070784ca831043f2204d104158359400461e4100cc860c40d02094104aa833340e0d087f8f9c832fc1e7202f504ba821fc19a71c29053480e1c0e820071034082104071a07910fcc8020410221e5106a881894095e07c102408674439b10937804082334126d087f82cc879441aa218f507dc8234c132a0b51043f8339a197f0f39018080204197e0cd301a986ae415720d7502ba874043ca20d51063f8088411521a8d0340821040c82044103c8801c41f320e8d04ca805fc16a202d10cc087aa41c4a0c7a81a9c354406a609c706b780c641d720a9903408250408820199019f807ba06a700810f8086c341ade1d0c8669c70a414d2038703a0801c40d02084103c887e6411520cd2865fc7ed40da218cd044f4334e06020081066986ae415720c7f8f28835440a290cd38f288354418f60cd30f5480b4219af0201066b80d6c05a60001055286d541b6a1f39079c813c418fe02f504ba832fc06a604cd03f482c34064605bb0c7a40d4e39ea035301a4879441aa205bb0637835043b3204410c2080bcc0e1206810420831540cc2065b0d0881c341b02183105a886f8206a703230c7a83ee40b75032383848198419620322863fc3a8418fe03010e80802040d721ab905fa87ed4098208d102e8867040d02094103a086d0406a50c7f804087c0418fe01d10f6887b5435a206d1012581304115e009506a08110414420681032081d04184203d7003d431fe1f720c7f01138274219af02010f908335c06ff0001060087224340209210e308180400a202a10448835c419420cc101f782f2c083500e785798039c356103a381d180c821adf1e510e7881454044208a9034082104088208c9019f82a7a19af0aa506da8335a150f01eb0260834aa19af0f390daa87ce419ae02f5065f82ed401021f01027887054150e0f01038082c34319a1c1101aa835bc17a20a9f01bf81442150f09750f8080d541ade0a8700bf87b6419220a9f02e086a0411721cf50626866421adf0c6f0f28873d2197f00810f80807443da208cd0d6881b44197e04af0f28831bc153d0cd7866b813c41d420d6f07dc81fbc18fe00cc83f7c705418fe0d3b0fa6435be3daa1dc903688704409821c15045786e02138f01f5044f4335e06020081035c86ae419ae0b38844fc31fc1e9a09d106a8873c40bbe1e51044f8195a19f7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35281b7c061c31e9031782c78010a1847065906ebc074c19e5016780cb821fa0f47064b0fe44193e1c721d75007a800a407a2064e8333c1fc41dd10b6b8144832c40de6032b05c58275c087e05b50353871843612057e8379c0e2c3df206f28519c24841465030f802881f441fa20921030082a44380202f10dc481a2e071606ee861fc2d4c0c56021f00cb426de04021f210204826da0fff094d03ff4307e019205110340821043c820a8107088207c183d05c7842f80c2a173f03cd014d429fe01e60c8085edc7c8438020921002880a841bb603308505c280406421d21069086e521bdf0bef0040875540a82024101a48072418521fc90fdc820a41f921d9903f48220407a2058e86cbc365c32b20fa9020286fc411ea0af90e3c837bc066200f105058374e00120ca10150811440b7e09210300866d407520dd3016c8116e3aaa0c2486e9c280406421b6106e9819ec10ca1fa505d04282e1f720a0b016c4093e39e21f9501274282e14161e650f1c86b141c721a39033d87ee40d5206b7022d4282e3e720db501e88282c17b60f39053f87f2400520b9e853fc29fc173e046505e2819ea14ff0f690db4819ec00510b9f861282e7c09ce081f053f42e7e084a008505a980d4a14ff04e70613829fc173d0bdb8f62871940cf60c288505c369432920a0b05ed875d40aea05c685edc2f6c35a206d1060381aa4187d0bdb81dc82f6c0d520c268505c0c043a020d2d0cbc82dd4194a0bb9045283554010206a906a8833ec0d3606af050587a32138f08c904c08210435021f110d668271a13b706a905c940b8e05c6020085edc2f9c173d02e38e8280b8a0cf70b530509437be0642005103e883f44124206010548830043ba20a310e988378407520789034883284341200090104837bc186f1d4506e9804221bdf0a010190837bc3cca080d03328299404ca00990e3283da418ca04650ed286c94324a1a2903d28112418920e31061b8207c3c820981034086a0434821e9900c086e4434aa030b00bf866443062052d033d430de3e0201470607869040502030b034086a0412d21d51045c805fc186e0bda86f7c0c040642008105a98628405320a0907ec837bc13b60fb90345824e41f6a07b50f1c838e4170a06b7042a8096c07a206510d2080a040d021a8103a083a04061601e303c080c3c3769068b8180874040d160b6b0cbc864b40aaa1c55025b822940d520d510e7882b4c0cce051485b5c2dac15b20ed507c2803d43c4a0c79049681aa41aa20b570569827ac338204cf03d142dae07a21949032582dac037206790dcc8306c13f706a9056942dae16d61d7502e3c1aa40b8d0b6b83278061c17ce0f4c8345c0c043a02012d0680814043c5a0e2d0ddc80f54005a0e7901e8865240ca206a90345839a20ddf0a01010081bbc171606b105b58000213b70c290fe480d243f72082900e4800a41f920afb052c869643b3203d106a88020413b6081f0f20826041c8206810d40819040f221b910520805fc13f509db84ed8107c0fd10def8100837bc0e1202e30000437be384a042b06984365e1b36023f06e38365c184a0def0f32878e4358a0e39031c868e41c06016705c281adc15ce07d1030080bc431e20ddf0354805643aaa045a86f7c37bc00120ca10fd482f3419520a610ee68375c14ca0265004c871941ed20c6502328386c03ae0c2286ebc375c062e0ae700b340c5e3d8a0ec503628226436d21bc505e28040403ae02db03164375e14020321002881f44124206010d16828c43a6202f10c788375c062e1ec5069087a141d8a06c5044c86da4378a0bc500808171402860531006380dbc3931031785008059c1d120d31029882a24326a0709018b437be1bde042505f582b9c010a016685f5c014412420de10042802ac02ce0e07870387ea21bdf1d010f80837bc35b20a8d0cdc826e40132089900dc8275403aa0e0300b382b6415ce194900ac81f440c0202f10c78821d41bbe067906a88266412d21f99034082104348208c900488304a1bdf0def016680f443292042505f54319e0ca20d5a85f5c0c8417d60a650132871941ed20c650232801943f4a0c67034f82b9c030e0a2c834fc1f440c0207890084832843f5203cd07d280b9c0616067f0611c3a2404590beb80b38146415ce005103e8824840c021c01060080bc434e218f1043a830bc1bbe03b9017a8056417d60fb9061142fae3a0200810f80868843da21b0d0e16830fc17d60791061681a0404421c21034f4308e3e720f3906114377e08f20bf9018b4308e09ce0a7f0611828041bbe042d023c81004305a09d086efc0804062e000105fc81de413a10def870d837bc05b10ae78198803c40e1203df049081ea431e20ae70e4486cc41bbe1c61054886fa41112048906f14375e14020b5506eb437be084a0e0286adc0c0439e206a905698356c0f2e05d107d881a0400de0def0dc04386e140203210732820343b4a0a61055a4365e08c218510106824840c020a9106008365a030f015901e886524030d01678180802041c060167070d824e402720b85035b8215402b21d55035480f4415a6075706404386e06420081070d866e4137201b904ea8075415b21b9900ac875540d5203d10ca48194415a605d10ce0877641836068104a0819043c8218b905408172407b20c1f0e40810840fce1eb901e680b2c34120209035380a640c620881003783e440a6d016780b387c821c370e1b01e880b621c3702f5032783ce405b21d55070d40dbe150218e1034086a043d02018101858078a1c3703010e80865240c960e1b068081404105a002d032881aa439e20d5b07344386e01021f01070d83c0433ea09f500fa819440d521cf1018380d9c06de0b0d000881ba41812056300784192e01021f0100e887b443a1a01590354837240c960ad2870dc05641bcd064f8e8087c0419d218e906c687f340b1a198d07e6802a401ea0acb05f781aa43292064e818bc28040402005103e8824840c021c01060080bc4062e0400870bc02cc1a05016780b38384e00a2) (ReplayFast.packedGroup 6 0x1c7103e980b8a1bdf099b02b7830bc1bde07a306f58656411ad0e7b816c8087e0eae092100288087c0661087f8f908332c032e1c01013081a8417b609210e3086a8400a202a101f48728401e20cc101d18251a197719a5069b80d4c19760ccb85078332c066200f1050b821fc06e60450865dc3ee41d4e092d032c83b54065a00f5023183a943d4a1e4104c0839040d021a81032087a043e2a00c900c086b341482030b06d38018c1cb20216874fc3a7c13a70331005fc01440356030e8525c0c84147e0a4b051b8248438020de10c50802fc13a60269056a80b5409aa18c5065d839ec334a06c903eb834ea13a70dd7076a80cb4126a00f5049681d8413a60c2302cf8669408c60d970f20826043be206810d4082cb43d020181018582bca13a7054f00cb8274a0b3f0c23071dc1aa41c7500bf848c8375c15b10a4b81668292c13aa01d5048c8646402b21c11042f802fc3732076102cf402fe334a194904148089e0a9e0c73008f828da0b3f032106b9839a400220b8105748167c0a9e0ca1050b877c4044e033082a7c28040542045102a7824840c021de102c883784075200bf06cb4167e10521d5502cf4292e14960331007881c341d460a2b050b80a8408a20921030087004180208d70178865641d66026900b38193a1d670eb30daa8059c1d4d0eb387598059c15aa04d501cc82b2e1ae605c70061428ae01021f010780827d4315a0b0d00fa870440ec208ad03d886ec40d0208410f2081d041a22081f05154292e0642005103e883f441c9e0921030082a4438020de101d481a4431420ca10450877c41f720a4b0cc6809a41e5200a9015482b2c1d5e1c1103b080044005219490755c35cc1cd10a4b852583aac02b20eaf0759c13d40b320d7302e38217c0186059a8757c065c36c10eab8cd28274c1d4f194906124292e15aa04d501cc82e6402b205c702c782bcc00860d7305258669436c10ea38f90809ac12cd0e9f81008269c15bf1d05056f43a6e010a0cd6874bc218c1d1d0e93843180e1c1d1f0755062b43a2e04020001071a8254a166f1d9106474335e19ae0b368743c13c407c50e838e8087c043e9207e10d8c8660419220a19003c439fe06021e410670816043ac20be08023c03240a220681042082a041c2200430e4040f3e06021d0102bc865e4015a1d390485c7154094a04f10e0a82bcc12161f2c859bc3ce43e720b368009c13c400250b3786da80ee4166d0a87827887054150d0b37817a82cda0a1f1b81068882104376203b10786835a40e1a056f066042cde3eea0b37028780204079e1ac901e881664176a097507dc804a409e2003f012d832040902004681e7c166405b203cf073dc7c841b5e096b851987002166f0a3f028782564166d050f8f508143a166f0b3704d0825ac0b3203cf8612838fc09e9096b84ad825aa166f0599016c83ee407a20bb5027a863d409e20d730061428fe3e420e4f0135825ca17670e7305d98269e04021f2105f8833041dc2069101b88169c38c20a910d5087a441fa21d7104d38254a176702010e8282eca0e8702a10e5080fba176703df004dc2484146d0e738198815bc00a21a3103e883f44188a0e4f06608328412421c61030082a4435421c010d16830043c0a09510702837841fd21e91058a876c4140a02050c28830143712084501d1839cc145e0a01010080c843e4200f90d30803540db202e906d087d5401360bb300008254c08621c950c5a81004352207430e7c817c4026a0851051f4254e12a60a0085d9c280404021d0502d883dc40802049105d982cdc3522027501e7877e2166f0405059b81d0e3fe2074285d9c280417520bb2859bc2cdc07971cf902f8439ce14020201073981004142a07f901e5439ce14021de10152839cc33e109538cf88254c0ae10e778e0a834ea172f19a5069b82e5a1ce70a01020083cb40e9202a50358439be194203ef05e5407de008601f68735c207c1c82064105208010c09dd0e5b872d877221ac7044106b1804ea1ccf004303f34394e1ca60cc08731c7c04322219c90cc881b8431b205da872fc3f4415220691021d422de10c60c57862b804ec1a820c410180874043f2204d10273822da07c700810f8081c04161a01f5060487044018600110f408316c0d020bd1067087d2407c50e5b804087c0403a21ed10f6a808e43a1a05d30e088004415e60c5b0f4083a040d021a81067086f6405a2044d0e6882f840e5a19c8872bc0c043a021b81002d87a040b02068104b081f8a1c7f04c107dc838fa0edf04e703b74394e07460ca08727c01441fa209210548837840d2203ee8033c3a0400ce08d08725c66c41e29050f8cd283a8405b20cf306cf87f241c870009057f40cce34d207e5016b830043402092103008118400a202a10700835c40666000906508330407de02cb043480e8c1c8619a5049d80cb4125a0e178d9682cb40ec21c11070b820aa1c870e43019682c3435d219e9049d80394002206db03f48078c3d0206810446861c41e321cf102874390e1c86096f816c825bc18490e43826083ee41c850e4786d0813221c870599071fc2ed41c771c15069741cae1c1e1f208199c38dc05b2020b065083304059603a3049d866940db604f5018080ed4184a00838c7a82ed401ca04c10041801bc18a60302849dc0c840f42093b0199425be12de06db0395438de0c2e03ee8719c6804064f03270105438be0d02094102e48069a1c571f9100114241e3cb20e5902668241c3e990dfb82e883b04138606810d40837ea120f07570490826441bc606010d008241c040200010713c3cc41c4705490d484378e1c020d7106f140aae116218b10d48812a4196202aa8531c0a2414c50e1f8d64813c412ed0563819087c8401aa1d09006787ea20a6f04e1038b4054e3a5a01528135c1a4404d605be86bfc0b6407a21f75079c80bd409ea18f502c7813041afd03a781d38082a0eaf1c0106f08378e04160dd6810fc6fc41c0608d700e98087c04150b5f8df88082c1bc2092104c882d7a0d3f05a5061f42fae08d2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c1501dd41e4e0f26095900778308e03ea0b01032880dbe382a03e106f5403be01de036e86f7c080405a6000101ab87dd412b20dee86f5c6e041d021a8102e0831041a8204d1072b427ee060203d106b18010c18820d4102738350a0b270d8102c9437be184a0def03c983ee405ea09fb0c7a437be1f720def027a8360409820599017a81e8c076a00e5069586e020f470271073d437be09ea0d8102608166405ea0d2b009386e04188203d105a880b6413420974865dc1a0403590543815083b8412421c610c9887b84016f093105cf419de0cee0200874dc039403c5021f8f9c82ffe1e720e6b81dc82f7a06a701770c384049e08821b410340825043c820a810ce08349a18ff03010e808035c18fe0581006d8349a18ff1e41029181a041aff064d022083934188101938f208016c0d02019285efc36d406021d010040813c417be06b90d5c82ae418520d7f071fc23440ba20ec1043f81a043502190d03a0808841d0207810cc086f043f221c5886bfc13040ca20bf503c980fd217bf0bdf06bf83092183705e10c22824840c020de1022880fba03f71d010f4083a040d021a8103a08170403f50d7f87dc835fc183600eb82cc80ffc05b10c1b8166834dc183609d90f56873c407e20d0d007582564060200810465821fc11020ead035680f4c14021e69008d81fc437a204f5071f830ee3b02002f017f86e0401ca0c3b04d08116a18770a7907a680e84053d00eb850087b543a1a00eb0f3487604023607f104ac8071e10fe029f01d0808e401ca1b81048983a041cae1a8100e3403ae0602079b02c0803ac3c810c1b81808740401021f01060d865641196087f061d8130411a218d105d881e6c1a82044102e081a0435021e41030881d04317202210740816043302007b06e08039408220481044086ab4361a0c7e861dc7b5418750c1b860d8049a182705d1076081a0435021e4103a083a0407750067803386e0210ff1d0102e8867040d02094103a086d0403f50c1b8500802043e021ed10d8687b5409820c1b0f3482ec4023608d1068786f4433821dc904a08116c368206d104ac82a7a1837079b06a3803ae12b200ea86bfc1e4c01dd011b85008100402360aac8077c03bc31e90bdf87dc8166412b208cb05ef83092172f0d41041081e6a17bf0bdf01a7c13d4010204c101e38013c0ca61ec081e3c74040ba20ec10ce08035c0d021a8104a080f1c0e820e810da0872b4069e1980826bc135c3e0106b3835982e4217bf079305ef40e7e073e0b968077c0bd43eea03010e80827ec0af2197905dc8072401de0cac84fdc30940b321cf10093c25640cad0e7b814486a4207ff1ac901ff40dbe17be0c24824bc0c040b020023046480e04086a049686f3c0c04010202ad068a8052a073f19a5069b829da17bf0bdf01cf866941a6e0b9a81cfc7dd406021d0101cf834040a02006b866a800b409e206510035872b2073f0db502cc80e7a0f3704d107154142e1982051b028580a82073f1b55027880efc05ea030101cf837ee31ea06510037837ec15a50cf7810080b4c00a61cc1000080a841a0a0db10490833dc0f35045b8677822c418a103bf8180874040af219790e2a80efc1959039f8c868705418c60a01016c863d4176a0d370627c0b3c00a61cc1015083b8412421c610518808c438620dbf0200830e406020ad30e788174433820c4f0340825043c821b4102c08154e12c20c4085efc128c1b6a0301004082f7c12720fb503da86b54185708550d6480f4409e20651002bc096c3482028100a081a043502094103a083a043682005685efc0c043a020977028080eae19aa002d01e8813c40ca2006b03c0425de07a202f50daa86b2409e20c6304bb863d218c71c55036580efe077e0ad28625c02040f720bb90327c2b543a1a0dd781e88387a044f0a950113811a40b4a0dd70166816640c9e0e4f07dc87dd407720c2506da805643aaa02f506258318c3e7204e705fbc0c0407a20f39026082fdc184e03ab05ef4193e0c9e0c2a81ddc7404370203bb02a9430ae1f721f7500ac830ac073e1d55022d430ae3e720c2b022dc20a408b50c2b817a830ac1b6a0f3901e88379a08b7045b017a83ce406de0c2483a1c70040d4209210d5081d0a0fa70a8101ec8317e0602008102108317c39010dd786eb80b6215bf0adf01004332e316a0b7f01ac405be02de1c0086ebc1d5c37e20de306eb82efe1242060103508014405421a01002686a84177d035781ab80a42044f057b011380d6c05a60331007880b3c1996054f07dc81f4c1cf602cd079c80f44024e039f0eaa827ea073f039f07e44049e3e72064f04fd86524024e1e3900dc835fa13f70c290fdc835fa024f0301004087dd41afe06b90d5c82fd407ea07610f6683b0413861a8107d883604024d0d7f8327835fc03aa1b9904148056432921d5504fd8306c10fe067886bfc35fc3f9207e90ecc805640b1e004306098669406a60e6a8609c314c0b0e0c130d2c821fe38f208d686bfc65243aaa064b0617835fa0a9f038b04eb4332e032e0a1706658153a0fa70201038481f4c000102278113821fc17fe021f01ea86cb40aaa0b85074d42ffe07a20bfe843fc0c04010206b90d5c86fd405721cb900dc875d417ea087f059c42ffe176a0301004082ffc127201390edc814343f7206b70eaa8056438221e3101bd80a0413921a810740807aa17ff0f3905ff42ace06c60ab28287c335c09590bff818080204013606b90d5c86fd405721c6500dc875d417ea087f066b8735210ff0a950113830a4382a1c110260821fc09e61d550f6682ffc0a1d087f810f83e1201371f39074d4089e044e0197004d87002044f0ccb01134292e01020e690f4083a040d021a810c3882a040502004302108178c16521fc1023843a6e382a0e9a874fc3a7c17650e9b819083a6c010a0a4b0030821fc36a90513804087c0403a21ed10f6a874340472051300618161c016e054284cdc078c33d1087f843f809ac1335087f843f83ee41b6a0cbb073d80b3407720dee83e9c08043a0a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b85068980aec05260461010680a5c0ef20d67849082a440ada1c0105068100417f21bf88763c0c040402002302c082a943c8208c90340821043d020dad0f8883b1c1a2604610ca886144041a09210e308180415220c010ed88081414a20a0d000080f9c3e8a1a9106b383d3412da08b103bc8624400ea1bf886b3c0e041ace0d950ff4816c40ef209d106c3829e21d8f016d006680c3407020d67076d83b221acf09c7064fc6ac41f5a019483cbc0c0401021cf503cb81ae4357203f504e181aa411a1079783cb81aa4193e02930d36877241ace030c83cbc1e5c34da1dc901868270c0f4e0c5303548349a0f2f1f4506c381aa40f2e1ae90e868266e0c320d2b0dc081e043b02016101088008a0f2f09c303cb81a043d02002b04cd41e5e3c8218b9011082a0402af015703cb8349c0f320c710cf4806541d8d01578180802043e021ed10d868233404720ec700ca865b432820514864fc1b443e9a0d6707a643b9e3a020c2d0e38830bc1dce0c9f00ab83bac1abe1b850d68825b4099a0d678695800aa1abf0d5f0dc087a041d0206810d408790415020ec106b380a4c16721a6d0ee48349a1acf1fb506b340a4e140218b1045880aec05260d13014b8118432a20ee3049087184345a1e91009583cb2052701d30e28870041c020921030083d643e621de904f080a4a1acf06d1069387d321abf030106c080e443daa1a6d0fa686ba417ea02bb0cf48004403c60d5f0f40831c407650eeb8cd283a941dd61fe906c0869b4099a1f4d015d80a5a1dd70eeb01fa825b4061a04630689879041dc6068105388359a1dd70201077586e1413a2016d0231862c41a261e410230861440d020921030087a0418020a51068180004352202710d3c43bae01020eeb0f4081a043c8218b906708118c09720ed700ca817ea1dd70d950681829c41dc60d130cd082eb41d910ee3810081184041a092105488300408720a0d000083b8c08f20c6d0c7843b5e16721fb5015d81e1202af03010040833fc02ae00c9028883a940d0208410f20815a404421ef1023181ca40d721ab9055c868343cda0514864fc7f240fd21d99052c8696418520d81064f83b6e0a920d86864fc02043e020e1902998340c3d020d1103408210419c20a810ea8839b435620fad033682204192200d101268327a1dcf03010e4683b9c1db607e9076b80e521db70edb07758164c0f021a6d026687d3435d200110777c0aec33d10eeb8040834441d0208410d40801b41d820a6d0360809b411810edb818080804334a08b503d087eb408c218510f8a824840c0206810600829443c820001023182ce43f6a1b85012fc3cc40f750ee7810080f84184a0ee7012f866940f42046101068248415220c01050680004158718f1047882b0a04bf0301004086e043d020d11074081a0410821a810540801b40a220ec1012f861b41e2a1c6d0436823040b3200628773c31b41dce0edb0c7a43b9e060202010cd2822d40f42046104908300408720001076f8365414e21cf50771c3cc408f20838876fc02043d020d110340821043c82006d0231811b41e290edb81808020437020d110420801b40a22025f0c3683c5410da1cf100334360e1e2a088104368360a1daf1d99052c869641b0202bb070c814cc1a061e81068881a04108218b90670801b40bf61ab10fd683eb40e72019480abc0f8402ae1b808689c66840f4208b1068943b4e175a19a080f3c1d8403cd0ecf8160810ea051f028f0765c740401920c5b03f1c1a04070207e28763c03940306017700f14060e3a02074100c143b0e140219a10429860940db60ba9008d43afe1322019105288248438c206010e00864c43c0a1ee1010286144140208b106288098c0f42040103a4836241bd619e102f882eb412610167850087c84116218b10d488264403220a510490871840c021c010f708081430a207a10131810040e920d89013a803540f590b97806080b3c1b5d028f8e08864420bf7001106014195e334a1fe9014bc22c4316207a1023080a5c32a109e78e808704415e61e8100ab81a04185a00f685b1c0e04128502bb825482eb405750057827881d8407a200568701c082c37e20e03010dc7284043601d281a9c0d4c08e10e6f8737803c218df0a0b0090806ac1b950d9f806086eb41b3d07eb8681838621b0f0bad02548076a11d71a010475818041c0201d28347c7404150200910c7080c0c0f4e0681042086a0417020dd502e8821c403021cad046883604075a068f0cc042b0e04020ac3034a8000434020d870300876b41c0207ea8561c2b0c18de1f21052881f4416c50ac38f908264400a20b62854dc740415360ac30cc080c2c0d02059303c88175413cd076f804087c040ede06570220828840eee09d903408190411021d510610803440bf504d78549870a4070e07410c9c81a040c820791029c8135a15270081054987c020d671f01034d81acc096504cb81808020409960c570620835040e82007102f5813440d02084101948160434820dad0cd880a3a17bf0db50465800fc17be0009017b816641f720c250fa080b6413f60c5706b187204172e05ea817bc130405ed0bdf85008080417be0a8502d68059a17bf0085016980b3c350a0bde875dc018c0d050deb84588624217bf02d705ef816641bd50bdf85ef871c41bdd0deb86d783ee4060202d904fd8358c00860c4106a0872043362079a80fdc74040ec200c300fd830b41b020dea875bc0c840ab200a08091c048c06010167816583b841d671c610f70828ae19620ea3814483a42116f04f5045b81d843a020bb506da8704400560deb0616807ea116f0bb50c7a836d40e860daf045b80b6206df07430c7a4077e0ec201de810fc26fc37290433810080c54086506df836f810ea0f271d0106d281e4c17fe19ad010f809a20f271d0104d68087c12310bff85ff86d521ab7006306ad4199e0cce0a008181c0c0415020a410340819040ba20e4101818234217ff1d01027882ffc185a1c7106f781e4c12b2059f82cf80dbc1769059f8260813d201df) (ReplayFast.packedGroup 6 0x1f290d74874340d520d3b02318362c3c820d1f034087a0401f50ebf875f82e1c3a1a1f290149c089c073e0bff851182ffa1d7f020101ca876641d7e1f29016583cc4044e039f0169809ac000206c90234871c41cd50b8785c380a4c14460793033487ca435d20d2b02a186e040b261d910ec0831fa05270227033487ca435d2030d014980aec38e206a904cd422fe0a3208bf0f6a81fa40ca20c030d3680aec33d2001105c381e043d02068105408356a1807020105b68300c09aa0227068f80a3c154a1d0506a74300e1d421d91043d422fe0ec20599045f8089c1a3e0c0306b780e540f2e08b10c5880aec05260533070c871c40ef2065705f987a0403a606810e00803dc12421aa90230831421adf0b8706b78030a170f19a506918118432a209210e30864c43dc200b705da4300e04020b6d0e0880a3c154a1d050798811e418060b870cd28118c1a460ee30f20829c40d021e8104a142e1e3a0207a700618304c1aa60063068886604108207e1003681444170e0d828601c7404180619a500618354c3d020d110c76866040d02084104a081f8432d21d510d08801b40a220e628601c348c1dc6185105388180412860c5b052887a041a2218ed0d4881a04108209410d5281d0432d21d510d08801b41cc70e6d0076805fc1cc508bf845f866941a4604610ca88248438c219310f70802dc18060d8b0364820ac0aca0d650f20826040d021a810f4087c5401921acd06d34362e08c60ea10f20805dc0a8500b7845880aec016d0c03825683a84072908bf83d38030c18a61e81068883a0431da0681042086a041282074107ba862e432d20ce10ea88015411da1a110036814441cda05c10760803b402fe08bf05668300c33220f6d075f812b41b160394875fc62c41d7e07ba8601c02043e920c0300318349c1d76058302564300e06021f01036480e5405760e1902998327c35620c03039c819b432820c910f96809e41c9908bf8e8087c0438220d5b03648398c3e921b1903f08324433020381050c822fc1d06095f03368249a1d071f6d00ec83a0a1cc71991073183db4391a0e4b070c82eb4056e0e228725c0c043a021f01017087d6433020c910126863641f1a1be100688392a1b3f190d03b68043436da0e590f2c825641b3e1b54845dc03041b5e095b05e14160e05760b9902c18327c35620c7107d6822ec3d990d8381808020417a2191106d48360a0a8705430364803041b460daf0cd281d0c0186039882a1c3694098205430256807ac073e0ea50f528118c3e521e4101cc81a041dae0ee78f8a803241b4d0543845880aec1732065701cc87ca40a8602ca832bc00ac0cae0d0286cfc089c1b3e06690f9480b041f720ee7076580fd435d21d0d07a6825b43b320d1f0671803ec159a19690d6681a04350206a902e88260431c204630693403ee04020b6d0e08807ac051e0d950cd2874141e620a710771803ec0f410ce38f4081a043c82046306b7c1aa41a550ecb8765835bc370a1ad10671813321adf0d6f036887ed43e9a0ce3876b81b84159a0ce3057943b5e32d21acd034086a043d0209810231800aa1adf0d1f06b782b3432d21acd034086a043d020981076b8118c005601e30777869b21daf0b39076b822c40576029300f181de4334a029686b7c0c040402008105b680a3c154a1d050798811e4170e06b90dfa815d4197204b905fa870441ade0d950dc08340c14e219a5076981e121adf1d010f8087a041a220681042081d0432d21d510dd8866040dc20f0d000880934124e066d064842e1e170e1ed506a7c353c1ade0ce38f4081a043c820a8102318018c18cd0d4f81f08168c32c20d4f0713c3a9400450d6f86ca86e041a060a710cd283b4c33d10b8785c3800ac15e60d6f023142e1e170e01d30e008248413220e268147c080400020779053a80a3c17e606b5012c8088c334204610ca88248438c203df0f48876c419c5028f80e9871443802092107ac83b64056a028e8765c08043f9207e9052c8696418520d1f03cb82db438220ecb00e9871443802092107ac83b64132202b50713800040ef20a750147c10240b610ecb810083b2c38e200010798811e4170e0d950538814cc1da70ee3076942e1e3d0206810cb481b8406da00fb03d08118430a2020d0771824840c020a910d168254414a20a0d079686a4437f21b5105c3403ee0d6a025901118152403b50ecb81008740401021f010765803ec3d02068103a0865a415021d510cc081b84154a000103bc829d417e61c8d0ce4836a431b20881064883eb4143201d9006f42fce0f4219510c288083438c2060105488081414a20a0d05f98624201f71d0106ca82bcc070200fa83cbc2b34072a1969045880aec0526068103bc87a04052e19a5001543b9e1dce07970fe481fa43b320a590d2c830a4051e0395045880aec05260e1903bc80a5c334a01d30015870043d02092103408118403061aa9024340a5e140207a1014b811841ace020c8147c0c0401021c11014783b2c17a2186d0c6c83b6c116a09ff078a82e0400da0cdf04a143b6e3a021f0100158354c3d021981034080e0419c21d51076d832441c32066d0d5841e5e0f2e0edf01fa86ba43a1a0f4d04b6870440fc606a9069741f8e1d4a1ea502318008c3c820681076d87a040c32016106ca43b7e01020edf03f181b443f6a01570fa643b7e01021b850d688133402af1c11014783b2c17a20d690c368055c1d4a1ea5076f82d8c004501578e808020413860d5303d3834bc03ce198100318220408d21e8101c081e641af606810f66821a430e21d6d023841f8e0602008103f18270c02ae06b90d5c823441ada1ecc80abc74041aa6198101c083b6c0f021e8103408790431720221054081aa402ad0d1f860086804124206010230838040da601d3068f41f8e06020ea50f5281f8c0046058101c08790411920681042087a041b5a1f1104a18327c1db619e8864fc327c180507e38e808020408da0bf5014783c541dbe1f1503f18250a0f2f0a0103cb866941d4a1ea5076382ce43f6a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf51050e8248438c20951010280074104a0c49009b872341a2701290c4882cd21def0ef706124391e1ea208310490818041fd20eb6877dc0c843e421bcd07a882874106209210e30818043c0a095107f482814040a07d1022880cc401e206070558876640fd20587077d80a541abe006107238344a1df71ff1052c8703402520c810d548312436221a58877bc7334043f0583049081f8e06421f2106f083fa40fc61bcd050e820c40c3a1c61030082a44109207d102288173406620607055882fc41abe1fa9003082284043e1b608697c7e84372a02470fb041f8e06420eb70300820c4016207e3069743ade0fa2045101988181c1d75019b85008065c1d5e1a7100cd87d843f120eb68779c280435921c0d05648160c12421c010600825441fd2049f00cb869c431e205fb0775c1c9416ca0bf90775417ee1b960dcf06cb4127e038a049f0d0e817ec1062060103e881144066200f1030383aec1c8e0d5e82fdc3fb40161058382c187c821dd7182d020043b4e3e420da507698359e1bc2092102c1c01441ea20331014a802c21da7099b076983d44143a0831061a8248438c206010d5087004020a1e0504a883fa4140a020503e881144386a033100788160c3eea0d6682c1c669417360ea1047f8652419c7090106a28371a1acf02d9029b836d41bd202f505da81664350a0d67066f83bbe15620eef0f22803a43bca0ce28777c02043e020607079c80ee41dde03e3878080f8a1acf0a6904e483ce43e721f010095862b41acd012b81dc83b6a1d7703210f9082fc41d760d5e829bc243435921c0d056483b1c0a6e012b010e82794383a0583060e404ae06421f2105f887ea43eaa012a829bc14dc064201530775801840257022503038357e3e4200f905f880ba43f510eeb8190862841dd60225072343bae13a20d1382f88215a1c8f0201019087c8407be0bf104788391c3f510ec7850080804312a08950dd4815120a6f0a01010080c843e42041d0c0e820741a6a0f25046286c44003a0bf9020087924305a00610c488216c34e105838f9087fb40f9a0795019087c8415620bf10fd4821a43eaa02e90c50871a40b0601eb0f4081a0415020fb9004082204018e053682c1c17b413da060680a9c0a543e410ed38e8080c843e021bcd005887fb436720ed30d6c82a343c7201b904ea8075415b20ae90f5c82bbe32920aef0e0682b24006a0153033c42bbe06420aef001a874b431420911033c831241d5209690fcc81a0410821a4100488160a1da70301004083b4c127201390edc83ed40f6a0e3906dc82e14376a01578ca48055c16c70c8100c1c69041c22068104208060c0a2207e1067f4055e06421c0d05648063402a618a48769c3ce41da50aef8577804a412aa0ad103408210415020e1100638096a1da70ed3016c41f8e052e03208769c0ee401021f01076983b440c8a1bb90cf2827943b92023902b1c65241fda06d10e06804a406aa023504aa82b440d02084103a083444061601e300f5874340ac61ed48769c0bd41da60cdf076f83ee432920ecb86f483b2c0fda092702f687424064218a10faa8159a1d9703210765834be3a1218a08777c249c09e90ecb819087d540ace0ecb077743b7e381a0ac9076f834bc0fc60321069a8054c1e490d2f819086fb402a6024483f1c3bbc06421f550c50874b412e90edf819082cd402a60824866fc0c043a020d01028082f54105a03390f3c827fe329219010f40834440d020841067082a040a2200c701b18043436da1ce105f6864421da703010e80829a41392090d076980fb40a020bd50ef6837b4105a1e790557c65241dde0321043487d54356218a10f88874b410820aaf00488031a1da70d67076943b6e1b76030a86b3c02043e0219f5038082c04181200178ca480c2c0e82007102f781a04108200c90f888005c0e5a18488769c65241b56030a814bc7d541ddf1f21014a803540ade1fa886d5c1d0403020dbb034086a041b560ec88671c249c0bd90ecb8cf68249c13d90e4b8500821441b1219e08233c119c1401092780eb819fa1d070601022887ea20b0700c7033543aee3eaa1fa88731c298405b10d8380f686e521dc70709041c4157e1a0a05b082b1c0b6c04d6005103e8824840c020de104188158c0abd0bf384eb80b3c0895065785b086d340a610353800881d8406a601e683cbc2344071e1eec8089c3bb4079219d88285c25641196050b016c80f4418ae085f05da4142e14021cc1067b8142c154a0401061c80b6413f7030101e88358c13f60043008983104004619b10e404142e11f206ed0285435be166a18b106f54353e334a194905d382512086f0437017841e4e0d920cd502a2805e435aa1cd501cf81e4a1bdf0af106f742c5e162e1f208707c383c051f0f45016c4383e140203210f908266c180604050ea4823d435da1f05057683514128a18c505c38335c056703830198828dc147709210c9887744340a02cb07708114438c20601050287b84106200f9014a82fc414760f550498821641d22010300308325438e90c038f908300c066202b3049080a841ea20e0f066040ace3e420de1014a80acc145d0c03802883f4412420a9106f081a44145d099b817687c8218ff0301062080f0c08821b4105d881a0412821e410ce08160418e21ec08767c3b3c05ad054381e68298436590ecf86008248405420ece85c3c0b040af501a3818087404057e00c70d7482a0431c20a41034086a040c821e8100c0839040f021b8105c080e040345016381808058c010100fb8f388128418a20ecd0e768078214cf1ae501728025c00a207d10622824840c021aa10e0083014108a0daf05334347e07260d3680b5c0c843be21a150676862843ce201e100b5831421b170c01049083afa052704a905d683afc12421c010f02825443fe20ec30c288180414a20e7a875fc26441cf508bf8f8087b6419620c91076687d4410d2007882ddc288c0b7506df8234816ea117704ed045d80b040dbe022701cf81f5c0f260c24845dc22ec117e0ebf061280a4c0cd2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18c48139c7a8404e60db7016a809a439aa04ad0d6a805e419aa0159042f8207c0b8e1e4104c0839040d021a8103208690401921e9903d880534125207910d4c86e4414820d6a86dbc280404021f2102fd83a0e312a089507638296c104e02f105b082fc41d0502738cf2817ec15a90d6b86b5813543822027286b5c6a140bf7032102fd822cc1b2d0273804087c04344202d505cc836ce02fe1f0d06488010c07921f5906d9806a433220e2903f0836a419ea02728459c2d84135d0837841b866941166094506b582a541b6d08b38f50822cc0d9e0179066a8336a0d9f0a010100836dc112a0c9d076381d4c302a07a904908105211671a19048c836de0bf6071b06db822ca106f1f01041b824d41daa00f5056c80cb40a860b2d049681d8438220011073487a040d021d51002a805fc19221f59033683bb40d9d083781808292c106e049d069681b54177200ad0e9c8129438aa015903b08704400220ab3009f839a2106f08370f1c806e413aa01d50c8c87ae415d201370dcc420de06020081041b80f8c12721db9071c836e40a1a1bb5042a8279c3822001104e48316c3221083781808020435721bf50eba82fd41672078501fa820dc0ec21c11000883ec41cd2017705c140f8e02b21d0101f187ec41f620eab0cc081d040d021e810733807d4061a1d0d02e34399e1cce1ed50ee4808ac04710e67873382c3410be1a6c8733c1d841cce1c1102e38352c1cd10eab82c6866343b6a00a9079483aac055103e381f181634331a1db5005483ca4033602a881f1c63d407c61ed50586867a434da085f06bb40f8e0186059901f141c6e38020c0100cb817ea07c703e30733c2c041ccd03e3804087c0407c60d7284f3c0c0413ce008082b3c28040402032105588159c1d1203310028868c40fa209210e308180438021e0504a8837843d220a050102808c4380a1b0901d4862840e360509045082d843eaa0da10db086e54050e08f9017c82524313a017b0200817c4175204c886b5c3e1407aa055505c280cb4318a05430596824b410561c110278800440ec20d6b0f204292e06021d01044e804b41a020501004e820b437721f1d019c800b402b20a4a84f3c24e402721db9071c836e40a1a1bb5042a8004413cd08378f80875d41aea057505fa81e1407ea083700efc077c0cda071f0f404399e1cce0ec886bbc00441aed0cdb8f5080e6409aa02d501348735415aa0b99025686b54103e01590f208171c19b50d778e80835cc1aee19010cc08658405c20a7f0d208228c0d02066d073f429fe0602078300218150404820a41053f819043ac20aa28099c0c043ed20de50cf2817a433da0dc30431835cc00860541012082a0414820681032083c74349a1a41074c839040266049b053f4376e01d21de5032283a5c0fd904a38f5080b621df71ea100bc404de02b20eab83b08704400220eaa8525c1d8414950e87878083a1a15c70a010200802843b521b948059c0fb43c8a0f35008c8391401d21de5032281c740fda0d4502f68786402b2001107338171c128600b3040f4066e1ae601de8743c3a1c16010eff82788169a1ccf058f02c38314c1ccd0ef38f9681d541ac503cf8d2880b5c02f21a0104ac818041ae203a301f780f3a106f0301004086ae437ea0bf5059c81e1407ea03538dd280d4a19af0227066b4169e0eaa01fa804dc7c8401f21a850f908026c130702b101128260a0137009b06c1c397c05b5009b81128089c11ae0cd70287c0d6c06610cd7866b8143c39aa1ad500bc8026a0457001103b0870441cd10ed38500808041da60d2f869782a14050a1b1d011586f341ea20a1d04188187412421c61030082a441bc2084902288173419820ca107448698405e5022b811580a841dc204510490871840c020de10424808c407520831005880c843e4200d5014a87424186218a100508360a045703210f908330419421f55006a86984045600b08697c34bc379a00b104cd8300c04021f210158872c41fca05a7058e820dc01aa0cc0841bc7c8405420ee1022881a4412421c61030082a44082a0de1042480ea41fa200f9019087c84052a00d50e8481064314201ed0c0a86d84372a083704df4169e1bd205a70395833021a5f02010f9083d44143a0831030e8248438c20601054883004336a0de1042481f4408a205cd06608328418060d2f0f308398408310d2f86f48280406420e89016b80fbc3f0a02f30030834ba1da70bcd065480f3414c21dcd000c80c743a3a0fa9076983aec0f9607e3068e879140a3a1ce500e4815540b060e47049086f3438020c010418830d40c021aa103e8870d4066200f106c98181c1de60ab100bc87a84079d07cb81f6877b41bda0ae5010f83f220fc707e303e586b9405ca0ce50272864743c0200970d9083bfc00a21ea10490807143802019a83e5c37a40f95019b8d1881f4438c20601042480bc40752083100cd802c20f9707cb01128391a0f971b35048e8251433da0eff0f5081f2c15c60ec683f1c0c0401021bcd07a8820c40c3a0c3504908180415221aa10e00830041fd207d1022881734386a00970198803c405ea07e3049c804e43b720f350d9a874d41c721fb906dc86ed40c0e0ab106c9821540a1a1ad50008813c413cd07e386f481f8c026e01450014820641c320395077d866941b8e04a2809bc089406421f2105f887ea4026e19a50f50823fc36c2060704508357a026f0eff05da41f8e1a8a094503f1819621d770335008c868643832021f04144391e0f960e47005843bfe1bd20225077f870d435420c350de681f2c016102f3819086284014208a10dca41f2e06421f2103e5801441fa209210548837840d2200d50e8480bcc3f5107cb83e587c821dff0a01010083bdc312a0895008e87da43f0a1ee9040c817a41d8e1ba90d64813c41dfe0ebb005887c84026e0921002881f2e052a0330809bc25441fda0b350094804dc35520c4903e543aee3e420f5104188187412420601054883fa40fa204510f0e81734066200f1070e83aec36c20dcd06ed43bfe379a) (ReplayFast.packedGroup 6 0x2310d8481a441bde07ff855883a240e4e1c31028c81ffa1bdf0321055883a24087e18a100c4824240afe1989053180c241291040b8d4282e1a14bf0a01010080b4c1cd6039b81658275c05420ee101b88248438c21aa10c98837843dc21d7101cd865c410a219f10f0a8382412620a5f000040e6e073603430205439ae0f260e6b0e38837ba17ef0bf70117c65140b4f1d91003b41dbe08821b410340825043c820a8100a081f9a00ef007706ea81dba00af03d10260834ac009e05eb077dc0c2c02450a8b804087c040ba219c1053981a04128205d50540875440b920a8b05c842fde13b606a905fb4017e0ba21dd90340819043c8207d283e7c014434620fd102298248438c20a91060083fa43d221b89074580ba208a70201002883f4412420a91060086e2400020e090229429ce010205d10ce0877640d0209410320815a41d7202210540875440b9203d9018c805fc17221c810210829cc0f9d0bf7827382fdc09e90ddb8d34869443292078b83c586d5216170e89028f41e2e1446007703b7c17541196076e82b3c089c36a9007f83aa81eaa14f708cb0265429ae04020a6b0d3480ac439621a510eac83f9414f6007f02b382804040203ed0542816b43c8a0f35008c803a40f160a45058580f441bb60e9103aa8730417be05ec803fc01fc04010a6b8198829ac01e1007f87228247400010a7b810083514128a00008535c2ac4044a04090100874043e020cd7064e81c240d3e09b70cac8287c14d61a9d0d6c82a34337209b90f1c806e413aa01d5056c8646412321b99059f813c40ec203d1053d800d439f206790f28831ec00fe096903408017a14d703010e8080bd414d6049d065281b5417720efa8535c1664060200810535824e41f6a0e3905c286b5410aa050d059f8015a14d71f010535862b4105a06d50586824d403ea02d5059f813c407a205a68535c0ee43e720967077dc15541df60a6b011781b2a12cf1b55016c82cfc155604f50c7a80f4403f509fb85558232c13f50cd781008159e350a0000804dc3b4c1f5207e5020287524044a1a850f908026c05da056706f487c8419ae0677816980b3c06b6044b0198803c40cee0967010080c8405420ee102288248438c206010d16864c43ba20de1055887b84109203a90c50826fc15c61b95022c8392c1142093106e8808540ccd0567850b81cdc19af0cd7072f8159c06610a17816780d6c06620a17050080c843e4202a107708114412421c6103008378415621ee1042480ea431420ae30fb08305419920bf103d64026e040203210f908018401360a0f004b80cc40e360be3825082f8c19820a9d07708114406561c61030082ac43d221ee101d483bcc3ec1009b804d8091e09420cc1015083b8408a206910490871840c020a910e0083004336a1e910f7080ea41fa2044b004b80cc41bd202010190819dc156202470dca83bce06ca0f6103d68622413c1009b804d81a4415220fd1004b80cc40e370de902b3c2ac419ad009b82ab8026a14cf1ba104d08299a01371ccd06f48335a1da71f21076980bb41bd2009a85f1c0c8409420cc100818114406ca060105f14026e0642009b05e6832a4079a0a610ee680064063a1d1d02b38018438d20db5016c81c6c12b20827077943a1e01020e870f804209e06020081049c804e43b720fb503da838e41b721bb50f5082d8a1de703010e8087a8409e206570696815e432f20ca5036a82ee41de5071b838d8209c1146000b0e6a805e4131d08a38f2283914131d0827868e82474131d071b879a86cd400161ad484c7c263c36aa0a010100808940e361895044a82ac4104d071b829781c6a131f01590e808263c114602d5056a82e64095a0cd5026a8171c10be1c1100af8207c30520cdb0f20826040a3206810d40836cc3d3201ad03d886a6439221b190c6c866443e1a02e1006c86604049a1fd08451c228c044a000a8451c280404020321044a877b41bca19e50f74867b41d8e05c703d480bc4141a015f049081804152219a50cda811440b9a1f610db081d4c3f420ba106e687ea2131f00e90fb48002c04d1015f8e808057c05aa0ad505cc812b409aa085f06b98263a02bf015f0322867940015015f80af8002c1bca08a28005c1c6c00160921002880a8406621f21007c8357c0d9e03e904378065a114719ed042f835cc1145000b8100809ac0e3609210d308048400a21fa90198803c41b9a040903848002c1d5d08a38e80817a413da098f82f98011e008e016104c74011e06021d01010880584008e198080afc0c043a021de5038e81fb40bda1c11042f835cc3202021100b0866040fc2004780238044402be0a7e8023c011c11460cfe82b3c0c043a021f21007c87b640ace083701f6879141e6a01190722803a43bca0645038e81fb41a8a00b302f6805640b8e085f0e08814641b66081f06b9864040422016102c086604022207e10023864441147029d0e4e83204050208a30d4080f041172098a86d9c02043e021a210f20826041c8206810d4081904348200c90f4c81ec4029a092903c886a6437220a4106d94376e3d420dda841bc20dc0a32027302fd82a5412b20db5016c813c406021d01032b812741a5a05790cbc832940daa0bb90f968287c1ac50657817a87ce43eea059906dbc0ee4176a0fb9074b417ee04021d01019087c840bf60db7016a809a439aa0ad505cc812b435aa04d502a2805e4318a0cd500ac8217c1ae6026b02f9829c402c219810e388195c124200510198803c417e207090fd4822cc000106578190828c43a620de106988195c31410db78500808043e420db702c883a0c17b6071a82fdc6864123205fb038d8164417b70197049081a8417b60aa1009086a84394202f28139c669404e60ad90f50836dc12310273804087c0404e60f85049a83b5407aa00f502aa82e14065a05430596870441ad6095903aa820ac09e204e70f208232413020681042086a04349a00c90f4c806b40f62038d03c887c4403021a990dc887c3402fe0c9101e48262c05a21d1502f3435ae1b6e)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57381e386d52024f03210e4c80e6431421d910501813c41bc21f65009383d3412420a91062082684316208b1015d861d40eca186902b942a6e34a21bf10d428109407cf03210c50837841ae21f650e50824840c020a910d5081ea430ea099106fa82d6434020765035080a2407cd0d2b869582a6a07cf1a910254809c4040201d302f88000407ce0509040d837ac05f10c57850080c841cca080d033282194045a0a2d062b80f1c138a1bf102438386c173a039d06c782484345a1dd10d148316404e20ee886c7c3d643e6201e10fa28363a18d70a0101908002400c60a8100488638414820681042086a040c821e8102208767403021b910720805fc18d60e650406819940616008707d28315c18a204870dd082714364a1d9101014315e32a21c610f7080a6a18d702010f90831ac18ae0d87074281a14153a081d04b2836740b3a08c503d38021c34a21bf10072870740e5e01db060e8264414a20305049081804031e1c010c28805c40da50d878d428361c073204d5051181a3a1b0f1a510df88361a02d7016b07664361e0616008706c3811a431ea068f027a4361e064606010d00829440fa2045105da8361c024602890d4883db404020271000081024037e08be86c3c73d41b0e0123809186ba41d3619e88091c048c01ca03b486c3c0a241b0d0c578316872640d52068f8e7881a3a18d71d9106354099e04ce0735013f8082a078f03010ec8813c4078e0c5706958049c18fe0d8102e88350412c21cad034082d040f5d06838166805643aaa03b901af80f440d0606a90273829cc00ad035f81e880d7c0cd205470c4c87334044a0de90212802141bb5003b852280714118a003a82a3c0f343b9a06a905da835cc00be04e7038d8376413b203f102a38053c09561c810cce82674168a1a4103408134a06bf0de902d380d7c31320bdf03548042c145a022d00b18123c0fde0d7e80b1c32a4079a0dab00b14042e0d52010b03f7835fc12ce0bf70247c7304091d09678e4c878641bb5010b865480f341b56010a85efc7ca405821ae880b1c1e9402c60fa48085c2ed4076a0d7300854058e148e010b83c18042c010d07ef86dd835cc09ce008681afc08043e421e610730808640a4a019d0f4e830643e5206a903338694406be01c48333c198400a21a3107e88248438c20a910e98808c40d2206670c8e8017c11821ec1074e820243d121c2501b082d840fdd05a782d38058a0ccf03cd0e608014c087e066703f74058e0d521cf1053987b02007704c504e283bca1aff19c503f683e941de500878185803ba00e703010040801cc010e05810f2081a04348205d106bf800ec08421ec10fe08058a14f703010048829041082064104548390410761c588133c694406460267039a4309e3ab20eb504ab8198201f700fb0c5040c5e1bc20d710e50824840c021aa10758868040d4209ba852fc33cc02b7016f01c9430ce186618a081e3c0f1c18af1ec100278094a0abf1e710250807321d7f054d006940c8e1c020322812bc0c143be20257075f4327e00220c9e80dfc1ba40e690377844b80e0417020027072b8244a1bbf1e810220800ac321a0d4080f3c705403cd0293815d80a4a0487012901aa8655404861c808771c3b8c05b607d106ef80dda1dc70a01010080b6c00a21a3103e88248438c206010e008300408721db1017883b8c08f21dad05d480004037e1c3902af43b8e140202010dd481d240ef20401000081fc41dc50c1b82858309401820c1b003fc01fc00860a410320839040dce1b54803fc01fc36a9050b8285875641d6a0c57061242aae070e0aab00c08056c008504cb84658010c09ce04ca862bc306c14d60bf38d4282fae17d60bf30daa83a4e176a1ec9074942fae1b8a0b2e8285c228c0a1609fb8060830920a170c25060dc169414d508a381e88228c36aa04f1074b82ed211470a0101008228c129a02c10e608123c1dfe0d63060d829ac0a160009031580124350a0de106b887284124206010d5081924340200890350870c43d121855068281bb4000204010552830e413f61b548285c0b3c36aa04f10d428142a183706c9040c813c4007e0c4106a08306c1d9e0e6a860dc0c04001204210e4086504336204ea877fc11a414460a6b804d800240c560de106b8824840c021f3104c88014434020a6a8451c228c3e520eff000480b4c059e0c1b05f58010c31c21a8100c080c2c18ad0beb840c8119c05ae0beb052f4315e01360469062b86d521dff0eff018b8135409e2075502738309c14f50317818b82f7c013503178315837841ae20921030087cc4132200510d00829ac17bf04690daa813c417bd0eff836481fa409e20a2305ef4228e11460eff018b80304013604690daa8010c09e208ca818bc1fa4062e1d98877fc3bfc01820967004d4228e00120eff0060818ac1bc20d710490818043e62099100288680414d6096782348259a1dff06c903f483bfc3b310ef386d28376c0cd21f29016081fcc018e01430c7086a04030204ce865dc6a4419da01e08267c0f44061601a283f9c0f44329204f500c3863d21df71a41014081a0435021e4103a083a041df501878180812fc01010253804081e6418e2088100a58094c150105678f02825443fe2001c80dfc280408021c010490817840f5205d680a5c0c0401020bb10c608052a09df04690277412fe0b1e0c5302c3812fc08420bb10c60806fa097f030100408163c18a605870e408164c3d9a07990638812fa0b270ec104e186a041f620e8102c9426fe0d5204ee86edc75541bb60bf704a6826fc08d2007705d18159c350a1b5501718061c0fe618f482b3c730406c205670261c0e940d4e029905da82a2c09ce1ec9038d8376407e2014f02618720402fe0141026781aca0e37071b0e408317c02221e110540832ec0d39071b80408690402820e2f02594159e350a05668717c33d41c5d09bf820586a14137e0ae28333c0c84041201890f4442b8e0fae1b55003bc651400ed09bf816d8014434620fd1005f8248438c20a910518837843d22) (ReplayFast.packedGroup 6 0x3890004829740d3e056b0023431be072a0c6f070c4011e008e04f106db4011e095a0b99026a835cc0bde05c70023817ca167f19c502e2831be10be05c7035fc35cc1aef0d77002381afa16870da503414011e008e1d0084dfc6694137e0b43054a8365c32920a5d063786482137f09bf06d283b4c16a60009050f82cfa137f0c2500a1826fa15570aab0747c3a3c0eaa08cb02658010c181d06bf8408868840f02190102f9865843fc206bf053f4150e0d060a34805dc02ec038a18c50d0e81dfc059208c502a281314148a0a6102a1834ee00ba0d9f00048082c1bc20a9b0490834ec09590543833487ca405820399026a8288c1a4d00bb810087c840ae600bb0133c79841cc21ae5017282004033a1e0105308099a0ae7181d040e8148404ba09010530815cc0e5d00bb8c4c8089401760ca9053087734063a1d1d02a182cb4020209450f12831e40d520d6f073b80cb41dc6092d03288346a01770a01005d82354128a0b350763820940d5207a902068248438c2193106f087b84016e020b0cf6839dc13da02c1021b402ee017602d886b7c19a43e5202c104968349c065900bb82128380c0cd21f29016081aa401750a9b86f0835c4124206010f98877a4016d00bb8c7a8349c09e9047b8e66828ac05b10d2782c98314c0f4e0d268515c298431320c6b8635828ac010a047b0d28802ec153608c4805dc1f5c017609870522402ee01761b450ce2813141ade02d705438170c0c5900bb805d81c0c05ae0e330767402ee10f603330cf682a1c13d9087b8256839dc09a9047b823d821ec350a00ba8381c261c0a8900bb811281094040200bb054a8380c0eae0de30113811a412420601000480d4415420649002886804011202e3000082ffc0e0604330e1882d7c1d1207ff027d42ffe176a0e77027a402ee01760a23068f8297c130e04ad01cc8135411e604da852fc297c062f031701054347e0bee0743068f4136e01021f010fca873c404a605d10ce081a0412820eb9011082a043aa205c9018c805fc034e0113026d423ce3e020009036086b0400c60d37052f8052e150200910c7087174072604d5034082104350209410e0081a840e8605d1062e821c411521b91054c8248435420399018c8268c02fe02a10e5087e5439e20bb100a58328419820e530089821a41ad20b99064886e9408ba1b19018986174075a0f8d062a823ca017700bb025682ffc382a000901058378412420d3b80288288c1a7604d503818319c073100bb8ec8835bc17fd087b8c0e820740a421c1d039782644052209210548837840eae06910105823141ca2087b05438167401760d9c823dc6fc4374209a1075f8294c03fe047b056dc231415b60d34823dc11ec00120063054086384148206810d40819040882018107208356a08f7047b074f82a4c095a0a2303c943a7e0a5e0a5f074f414be0416085d02fb837841622057704908718416760891058b41e4e0f26020b0e0a834ec1bc2052f026a411ee08d204d70d0e812b408f60c5701058001c157d0c57869b8297c049f0393026a81d0c049e0398855fc082c1bc21ca1049086a841d6206a104dd82afa08f707930105870541a760c6706f08135431ea09210028811ea15b71d91056d428ae010a0a2b062b82a5434a208eb0c0e820740a42072f015381d5a1c070e030113423ae350a0225010081094063e032700b581d5c1bc602270490818040012020b07ac826443bd21ca1017180a6e35420001035082a9c05121a910219809c41262029a862bc37a418ae0e3b826282a6e3b22098784c38135a1adf0009026b4315e064e055f00b58315c149f0545052782b6c1add0c57862b8288c15360e6b852282b6c37d90a9b816b82a6c059e0e6b01db4315e316208b103bb8288c18ae1b548553c0e4c065d0777850080804150a05ad0cf0405ae3e62016b0f704315e078e0c5706f5c002404160de106b887d9412420601054887cc43bd20765005b817c41bd608db0c3486ce40eee0c410e1482a9a18af02cf0683839ae07260e6a86b7c280404021895008e835ba15b70a0302918018c150218e1034086a0408820181056d40f1e140202010d3483f9405ae1895008e837ac166a0a0702918018c150218e1034086a040882018101e34157e30ea020500b5c248438c20de1077080c6a064f1a01019380b4a145707e50df886e8413420ebf00ff8294c145600ff879282314166e0d348529c294c148a0245064786fb21457005d05ff82a6e00120a930daa407fe0a8a0b3504128293c191d0ebf826287e74166e032486adc017406160d5b01e382ffc098a1f9d0ec883afa078f0545059a8293c1d7d0c6b8500808040cd21f29016083ad418d600a50f9282a141f3a05ad02f687864078e0009003182a0431c20a4103d381a043502064106ea8705401ca044100c0839040fda071d00ff86fc413420d5b8529829141d7e1bec80ffc095c34a20fe50529829141d7e02030df68091411620bad00ff40f1e078e0d5b052281fb434a21bf1012b82a6c0e390257812b8378412421f3105154095e0416025706a4832c41d2200ff00b54095e064202570c508157c3dc21c6100c8839ea18d70c6b06f48315a0ae709910528824840c020de1010580c8a18af0c5702b94094e11821ec10c608094a0ae7057305ef838ec0619057382b9869b4382a0c6682b9c2ed41ab71c1503d38356a18af0c570c7a80ed4153700e5063340a6e1962029b0748805c413c10c57862b82a6c0ae61a510df88109411d60201027a86a1402ce097500ed87d141b160001035482a941a5501db819086a4403b6099100c882944052203050490871840c020a9106f087b8430a20691007d423ae1a92027103ce832c404021a850c7a823ac00021c710623835ec06461df1030080f9c373a0a510f38832ea188f04690623415ce0ae604d50549c76441525057382b980e6414460a93827882a4a024f05d50e148030a15370b9d009880d44153601270c0c827b4078e05448093c13d4024e02d70d00818041ae2042501054049e024e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf38100837cc1a3e0b1f86f082c441ae209210e30818041d620051044886804163e06b084e7c08043a0a04250f9c816643eea02f506da8273c08d20b3b0490837841be60047035480dea139f09cf0cac8230a1de70ef301e74230e074a08c284e7c0e941e7203b907dc8273c1a6e02cd060d434de184a0da3016c4273e1b4a09cf0166834dc1ae60a2a84e7c3bcc05b10d73800482d5a10f70b57023d4230e084a0fb90fba83ce405ea1f3902cc80ee41b6a04cb0461821ec05b201590613c3bcc183508c3844381ecc3522088f02d28280404021f21044381ecc19961a910758816d416e21b890eb88152412421c61030082a44354200f901998041432621dd106f083fa4340a0b15017883f4406e20661047881c24118608e38dfc877843529087b8f90837cc07af1b1501eb4223e3e4200f9036c80a24111e0b710dc4875c40c020a910d5082c241fa203710198821ec1981088f8100815c4111e08e3010a82cbc0cc20c2707e882a440d22043f03e7868221997020102b88223c042a0ccb0199421ee165e0b308471c08043e420571010a819841fa20a9103488238a066702010c5a808540cc21a3103e883f4438c20601054882c5405e21b890dfc81ac416fe1a948461c7c841be60567836c82dac087e1a09031481c4405d20567046141ece04021c95018a81ecc17150ccb81008221c0cc21a910d1883f4431621c61054887a4437120953066581ac2079f065900ac8292a14bf02cd052f425fe34d202b10e58869443ab20fe503f28109400250e8f81e883a3a114708a30c904004e3a021f01000980b3412fe03cf0d6c808a4343200e7816b83004340203270490818043d7202a106b887054041603ef0767812ec1ca61b990c8c821a415d200110073425fe3a021f010cba863a43ed202d7060086804064e09210300876d405420d710e0a8082c07de0ecf06608394c01520f2906b480aa40ec21c110456825fc15e503cf81e786ee433ca0bb9056a80b5c18021a0104908180408c202a10700835c404160ecf0660824ec0db6033281e7c0c043a021a85016b830043402032704908180408c202a10700835c4041603ef0767812ec19820e530434835a4127619a5036d83ee4079e0d01028082f541f9204838f3c800b406721ba500f187a041a2206810420833840a22048281e7c0f3c066606c903eb821ea06670a2301994228e1d420a2a8009c004c1a3a1ded0d0c87da41bca19e504a28151435921ea107798228a00271d01016b8300434020921030080a841ae200130cdc826e413aa01d504d682b6412321ac901e887a841ae600090315820a4139e1d910585801cc37310d73876780fbc05a619190dcc87ae41ae601e68009c004c1b1a1fcd02c68663404d200f501e887a8435920b430014818ac05a60db68009c004c00760a77018087404074a0959062581adc0af21979036a8155403921f2d0eaa80f443b22013a8625c6ee41daa1fc90eaa8764414de0b0b062541ade06021d01035b834040a02082d032e869741f9203d50ec8834fa0d6f06b704a683b3c1616000905258764406be093506eb807d206bf035f023d4292e06920c1b032c41ade1f7206b70ec883bfa0d6f033305a181ada00770cd500bc82b5405aa18c50364805640075001386d28011c0c56046907678328419820e5301f780b4c10d20d690daa8256400260a4b01ea80cca149703d10f508292c1d0e0e5b02854004e0aaa1ea101e741ade1836033286d7c7d0402de0dae82d7c7b240b5d0d3f81e8813c432020d630f40834441d02001b062081a0410821a81047686f641a7d02538fca8094a00e7065100394346e03920c29068d42a1e0602008105e6832a4079a0a610ee682a1c127201390edc83ed40f6a1e39071c86ed4170a0db900c1815ac0d6e1ea106cb86b520ad70159064042a1e150e056b017a87ce41b6a0012828bc0c043aaa0517060f81e0c04221a410340879040b02011100cf4004e1c1e001306cb80dec02b205ee81bdc07241a3505ef804087c043aaa05ef0f6882ee40d5205d282f7c3ce41f72068286cbc1a7c0135056b8cd2815ac09e60cdf01ea8335432920d9707e482974013504f387c28735409e60b53004d4337e1c1e076f80098365c14ba009b025b865241a3703490fe48346a01370da5004d4004e15aa0179016a809a4137d056b856c8246432920d9704148297401350a87854a82a1c1b4a009b01c48002414ba095902b58004c05ea076f066f87a8415b10cdf8f508383e1daa0e0e83b7c0c043a021f0103b78337c1452022904dc827543faa0ad90f5c82ba40a2e19190331817bc0a4e05a301088690406f60681008881eba0edf00810f8087b4417720ed503aa8174a19bf0cdf0707c24d40aaa00f507074337e06021d010278836dc0af21979065281b540eaa013b0f964004e0602012d041686ee407aa1e79019c87a8406c600128543c0c0414ee0a87009686ee41f9203d502788337a150f0959054381dbc1cee0ee3076a87f243aaa0d6e873bc75d41f0a0e77061441dbe3a020ca502aa807241cef1d55073b42a1e137201b900ea80c043a0200810f808204412b20ee30514808a413aa1e29041482b643d720ae90ec88755409e20a8703c18145c183e076f0620869041c2202110340821040d0e1e41029480ca40b021929017743b8e1dc60349068dc00a409950ee381dc839dc09961d55049a439de12b20d6f017a80c043a020e7702bc865e40daa055500e4813c43b220d630f96439de1f7204ca86b7c02043e0207b90f6882ee41daa1fc90ec88174a14ff0da50fa08026a099709bf02128383e1c1e0da5004d8390e3e8202d88707c398c1c1e0cf38679830940177047b0cac86434121a0e5904ac8796401750cf38cd280b6419e6020b0701800241bc20d7102bb824840c02099100288680406620a23072182d5c0be7195904db426fe059a09bf059f4011e1b4a0a6a859fc0564167e1d5505a183b4e0fb606a9027342cfe084a0c1a84dfc2f34195203cd07d480564137e0b43059f831bc1da6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d55023482a1c3e5202c10289431be05ea0fb9063787da401ea0c1b05a18150c08d200c10543431be1f72047b063782514103219ed02e3804cc018206ca823dc3ee41b4a0b43023d431be05b20fb9060d831bc08d200c105354346e05ea0db5055583f243f920029052542aae01820a6b023487ce40b320aab016c40dbe14c2036f02348346c105200c1053f4346e13f60047802383f24028a0819068d40dbe044a02f50d42836d40772036f0612803041b46004706e282e5a06df0fb901b78309401820da30023837140db60daf0461870040d4204f1049086a843e7202a10e508394c0fbe19e90d3687b54374a08b683efc1f7c03f5036f8612803041b46004706e280dbc0db5024386d283ce41f7203b9023d40b1e06021d0101668306c1a3a057905ba87294194a1e4501328147439ca1b5d05ae80e94058e04ef01e88358a058f008107dc819a43e5202c1006087154015a01c9016380f440486004f02e8867043bb2068104a08190415021d5102e480f6402fe09e300d34013e01021f0107dc87b04009e0799044082a04012218e103408210435021f150d2081e441b5a1f110d6686e4408421c810566805fc06ba0b9103e08315419221d5d0fa88003405be06308121c02043e020fb90e088090c156605af0f608013c0f3205e304408079c150218e10e14827240d021a810064824a40f221acd05c881b841c5205b905e8416be01020fb902e8867043bb2068104a08190415021d5102e480f6402fe042102d781b1c0f810c1b86da82aae1f720b4302a1803041b2e03d101dc82aaa14d70a87053542aae1f720aaa82a1c3ee40052054300a286c841642192101e88306c195203cd063743a4e01021f010749807443da20d5d0ddc82ee415aa0ed502578195a1d270d630f9c83a4a1ac71d0107dc832941ac605548749c0b641f720b43074982fbc18dd0e9387dc8365c07720e928277c2a5409de02cd053086fc41b6a020106cb810941c060de303ab8089c0416046903008248400121ca10d00829440112055d03e8814d40f5202e30d50800040d420aa500e98273c16be1f75017a8241c0b3203b9061287ce41e720fb9043d839643cb20fb905ff873d4055609748483c16641e72090707e4800a415fd0907875287a9407721f3907dc821ec08c60023048686db4120e1e410464826040332002703408210435020941032686934315208a90dc882a6406320d3285afc080408661a9105af8198411e21bf902a481ffc352904ef8277810941b6a02d900ac8383c3b9a09cf0cd287dd405ea059907dc87ce4184d0e0f84798383a09df0db506cb4383e07a20db50707811a43eea0f390f9c816641f7204ef017a81a0a09df0ca901e6813ba1c1f1f750707413be010204ef028b81ee432ba04cb0fe4413be0602089d0096813ba0a2f051701dc82d8a0a2f1d010f8083ee4145202290f1c806e410521eb9028b82ba216c70301004080bd409de0939009c876e41b720b630dda413be1e720fb9027783f243f92002907538056418dd04ef82778132e01021f010f6886ee4329201590eaa8174a09df0fb900ac8755409de1f3905a1413be1f7204ee8707c089404020e0f01668298405ea04cb04df839be193a05450df883b1c0f5202f1049081804082a0de103e88114404160e6e84dfc3ee41c0603a5066a82b5402f2026906794132e1f720ec50da281b1436d20bc502654383e1f720e0f0f6283b14368a06c50db482f14137e01008707c3ee41c1e0a87068e877b4123a19e504a282064167f194905a14383e05ea1f39070780ee41f720f3902cc82cfa1c1f094507074365e1b4a08c2868fc694400320a450e6a82714118a01c50d6a825fa118708c3052f8011c1a3e06cb0c62804043b4a094506a2824041b2d0d1f8f3283cd43a6a1ac5068f4011e084a0085053f41b2e059a06ca8461c149410020b330461807120d9703d1052f837a414020fb90365802943e4a03ed0f228391401d20645004d8011c02b20009065480f341f52071d03f68217c0b8e0d770cd2807da1aef0fb90523835da0d97008502128347e0136004701c4876241f520a87052dc296c0a890a5f82d286d520edf08f306d2803040ede01f70f3283cd4366a1d350d6283394016a0b850543813ce3d4205a50d6a41dbe066a01190d0c8026411321c19064c82b64150e0cdf8f5081694123101f7816c810a430521ea100fb8337c1cba0b6903b74337e19be1ec507228247438ca021d0272873540b4a04f2866fc1dbc0dca00e90fb483da40ed21b69066f809a203ef03ed0ef6829941bda0ec505728257419aa05a5054341dbe0ede01f7068e8791404ca051d0362873943cba0179066fc169419bd01f78180816043c820e410340819040f220a4100fb811a414be18990f9081e54044a0a0107dc80214137e08d50763814fc0135076f80ae8191433ca046504f282f1403ca0ad502d281dba03ef0fb900fb4297e0a4a080100ce82ccc013508f3875380b62184f0c270166879d408aa03930e0081a8412421aa104c880a84394208f3028e879740392017905118297c1a3e09df84ac8277c0d9608ab0056423ce31321d010f808082c19420cc10434835a411e619750674813a431d207690014809a414460a5f068f81e5e1e5200a90fca873c419e207970c3882ec40d020a7b02e88018c04a508f3847982c840e5e1959023d423ce3e020a23052f8347c05960c25023d82564095a0399026a823cc15bf1cf1056b817440d020eb9011087544063201130f6c83242184f0c2700ba8740408961c01035082484354202a10e5082b7c194a1e5d02aa818ac01360df380ac8394c0596046902538358e1ac606ca856fc62640c56009b05f5c0ee405b20de900ac82faa184f0c270f2e83974346a0b43031a4309e05ea0f3906f480b6402b206838341800a4184d08c382d28026a139f0de90d428273c084a08c300ac8256415be0df30c6242b7e04020adf00008680405b203cf83008378a11871f3902cc836d43eea02f501dc837cc1e720fb901bdc309c05b1) (ReplayFast.packedGroup 6 0x930cac81f94399a0a4a8325c2cfc3c010a4b86f481094044a1899004280e940dbe0a950df88365c14960fb90325811ec1de60463060581aa40a4506df836f800ec16e60eff025182aaa16e70da5053b82dcc1735003b86cb800ea0dbf0fb9016686e84134206df06d28092c15aa1a1d023d8118c144605228125c02043e0204f10750829dc3b221ed107688092c35a2009501bb8377c11ba068104b4826620dbf036f0cd281b7c09e2082b0464821040072093700238030434b20a590fe483ee4199e05ba849bc11a4126d06df86cb81b22126f082b0f20823240d02084101c681e440072093706d183ee434b20a59066781b7a0127009301d28064c13f60da50112802dc3852090d01858389c0e82068103c881aa41aad00b7819087c841f7200b70fe280574130a1e0d059f818d416ae0fb90c86804341cb21e59076b8349c1dce0e0d03068669408c60ea5056680374116208db04648081410821c6106d687c4432a20c9f055a82eb43eb900b7821280214016e00bb0325c3b543aaa19490325402ee167e02d88693c3ee41a4e0469005d43b9e1f721ea5023183a943c8206810f4083b9a016f02cd005b8643412061ccd0d4281aa411860599023d4355e01020d570f804230e1f7208c302cc835ca016f0ed70e66802dc0b320fb905abc11ec08c60e4103208290400c606a907dc82d5a12070fb904f2823140ae6047b02348240a016f0e590f2c802dc103a09e50397823141e4a0d3502b98264414a2046904908180418d60de10c288669404160d22805bc16641f7200b706cf8082c0486046906d3802ea04870fb906358369e3d4a04630752879040d021e810f8a803241b4e1cf505da82a6c12e900b787dc82094166a06a9063587a9408c60ea506a7879040f52040d03408248438c21e810f8a8032432621ee106d3802dc33d90e27848683ec43f62047b0f528389a13f7189906cb86c840d9201450590828d4103209fa86cbc03041b2d09fb84fd813ba03270a950278825643132037b8112802043e02095b01bd83a843b220a7700e887b4433ca046504f282f14032602430537800243aaa0127076a429be06020a6f0f6082ec410ed012787dc8049c3d020e81034086a040e8205c10dec8080c01a602d10d6881b440baa08ba8093c079c024e0e9b0ee480b4404720791061080a4c0d0206410d6881d041442020281bdc080406f602cd0042808ec103a052104b283d7416420af700608222a0477042507dc80dbc334a0d6502b2820ac3c8208c904c0806640d0208410d40825043d0204410d2687c540192038d03c8822a403021acd0dc882a640476093700bf830cc1b471a8506d1430ce10320c3304a186a441eda07eb0163871c40f36049683f5c2a9404e2002703f54250e3e020fb904a180b1c154a002300138346c1506020f013d8093406320c91004083ee40b7607070089874541bcd0d1b87dc82964316203950e0a8369a04770469011d8011a12871d010e3887d143302039501c08250a186709910528824840c021c0106f08614404160c328163c080400020af7060086804124206010230838041ae20c3281bdc02141bd2037b021283bfe149600c1077f40dee1f720aab0f50804041daa037a8555c2aac058e19e505e28346a155706590080825141555095b810087c843cc20e61017281494100201e5053b86c840182066105998256c01361e01023487a84058d00938d3480ac439621a5107f28733401250e8f8f5083a3a01270de9019087c841f720533023481f5c004a1fc500ae826143c1a0fc50cc28031401260c010d00824840c021875070081dfc3b221a350060825ec0c6a0b1301e88163c00860c53077d8720403861c8d040a838320faf075503eb408ee01820a2283ebc347c018207d68299c6264074a0533068f82714148a00c1011d800ec074e056a8299c08940476056b0004829bc0a65023b8500808040642023b07328203407ca046504e28000412b20c01053b824841eb204610f9882b2c15ee0c50811dc25fc01820c2505d886d54140203010100802043e020ea104ac811ec03a21ed10cf282f140486019300008160418021a01061c82e0418e20921030087b0408c20e0100048755408020ed5042986aa404750a6f804087c0412b20ea1053b8230403a21ed1012140e9e04020545026280e9a1737078705cd800ec14de047a8299c3ee415ee07870112814cc08ca1da504e282c0c1d1d053384bf8030432420a4a82b5c28040ad618d50cf28151412fe095900608206414ef0ea1023d415ae040200010600824841eb204610f98810940ad607870565825fc0182003b053b8292c08f60ed50eaa829ba14971fc9052542b2e1f720465008b8769416060fa501e882b2a0ad70a01019080b340ad60e650406831420ad7097f0060815ac18490c3387dc866940aca082b0cd081e843c821aa9061981a041c3205330f4080394150d056b8e78815aa150f0af304e38340c104f02e10013415ae01021f0102b5807443da20ad507508256411a202438ce08164c128205d502e480b420ad70fb906358118c3c820e410340819040ba20a4100318683218d70fb90635864341a4d09438e0a8250a118703b902cc8230c08c6056b01214230e1f721e4104c0839040d021a81032081e4403020a4101858018c1b3e04de8667c10d4070219990667415ae121a0d9e8619c280406421cc50182830ca17f70301004082f34195203cd053083ea417f60939009c876e41f6a07b5071c82e14376a0db900c1815ac3f7200c1046186b24104d056b8ca4815aa17f703010e8082fec1a5a0d1d03ae8791404ca051d036282ee40aaa0a870ca4805640d5202c68543c0724018208c3054382a5435921ea102348358a17f70de90042810943e720bfb0722803a40c8a0d45038e81fb4167e0159036542cfe1f720b3e8365c3ee4028a00c103658217c0b8e1ea1035f42fee17f619a503b742fee074a0bfb004087c0418de07b90f688357433ca0ed50ee48132c3f9200c10543813bc08d20e9302e94132e0996)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6810ea84105e082e048b057480e8417f605b300558082c13ba1e1502278188a0b670b1106b8871840c020be90430822243bd200890314834c413ba1e150227816ca082f02a901d082fec082e0407007a87d040c16020a8203c0b3403ba1e1502278101c0c47062304908104c08ad041785ee802ac0c170b1106b8871840c020be90430822243bd200890314834c40b661e1500ee4122e09160c25030580e94076a03a105fd8105c12420de1030b4105e1d620759002880a8407ba1e1502b8867c4082e1ca1020386a840d42039285fdc0c8413d202d706008722417f61b308305c0c84059a060b02778756413d202d702ee8300439121b3101d082fee12421c61054880a8417d2073102a5818a417f504ef850080c0404021d01019080e9409de00510d1883f4412421c610548870041802193106f0876c43712069103148184c07421e150cee875943412000102008082438e21e690c508365c3302029907b6812a43bba0d510ccc81aa403660a6702c0878443ee21c8103128248c348106138500808040bba1e09070480d0c0d620401000081d2407be06128277c2804060202010e80813bc3c120e090f0a81aa40bfe09210e00830041bc20401000080d0c3cd21c710201866040c060a670f08863043902003301ec816040c8203f101b74180e06020321014c8628404121a0901b886a8437921d710301806cc0d621c2902c080e2c11c20bd905cc80d04046d05ff818086d64054205ff0d0482d8402121c69053386f240c0601b300bf875440d021a4100dd40dbe3bb20dd88533c0c0401020881029582a0431c206810d4086904019205d1049481e44359a1b910e40810840dc2017f0094865b417220dd90f60816a41bba0e290d8c82f420bff0321004087c0404120109014c87b640bfd04ef819087c840bba03a10eb2813bc12421b590150868240412064b808480a643db20bf10713413be336a0a310e98834c40c0e00810234813bc3db20e27019482d0a09df032107bc800ec384a00610c2c4182e080e00ab030580a8412420c010c9887744336a0a310e9880b5c0c520d310209816cc0bb9060b819087c840c1605dd01d08682409de02090c5080a641fb21ed905f88389c13d202d706e88192c39110e27804087c040662046902ffc183c110205fe8305c0c843ab205cb04908115c16c218a10f6c871a401021f01035482d0c1102060a85a1c6f240c06017f0ea881a043482092903c8872041b92012907144101e1402020106f082c441ae21ca10490871840c021aa107ac83ac400a21b5905ac82fa410c208890d00877a4011206a1016b818a41a6205b302ee815c433e20d8901ac81004171218890f8480cc40a620b6102034122e06421d8901c4862841bc20b1106b88728412421c61030086a841d62005101508222434020089035080b5c1a62048b022782d0c074205dc8245c08043a021f210f808122c0bba03a10cee868241c4e00010374871c43db20bf10cc080cc408d205a50e6e87e4435e20d410220828840d02064107ba8754418421fd900bf832443aba07c084adc0e84194202a10490864c43ba219b50518874c40c520d3102d9414ce314207d78f6c871a40bb61d610270814aa0bb71f010210869040d020ce10ea882f840bb5041385008080405420ee1022881a4406e209210e308180415221aa10e008300414621d310f4886c24308a078907e8875c41a6205710cf880e2c1b1203590da4874143e12053105b08104a07ef03f706504248e0d0209688145c30c405161a3084bfc0c0405ba09dd00ee86b743dba1a250512813aa11470301004082044344202dd076e81b7435ba014f0e40800cc3482028101ec816040d021a81032082a0414221dd9044082b740c2a08c08009c0b741a7719450e6e400ee06421d3106f0800ec38490e2780788337438490b438f90868240a620cdd01d742d1e06420a310e98837841a6218a10504814c209df005107e88248415220691022b4103e31120b890207400ee141218a083abc740415e21d41062043a3e06021e41075c808840b020319026880fc438b103cf8500801441fa20921054887004371203ce823dc3ac43ae209210d508378406e2031a81e7c15c40d620431059fc65c40801088b86d0816820127008107208024c0c820a4104404024e3e021e4104c0806cc0d021a810fa881e4437220c91006882e42040f01ef01034192e38c20be886cbc0c843ba20de10c50806d417f70fd90d144347e19421a290150824843ba1008b810080c843e420ca106608022c3f4218a1026e82d84014218dd0330839843029008b819083d041142008a804fc0c8414c2009e853bc36d43eea1f39017a8626414ee0d1f05308006417f60d970e72807940c961b20868fc347c3e5202c1075a83ce4077204f50049863d21a3f0d1f06cb8021411161ae5017287394100201e50d908025c038a0b3f03e880f3c3c01088b811280e941116047b0da2814841d1d047b823d8207413ca08c5059082cfc120207570df8824841322072e823dc11ec00761a85027782d1c0d91047b8cf2813bc15a9003b8d4283ee409de06c90134800ec08f60b43071386564321a0e590f2c868741a7602c88747c13bc0989088b868e879140a3a1ce50277805e214ef0a95079c80e9412b20599002e813c407720a7685fdc006417f50a77853b8222c05b20fb907474222e06420fb9016682984111602b10e5883f940fca0af7000981f140e8a052104008228c0182097e8009c280406421ccd000983994101a0be501f28349418a20923016b4004e044a0013033487ca4058200c1059081fa43b3207d702994004e1bd200128049c14640ec200928445c222c35ca0525040086c8412b600c102028752414cd088b80428222c084a022506f480dbc10560da3040c833cc0cd21f290160876640dbe07e88445c089411160b210c908206406de082b0679819a43e5202c10ecc80dec0fd10cf387dc833cc073e046900048139a111700c10fa0810941b46081d04454368e06de19a506d14024e129a) (ReplayFast.packedGroup 6 0x6bb032c4204e17620f8d02c08617408ba031283fdc28040ee6039303fd8255a0f8f02010f9087654042a181483fdc1684374218790ed0427de15f21bf106aa8155406aa1d5504fb414ce12420c010000427de34420a950e3c82be437e208a506aa8155402521ec90caa8255415a206810420875440a7a0e110f2a8395402fe193d0d2a81f0413ed028385008080405420371049086a8438020c010eb881ac405060570834bc0804042a0e35034b81982095706b10407c378412420eb0834bc7c840c3e094a84a3c7c841bc20b110490871840c3e03e904a341e1e08aa03dc837dc7e541181074f86008680412420601075883804167f0a010358815c43c120b3e840dc20e412420438832fc197c05621cb10eac83f9410360cc10150824841802073b050081d3c014a1f25037d41d3e109e0a01037d8212a10370de9050080c84108e0a010399862640df70de903ad87b94127a0832832fc197c31321a850387c28040402032103878659412ca0165068281bec3a4a00650215868c438c203090ed8870143612050901d28206c0b620d59009e41bee0df6042b03a780c8408560787039f8072c0312090901a880c240d2d070f83878203c0a420801037dc200c0df5080f810080c843e4201730042837a410170a01010080c8410160787021580144346207d1039f8072c12421c6103008018403120909000480d4415620c01021c837843d220231017881a5c083e00010f44866243a920d49014480e840546042f00228252410720d890152811e434e20469016c8117c3bba06dd0f1e818f41c7a00810f80825fc101e01dd04bf835440bba0edd04ee87b74095605328405c280404020a85014281bec0a0d070f8500865640e1e080b03fd81f1c12420c01021c8041412a20de10d028204c102e0201000081c24085606c28405c280404020159072c8202c3a4a0d250292864940f8e042b03bd4202e101607c703cf8248400121c0106f08109c3c02090103c741e7e064207c70490870041bc204270f00824043c4a042b03c381cfc03960ab102a4817e4031206968213c074c0fee0337021341f1e1322005103978109e012e042a832fc2ac40cbd06fb811281094350a042a8021c1b9c1c8204e70320829040085065f832f81bec084e08990db481f1a084f0321021381e7a0df7077f04ac81bea0f8f032103e380094084f1fc507e28109a0f8f0201019081bec0f8e079f804281e7a0df709c502a282914118a01c5026281e1a0f3f0a01010081e7c084f189906f486a140f6e0691054883f44012e078783c381cfc085507878ec481e3e0396042a832fc02140e460009029d8197c0f1e078701a881dfc0e7e009704ac81514148a08c502134197e3132046f03898025c0cc203310374814140e12046903b380c840e160473032f81bec0ebe042b03b14197e028a0819021341bee350a0a010190810ac0df506bb8ca2868f20d2f06970f44808c438c21a31004b81aea0d2f0585021381d2a085702db00f980214084d062f8408868840ba20e99056e87b020127011500494109e14020009023b8124c0d770321032381aec084e062e835dc2ac40cc203310384811a40d760693021580b620d471f990312410ae08be01590215838f40dba063d07dc825fa0857042b071c818e4347206a28215c02043e020fb9021581a5a08bf1ec9076e410ae077206a38180802043e0206a30f9c810aa0847079105c8410ae1e720a01010080c840856046902118248438020c01031782ac40cc20709022f8000417121c39032f8100431420c39014c8228a0c5f0201060082ac40cc20709022f835640001041784a68105c06da062f0331869a405621a510eac827a40fca02d706008722434021b310490871840c020a91015086fa402a2088906b88122404160d31016e868f41402032104ee8077439ba1d9102998152c07ee0fd9033a81f6416aa04c90103877720a670321043482d840a6506638e8087c040cc6064b0cba833a409d218e90014807740bee00f50354819ba0cc71d010f80828a435b2022904ee817dc15b2066300878138407f5064b832580f740bee02d8831fc02043e0205d10ce081a0412820a810ea8817240c7e0880831dc08041bc20d710490818041eb20eb1002886d6416b21a01031d82804040205710cf883624081e03588325c0b340c9603a503eb818cc0c6e09210e0083004064200810f8087b64168e00610e348140c021e0b29051e8108409160c9085a3c2804060202010e8080c8401021f0104088688431420b47014c838243c12010f0000810041b521e110e38879a4390200330cc08160434820e1101408050405c21d610340821043502094102ed803dc0c22088d0ffa875443762023d045c828440b921c3d000687c3402fe07c100d4833d400621eed0fe8830f4087a183d0cc8820f4082107d7843482d840a060de1049086d640fae01088281c14cc0641064b8e8080c843e021a21016e8192c10d20b6106848140c31421c69008781384084205db0d20838440e321b190e48863640d020841067082234384208ed0d088144437620e6d05f087c3414d202e10cc087704049a003d0df0822b41f1a19c90fe88315402221fdd0747829320a07030106f08248416b21ed902ed813843ac2050302958053c34820e1106d4863040d0208410f20822340a221bb107ee816043e1a07dd02ec87f44367219c9038686a940a11064b819080e940c9602a1034882484152219b50518874c41bc20fd10698816fc08d2003b0030871a43db20b4301ef83de415121c250dee8616216870b430713400ee064218a1001d80a641ef21ed907134192e14020301010080c843e421a0901048192c12421a2d0600828c41bc2045706988628400760299038480f7c000207d90f6c81b641c4e0c390ef0868c40a06052b00a7871841c2218c1001987a443b62084102c080ad4008205d907c0861a40b61064b8f908014436b2064a8317c0c843b1203890c50837841ae21ca104908180435420eb10d0081a8405ae062f01ee4122e3482)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57f0c5083684114205a1043983d041661092f819b80cec1135042b828c810aa1137089b01ee4220e1c120b8a844dc0804113609ab05c58000411060cc08351c08043a0a1c7105e78656437e209a10dd081a8a0d5700810f8082a043aa20881065e832420cb709d701ee41a8e07720f390e7a87dd41b6a02f50daa816640d461f390647c020410220fb904ba8674418aa0c8f0f28835440cb6068103ba81104071a06ab0497870a40845092f86a082654125e1ea9063d41a8e3e720d5103514329e12aa0cd08351c3ee419cd042381c38108c00e21cd90420812040d450c7b8040831ec3f320e8d0420819040d1a00910d46812f4063208810c5e81452198f020105c58220e123e0882837bc280406420c9b037b8331c1e720ca7063b8325c0dca0ce50e0c8139403ca0c86864bc37a4190609a10dd080ee40602008104088325c0f1a013904c6878e40c721a390dc682e34031a18a5027b8330a192f059906da8325a18ef0c770657832cc196e0c970655413de3a021f01027b81664060200810467874043e020c8706514325e05ea0c8786438325c1bd20c8304d0824fc04020c93015081a4406e20921054886a8418020fd10eb88000409be00f08263c378407dd089b8600868041242060107008226a10cf02a1043383304123e0660844dc3ac408c2089a85d7c71c4175e03dc83a9c71c4175d09ef810080dcc00020c010d00824840c020eb103d4838040d6209ef05c540dce04020373007881d4c1fa218b5054886e24171503738100823c4042a037285ebc056434790bb7871e825fa035f0301004086ae415720d750dc28354433b2022100d7822a2175f1f2105d786564080a1d49047a86fc438f20af9007c87dd4176e0bd68567c020434820e1103408210415020fdd056782202176f0db5050080c84176e1b750fd280a64081204c70028868c41fa20bd3049087184152204690f7c870043b621b89034882ddc1716043f0ff483dc412e20a7106b48100406ea021305134131e06620661023487be40dd204c70490810541bc2181505b082f1c0886092b0109c1664042504c7875880a840d620b8b0ff483dc412e20d590538810fc1ad204c70650800240b3206ff0109c0b64094e02130f9c83ee406021d01061282d9c0af20b750652822f413ee1d38810bc68a43ba209210dac80a8402120ca085c9c28040402020b06f082c4412421c6107588264400a2089101ee83ad4171606b107ce8252c0bee1d0505c4862240cc20b9304d086fc436aa0975010b80cfa17270b270f904252e1296005104908378404160b9284a5c252c172509ef8500863c434e20b5504f741b9e14020201019087c8411e20215005e81c241ef20b8b0758816d416e21d7105f88248438c206010d508041432621dd107f482c543dc202f101b88269434121a9500da80ba43bc21fe501528645403d207ad031440dce171618f101b982dc216ff0a01010086a4413220291049082a4438021b8905c581ac4316a043105bf81002002700130c624252e0402013101058378416220d710490871840c020eb103d48264407d21a0100008252c0dce06610255c3ad407b906e781008137e042a07ab85c580f721297094b075a872d40f5609a10df88137c042e0d3c83d5c08040f561a91034a863c409ce04de83d5c6c543e4104df819f87372129703dd0f90817dc1716061f071a8252a140f0a0705c78137c0f560eb506128280404021d8901c4816940dce00a50f9282a141f8a04aa8373c2804040206e700d982d2c31aa08d50c4a82254134a053e85a5c2d3c00070a01010080c843a420d2103e281484124a012501628048407520921030082dc40fa205710358803c4066202150c448000a03670525059942d3e01260b4f0028868c40fa20fd10490871840c020a910e00866d41bc20b15017880ea4371205710358806cc16960d25031542d2e14020201000082d2c316a075304d282be4054a1a9480d9c28040402096500d98219414350b4f85008080401e2033105a78259403660865059142d3e3e42079505a74197e0a32065e85a7c08040002021502b883ac40b6a0b710490871840c02044505a74024e18021c890490871841d6200510150822440ae200f101988247c3412060903e3406ce04021d050411803c406621889035883ac40b6a0b710490871840c020445060082d3e336a0b4e8373c7cf43e410b4f858a8212405e203a905a741eae1e7a073d009e8309401821d8901c48169416661b3d059e82d6a09bf04df032c818d412021e0106a2825143b4a0101006080e2416461a3c826fc137c016a0c990f9a80314359207aa826fc137c09d71cdd018086214110a1ac9031e878f413ba04ea826fc280404020eb5026f82cbe014a1f25054280514095704ab03154137e09be08c500e282714098a0545059781b2209bf1ac9026f86cd434320de503d54137e09be1e65004c831940f5504df85998137c066a1d35029086f94164206e70315826041bc21a81010b806cc12421b91069a8264402fe072f0e7c8024c1e4904df826f86b143f720b2e826fc1b9c3c82068103c88137c0692082902734137e07120b23044c86f1409bd0a078158872c434a21d59057b804f41e7a073d0d9e8281c1ae206010d0082a3e127a0b3d016b4281e15f60013019e818aa159f19d10e9e836a40fb90a97818082a5c148a06c9048c8135405ae04e7056787e54073205f70e6e42a5e152e0fb9004087c04140e0b350df682964106a00350fa680b5c09ce0a8f01c3834f40e8205eb02fb81a0431820f4d02e881bea140f1d010f808281c19d218e9007487da41e520029016b807740ee605f70538802a43f2a1cf101b5877d2140f1d010f808281c140601190fea83f5432320829016b8229c01020abb0340879041d7202210e1082a04107e03190da08250433820ab704408630413ba08c102fb87e54373108a78e14827740bee1b990fca873c43d8205d10ce081a0412820a8102e48229a140f1a190503870a40847038702f581d0433a20681021141aee0026) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe704ba82be414e60ad70c7a8114c08ae0001060086804124206010758838040716057103a7829c43c2a0dab020b82ed208af1f21070481c240cc20457049083d641d62187504a982e2c17e2029507a4810fc04ea1ebd03534115e08ae0b6101d087b640d4e03b50e348183a17570b6f057c871e417550d3b8d34869443ab20d3b03c54219e14661b548439c21cc10ce092106f081efc098d0cd7825980cc401e2022502048080419ae0c9d010a8113c07b9004384c183ea40fca04050ea480894350a1f21002180bb41b060de90f9083a5c0ced0d83850b81cdc1d2f0bc7072f83a5c06610043810080c843e42006100218283c012e033106c182f8a00870247002181a4415220fd1004b80cc41b070de9074bc2ac4178d004382ab873341bd20bc684c1c7c8405da0de906038260a10c70e3d0f6e81b7403ba1e3d0d6e83b740eaa0863002183a5a178f0a3305e34260e3e4200f90d4287c8413060d830112828cc11ae0bc7028742efe3aaa0dd88345c08040d16000086e9c280404020a8507ce867c216d707990f6041aee0726092e810dc03041d6a02dc86ffc082c37e20dff010d40dce3cea037283ddc12a40f750013800986694125e06ba8519c28cc08d205a505b580f741ba60bbf03a980c3c0b320fb906da80ee43e7201590fba80bd41e7207d3027a40c3e1c9e087301c581d0a0fa70bb50612863d43d921d55027381f6c15ae05d10eec81a040c8207d285b5c2dac05b1075383a9808020a9f03590358414ce1eb20eb104a9421ce0402087302998219a177f0bbf01c5805ba177f0283021d42dae16fe1bf1037982dac177d0a3382bd828cc059e03dd02a74269e134e0bb28519c28cc010a030e85ebc0c043e020ebd035e82f5c0bba1f9500878149c09c207990d208384407b206810420819043c8218710e42875441cda1dd90642805fc19221ecd0d5e86c64102509a784d38274a061f030f019880f74134e1b548187c7c841fa20a9103488330417e203dd0187839ca134f020104d381d4e3a0a07528345c085412a50a33854a80214178f0bb301ee4218e070e0863076e4206e060200810f2082a04390a058104408031c17b208e106424004e334a092f00094256e3c2a095a8503c0024140d04b38eac80f720de70e0106b881bca0c1f060f025981f9a16ff1c0106f081bce04160b6b80e981bda08571f21007c87cf407ba0425010082ebc0856000101da838d404e20b6b0f9083de4362a06f305bf82e2c1df2081b075842dae176a0b6a8215c300439121a010490871840c020eb1015080fa41c02038b05c581ac408560ec9065882cfc178e043f0174410ae140203750200865c417690c3f81dc86264187e03dd021586714061f1f210187830041465030f8f9080c3c06620bf1066080a8408a2037104908180435421c010178875c40d15042b82128374e13ae02cf01c5430fe084a03210f90830fc1ba60c010e448680412421c61030083ac43e62005101f4838041ae200f1005580f740716042b02b8806d43b2a0609035380ba40d4a0abd05cf82ed21ba70dd302028752411ea0af90e3c87b6407ba0bb50100832c417a6033100788102415620001037381c24185e19a501c587004124202a1021f81a9c38d2063f061280f3e09ea0ad70c7a42f4e0402005105e98248400021c0101c580f3a1ba70b6f01ee430de09c600ab06f0815dc1242099104db42dbe16de038b0e00838041242060104c880144340203310078826da0e1f094d0387410ae0856195907d4810143a921bf1047a82be438f20c370198803c40dd20dd307dc80b6400061e650d6282ebc0c7a069b00494000e3e720db501808740400060d2d02bc865e416ea192d065281b14177208a506aa8284c039206a906a8833ec17921e8d04cc8088415521f490340827ac194d000380018369407ba042505d780804042e046500d38024a042f02170eba81aa4035d0217850080c84042e00930354820340cca0f690d92864941a3e0523071881e92042f0201010b83da4034d0217810b81bbc13b50217850080c841c62069b04068199400ca1fa5010b81e920d3701a7010041bbe04020be70c928069e0dce01a7000042ebe175e02008001c000c14260a35016e830a43f920029052c8696401260d51037781a6c028e1ec905e380e52175f1d0505d741a6e185e069a8377c30bc140d0093865080a8408a203710049824840c021aa10e0080bc43ae206ee8509c284c027a067a8509c284c07121d8905a74000e067a00030c90430de0642005103e883f4412420601054887004180202f101d481e243712069106508682404120c3701908201c3f4a034700844201e0dde03dc85d5c73d40a4609748411c080410460bab0049800021047005104118201a08570425004282dbc07b90dff8355815dc14c206ab06ff42dbe3b9a0b6e80d3c7734012506ab816682984041606f68603c773407b90347809e82d3e3b9a0b4e84f7c03043e82092e85b7c2dbc13dd09338eac81cbc0dee093304c84280e3b220a028291c148c0fb603470603869040d3606810fa8804540d5601a6832dc39441849092f816681bde0dee046906f480214399a06a3835180ee43eea092f0cac875243e0a1bf104d086e840cb6094d021586d541b6a1cf50f9c832fc1e7202f504ba8334c0b321e5106a8863d41f7208d304ca82d44191e0ce68215c072c0855065b832d808043e42037f03d580f7410e60cc7048f8330408460b30848fc7c84123e1b89054883f440835091f850080c84171606b10218838d4123e0661002881f441fa20921030082a44380201050c2881a4408020ca1064a8222a198f0b09030082dc40fa204510663833020ff702bd0e5e818921117088b03fd4108e14020321015083b8408a203710490871840c021aa10cda87a4430a203a90eb882e2c0d62043101ac83324192a0f4102d08116417410873870482e2c1d62011f01f941eae04020f79010a81eac06420eb102da82dc43ae209210e308180435420de1050286c2430a203a9058480dc41942) (ReplayFast.packedGroup 6 0x14304bf415ce0ae601c50c62868740efe02c9046281514098a0a4505308099c39ba095700ad81aec01e2033100bf804c404160de106b882a6c1242060104a383d641d621a0105bd83a2a02ff017f05d94099e1d6a1cdc82b9c08043e420573013386264044a0ae3050080f741d6a0b6f0da282494024a010101b9879d410450b6f85008080416de1f850c4e825141d8e031b05d381ea400fe0436875fc733405b200ff853086264095600ff0042812cc1d7e09330d428261a174f05450f3a82e9c081a02f10e30818043d220b7102a74261e044a042501008261c16fe06f30519824840c0201310028868040b7a0baf000080f740d76015b02994261e07ba0a23035d8056c130e04ad01cc8135400c604da80adc056c062d06bb82fb81d0c0d7500638f80800240d821ac10031824bc02b6014a8499c6074103a052103978264412420de10105824cc16790ebf8df886e8413420ebf0529807fc15b604d700048018c125e0091042087e64166e052f00ad80e4c08d21c01035081d0c12421aa1044f80a84394202c9026a80e641ca61f9505cc811241aa21cf103fd80c0a166f0d3d0e6e82cdc3bb904d7826b80f740a5f052f00ad8269a09af0469026b8687407ba024f01058001c1375024f84978056c049d09bb810583784394209210d5083ac40d4209bb054b403fe010a00ff071d86944063e181d040e814840e5e02a705bf437fe1bfe0a32818fc6a14063d031b83d480bc41242060106f0811440635031f811280804084a031f0193805ac16fe06f30519824840c02020b07ac826443bd21ca105d780a6a1c770de9071d80c9c0abe016b052781ddc14460e6b016b805fc0012020b0e5086a840d420aa70501405fe059e017f01db41dde316208b103bb8288c36aa03c706f580b3c02fe0d06807fc1f9437e21ba104d083afc03fe0a53007f81acc0012020b042e80cbc140506b38167824bc02ff039301ee401fe023e020a8501c737414060d3c82d3c0b3402b21d5501dc8169c129a1ccd05008080400fe017f05e687b240d660a8502d681cf40fda1d5906e983acc0b6906b386f486264010a04250567405fe044a017f0359401fe3e0206690f9483ad41e7a073d003f82f34195203cd075e817741dba0e2f03f381e0c3b221a41070881a0410821c850ea88010411da0511040d81c6431b2022f0c608043c1f5a0bd6840dc7c041922081b0336836a4021e01d903cc801da00ff0de9003f4169e0b4e0bcd0f6480a2c1d4602c1075a81af21d470ea30eac83cf4027a033d039e82cf41a750ea3875181ace1bd21899035943a8e14020201054283e740b5a05ed03f681cf433e21cc102da871843dc20ea28145c08043e421e61010c83064127a191d016087564398209bd01458025a0b4f05a70334805fc31321ccd0112837a40d6704250042834ea02ff0ca901e6877340bba0edd03c1869040282068104a0875440b92017f035481aca0b4f0de902d38199c16d6189905ef8301c15160867032f8276a15170a2d032f808b213b7062d02f6827b413b508678e4c878641a750b6b8eac800640e7a0f3d003f4199e04021f210f30839840432052500ce87a7418321f2903548199c3ab2093c8717c17741c5e07e705b5401fe067a013d0567438be1dba05dd002f838bc11810933875a824ca02b706f700ad42b8e14c21dcd0d1e4197e1d12065e85f9c2fcc184a00c10571801fa00ef04e1064242fce07ba1d59075a8309415c60cd705f942b8e0b4a0cd78021818ac1bc20d7104908180400a21a01066b42b3e1b4a04ab069d4206e01021f010d20838440d020841054087544008208ed028883244045e0bb10c60822043eda01d9040d408be3d9a022f03cc804440bb20acf0ce483e040fc219bc8117c0c04348203d90340819043c821dd902c0831c43d99097f8354825fa1a771d55069d808bc129a0ae30234801dc174608670d4280e9436aa0a3305d782a2c09ce042b0405873c4177e03dd038d82ed41562046a8405c202c31e9042b871887b240855046b823581a9c087e02a105dd80a0a10cf1cc101b08219c09850e2f87178020210cf1a850433438be0f06010f0d20805041c5d046b819081a94121209bd014481eb414c6046b00de42b8e08161a85057180b6c00a21a3107e8802fc12421c610548828c41bc21e91011886c240d220def055883a240e4e1c31028c81c3a045f1a8504edc276c1466022f028c8393c0e860bc7023481eec334a0873000941eee0f76045f031781354095a04e7062f869040282068104a0875440b92017f03594317e01021c81021081e0c18be1e110533800840d5d062f8317836ee070e0dbb05da418be3a0208cb05da80b9c00be08c70f20826040d021a8102208690401921acd06a0872040f061f9102688053c0dc2198104ec81d5e0fc207570f60837640c5e05a905e84231e06021d01062f8050412821b4104634117e08be095b84ad8129a0f770a01010080b4c07ba039a85e3c2f1c04d7026b0165408be045e09d701ee408be178e052b823486d54328a0bb5027a863d43d921f95002f823043d8218c103cc831c40a5509d784eb80d5c334a022f032d86d52045f1b55011780f3c0ba219c10340825043c8207410da080e1c040600d30e7a81eec12e9022f81e780ed40fcf05d10eec81a040c821e41054080f640fcd09db84ed808ba0a67069702994276e13b606a905d580a8408a2069101b8824840c020a910d508700418020de1058483f443ae200ab02df80f7436aa038b0195829ca0b7f05bf01ee82cc40402075301c58220c00010bab85d586d5407ba068b03a981f3a14e704f505da863d43d920a73056b41f3e3e4200f90f6c86c540db20289021f868240d4e1c6903e7819840356063f01e7406ae0402063b038481824000201ab02e541a2e01560de106b8824840c020f5907588014434021f210d8a80a240612068b033042eae17560c3f8055835c40c021a010daa823d40f920c3685d5c0f7417560e310f6486d5408560c3e85d5c6d540402075305d5813d409ce))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a3840881744071a06a2875fc1744076503af8f9081f24075d007b8180817441d8206810d40879040e820e81003d81602071f03b1046080e3a01c707b1007141a8e177a08c08503c1a0430e102b7819082644052202b7049082a443ce20de10348862843be20ca085c9c6f843301021b808f8264202ff0661038480002159f07f102004018e140203210200870040d4209210d508178408c21ca10556862843ce207a085d1c11041a81044b875682202143f0081040882204177a0a81034080e321cdf064107204177e06421a5103e486a4413220a510148824840c020a9106f0820c40d2218a10de681d4e3eaa0ca08519c02c4102a0a1d0e308081208f70cc101de802c201b71d010eb08084408421901006380f8401b504b3818087a041d02001b034086a043c820a8102e080a04018e0d410620810843362194102c0412ae34820c80801bc02543ee20d41064086d04006d0c078180874041a0205010c8087b720be70db50fba87ce405ea189902f98301c095604b3023d80214146607530cd28177c0e8a1b450290820041cde04c48519c24f4167a073d05194177e0bbe0a1f0225824f417460752850fc3ee40c8a073d0522805140ea60a1f0f3a835120897044b04f28018c1679044b85198112c33ca0ace8519c7374367a0e6e82efc34743c8a051d0e72839bc02f105f3879c825640b320c070042817cc084a05df049e875641d6a07530cd282e8a0bbf04ab02ef81cf43ab207530cd2828ca0bbf0acf059e8177c02fe1a3c82efc0b340bbd0acf8eac82b3a0bbf04b302ef8086c172619a5023481d4c140e1b3d03514177e1f721d9102ef83afa0be706e5007486da403ba0c070eac83ad4159f0acf0cd28018a02ff0fb906f4805fa08f700c1023d4112e1f720eb5017a82b3c1cde19a5056a8112a1d7f0fb906d28287c1d7d021b85308086a17270b9307e480514103205f2810dc0894350a0db5010d81e1c1f921fc9003180b720f0f078704f74018e1f7200630567428ce1b6a0fb901ee877341d6a075305d180214044a0425003142e8e35ca0525040082e8a1cdf0a95073782984084a0a33010587284354206a100e982b3c07b90e6f8737810941b6a05a7023480b6402b20e430ee682b3c334a1f75017a816641f721f3902254390e3eea0fb9072181b74176e1d55016e4390e1e720e428737c36d408f50e4387dc81b7405ba1add0f6e818f4143d05a78fba80894040205a701668298405ea0e43073783ee41bfe0cd5056a805e404d206f68721c3ee41d8a1b45036286da4178a0e4282d3c3ee40b4e1ec5076286d140d8a1b6905e2825fc020105a782d380bd43e72057301dc83ee41e72059904c1415ce128a0572823dc369408f60a5f05c98010c09d618c5008087694128a0d4504808218a00871e65079a874d4358a004285c9c1094010a0b92823dc149410020b33023d8071200870043066b80e243b120fa907698296a09d70de902758169419aa0bf28275c1094140204eb005281cf43b9a0cd68275c021419ae05a78ee686cf41da50bf387dc81694148a0ad50e6a82714098a08c500bc809a439ba01590ee682fca00c702f50225834743ed2006302d3805d409d500638166879d408aa0545040c825641d7d044b822580b343cea045501c9870040d4209210d508264405421ca10031814743cba01c900bc8288c02b606bb04ef4018e31321d010f808082c19420cc10434835a400c619750674813a431d207690014809a41446015b035d81e5a00c70063059081cbc32b20ebe8031c7c041446015b035d80b2c184a0ebf04ac812b4073204d5003182b7a089705a700ba8112a09d70201022583474163a1f690cc2813ac0a89044b8e808112c380206a1049086a8405421ca105f5832943cba055503158010c1be50beb8c4c818ac00860bea82d3c169c3cba0e5d0d1a8287c0c6905a7817a83ce41bd202d900ac8169c0052017e85d1c080405ca1ce502728179403ca01650ede8025c00a209210e00830040896039300478169c3c0107538e6681d4a08f705a5002141d4e1402020103a9802943e4a03ed0f2283cd402320e450074877941f8a06450d8e869141b7a0dd30758816d416e21b890eb88248438c20601054886a84020a19b5020a83784140a08490c2880ea41fa2037100458051408f606a906a2805640b4e014305d14022e0c56008a823dc11ec0416009f019d8051432b21bf104d086e8414a507538c4c80214159f0de90d4282b3a09d709450d64805fa159f0acf0212813ac02b2095903a981aac31890753810081d4c00021a01016c818040de504eb8f9c816641b6a1f75017a80ee40d560f3907dc805fc05b106ab810081aac0d760b1e8567c08043a0a04250f9c816643eea02f506da82b3c08d20cd70354813aa159f0acf0cac80e940efd0acf879c80ee41f720acf05f98309413de02d88567c3694159e02cd04978252c01fd0acf856780b621297000904a541dfe084a0fb90fba83ce405ea1f3902cc80ee41b6a0e4303bf8099c05b2015900bfc2b3c17e5077f844381ecc3522088f02d28280404021f21044381ecc19961a910758816d416e21b890eb88152412421c61030082a44354200f901998041432621dd106f083fa4340a0b15017883f4406e20661047881c240efe08e28133c7c840d5603d683bfc7c840d56056680adc0b3402b505f380e4830a40be50ed38ee6818f41da504eb80e4817ca10c7069f002143b4e13ba06dd0f6e838f403ba1e3d0d6e8390a0be703490fe4817ca0ae70ed5049a8155401ea057282f9c00a41c850b938fa08010a1c87097f0212815ce0ae600430721415ce1cc606f7837b830941d7e1959072c825643cb20572837bc669405b206f70105837fc00120de106b8815dc1242060104c8801443402033105118281c172605f284bfc25fc1307015904c187554143e0ed284c1c109417e5097f85e680f343b9a0fa900ac825fc143e033d016e8260c0d3e08630e6e4287e1b4a05a684bfc6694067a097f04c182d4c00120a1f0275425fe184a) (ReplayFast.packedGroup 6 0x67282cbc0c04010205970c6082ec411020581026c813440ca506eb8daa8246e0f921fbc85e7c08043a0a0c4305e74194e01020eb9011082a0406320653028a4253e0fd203950ecc8253c1c320c29016e8246a19370a0101908326c3e4206eb03ca8320a0dd70097063e87c14066d0c8386418310e3e0a1fbc8519c2bb414650b2b8de88100217970bcb06504072e3afa1b7d00e582caa0b2f008102cb8310c3efa1cf101f881bac0d5a038f04e4807ac05fd0b2b80f9875f2136701f3027a427ce12421c610f028081413e50697847a86fc41f790b5b847a87ef2166709710fa283a4213e705f1000a42c9e05b2194901ee40fae04021f210d3880fac38121eb50f9482c9a0fb707db0231868f206871b550ca280b62165f069305c7c27bc31890af7857b82e3c165e034304f98051417ba007c84f9c27cc16660c248593c2c9c0e690b33806082f743b12038902d282ccc0efa087d05ad42cbe165e065905ee83ef2165f0b2f01a1c68d417ba0f7c8597c2cbc13de0bdd06be82c8e3d4207bc8597c280404020eb5059782c8c10320bdd03be42c8e164609f3851a82f7430f90b23859982c8c16420bdd043e42c8e1646192104f986ef40156056106b0836141bc20b1106b88728412421c61030086a841d62099100288224407d21a010350815c40d620343034b808043e4209b3020482e24165509f384f986ef4011f008f0055427ce04021bbd0055837840aee092104f942c8e17ba0389023e82c8a15ef02b10e58869443ab20af7000782c3c018a06350f5083cf2161f0201058782c1c15f605450f5086cf2160f0a450f5081cf215f70afb06b88180434020b070f5082a3a001f1da504e287a8402790afb850082bec13de062b049280494098a000f019e42bae360a0aea83a3c6b241f79082f80148651401e9083382aa865140391073384f781a4c0cb10a57822086d0414ad084b84258246404d218c50e6e80e64095a04d504f78032c0185084b834983ef436fa07bd053e869f416fa037d0ebe80d8c0185044b8dde839441af909f38758827ca07bf06e10c884146e1d12051a82e7c330405420691049082a440522054907f686a440b9e0f3101ef40e3e0102038f0340803240ba219c90460823441d5a09d9050f40e3e0102088d054087c340762038f0dd880234108206410f788623411a219c904ec8112a04ef02770473425ce140203210f90874841a4205210dca80484075209210300830040fa20451016b825ca1cdf0e6f02c04281e06020081035c86ae437ea0bf501fa87f443f2a07b10503811c217270681042081d0434220b928435c248410d5084f8e30822443029073b850081004034202628423c10440b010723839180ac439621d5907f28211c198202a10490830040e760a010427802943e4a075a8427c213c1402075b04254211e1bd20a0101908211c140207330c4c81d6e1bd202010f9081d6c3dca0ee504198086435ca02e504178330418fa07468391c1c8c31321a85050080804064207f70cb28259402ca0d0504018749430ca08650032807cc346207d107e8871840c020a910424808c4308a02f103488330430fa07c9047a83d1417ba0f890cc481fe41ab205d68401c200c064201f303b381cfc03960189048480d440612047683fbc1fdc02e6052104008200e1006070a80b9c080406421f2100b9802140a0d0a5f8e3c8297a0a0f0de9010080c840a0e076700f9801443462073f00e58248438c200610e34806241212000902b080d4415620c01021c808c408ee041f000087a241a920289043480e840546042f0022820e408f2057d0cbe825f402fa1e7d073e819f41f7a1bbd0d3e829f40b4e047f0624819ac021e027d008381c5a0a0f0a01010082a14050a070b028341fde1402195903fb802943e4a007d02398010a0fef07f700db8260c12420de103a5815fc102d074b829281d2a0aff01f30d1883f4438c20a910d8481a4419820ab102bf86c941592053a82bfc1cfc0156057f02a4818cc381a1c7c83fbc1fdc036f047d04018010e0f9202da83fbc260c12421c010600810e4020a1e0504a88378414be07f703a58010c10fa072f0055806da0e9702010f908798418fa009702718072a00870201000081c241e620479041c8677437ba0043007881f240e9500438190831140e7e1aa10030821143c921a910c12815243fe10a5f8500808040642080d0d32834940a4a00010798811e4304907f780e981fdc0ae7033702b94260e132200510397815ce012e01f28391c2ac40e4502af87a287c14198202af002c41c2e044a070a8239c1cfc0ac201ca8385c1094350a01f283dbc34740d8a01f28137c6c1417ba0cc1015783d520e4707230137861f408fa007d03db409be360a0bdd0198809bc198107b78c4c837a4350a07b7034882a441fa2009703b3405fe040202a103488248415220c0107e8805fa0ecf0767039f807ca0ecf1d890389c072c03e5046f801f81e0a0e4700850391414ee30fa0f450ed241c8e0e46053b023741d2e10fa074a8237c626408dd03b381d98310208df046f03898025c06620767019081c2c08e6074b8d42801f403e506938ca283a84347903b381d98110208ef04770f44808c438c21a31004b81a4a08ef0585023b81d2a03e702db00f98021408ed0647809486952092700a30063411de14020477024981a4e064206930323425fe01560b308349c1a4c0def00ab0fde437fe3f721949031e411fe3d9203d1076e42ede06021d0101f0866040e82007100c081a0410821a810d2087c44130205810eb082edc1471063380558082c1f79063b8055835841bc20d710490818040bc20eb1076c80144054200890698818ec16220d710e50871840c021aa10444868040d420a01010087c840c661a0905f881b640cc20331027181c240002047f02b8867c40a621f0906c486d22011f0de106b8824840c0200510d0080cc40812008e85dbc3c4439c10e438614865240db905a783de86524377904b7871e812da13df0787036487a8405b907878ca28652439b9)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51500638234409b218d105de4313e189e02cd002dc016c066d0b2b804087c0410220bbd050f80e343da21b0d03408351a059f0a01016782cac08b5005b8500830940b3206510e788016c3cd203130fde87c141d1e1c15007282ed4076a0cef01678014c19ee0401015083b8404e21bd101318248438c202b70f38828c410921a9107c4870c435fa051a8747c3a3c0d02088d078c82e0c07220961048740c4e010208110c8686db41d1e06810446861c41e320b8301c88258437020d1107408210435021a110760803f437c208d10386863440cc20bbd03748336419e10e8f818087a040ba21b810f108234200b70081002d82bf41d1e068100d68174411a218d1034e43a3e060200810f208223430e20eb9011080bf41d1e0581078c80c641dda04d105c080c4c0a2a0cd90e7e4016e3f7a1f05002d8705401ca0bb501da8014c19ee0691013882a4405220e7a802dc0c040102005b02c081344170202330240808da189f02d906128166407fd0c63844683c6417050dfb84bb8309200d70c910776833f43eda007881dfc6694066e073284bbc25dc077e19a5019b82cba077f1f75018087404077e0d01028087b7400d503bf86da8166407ba1b55027880efc05ea030106fd86434382a0c63050080b6431ea0bb5019b8313a12ef09ef06da80c0401020977049c83ed40f6a1ad5031e830aa12ef03010e80825dc0a021edd01d5425de07ba09768327c02040f720bb90d6e8193a1c57091b0715431ce18e6008502b7438ae1c561fbc8639c2a54010a0d0b8685831cc334a0e170cac80d2c145e089b02254242e06021d0102bc865e4015a1d39071e8242a1c2f1f3905da87dd405ea0f390fde8385c0b3203b9016c836d43d920bb307dc87ef4145e0e0b0d76828fc09ea09750e7a863d407ba04f100948030c0b0e0c810554831243ee2095e8685c3ce43e720d0a8603c7b7409e20c068685c36d4077202f50fba82ecc1a16096f01808020412d61ac9023f81664176a097507dc813d407ba01290278800fc04b60c810240800bc3f7a0a2f0d76828fc39ea18f5001b8314c0b01096b816c8385c3f79089b8f908226c12d5096382a6871f21a170e0b0fde425be334a033704b787a8407b9096f84b7868f201a70395076e813c401bd0e0b8576828ba069719590d64828bc1f790c8b8d20805040d0209410f2081d0436820c8a82bbc280433e206b103f8813f211af19a5019b82e3a1c5708f505174037e1f7200de870bc7c14145d096f8cd283a8405b20af7064d438de34d21d5903f280b5c18021a0104908180408c200510150838041ae20e37000483284198203ef016580e8c12de19a5049d80cb4125a1a3d070b425be07ba096f07dc8166401bf00df05da40ede39e203b704684037e382a0c82871bc38dc05b2020b065083304059603a3049d866940db60083827a80c04076a0c2501ee8020a15cf05e1029a8118430ea0991002880a841ea20ae7043487c843db20cb102a482fc401aa1a6d0d488198400b206e90ff6863f406f200df06288214c002a06810e4682854155a186902208032433921c71061c832b432c20e2a8517c28bc11ae01ce811fc38041ae2023e81edc0804015603db02bb4384e18021a0104908180405420d71005580fba047f020b011f409be08d2026e811fc074c193508478180879040c22084682dbc7b040b6e05d085adc2d6c1b36023f06e38381e3f7a0425070342b9e14c20f4506504381e1c0e0ae700428384a1c0f0051049083784010a00ab07038384e3f7a1f21070980cc401e2034b0705402be059a0a6101058326a069702010f9080d2c11e209210c788378405e2060103e880cc417e206f70fd44303e154a0000844dc1b6c11350a57852b8051c181e1a4100578034a132f1ff10c124226e01821f41019b4264e0e921a9480e1c075c381a01c281dbc3b040ed600c2823dc28040aee00f1005581f44124a01250300861143691080f850080804150a0fc503588203c0155072f823e82f743241021b87f6820520bbf1a5103e48177a09571881006380384150200f30340812aa0bbf05df047a802ac0436072e82efc0c8411ea072f02ef82944052206010548820c40d22047a8137c31cc399a056f8fde828dc12420de10517823d436a90a2f85178235c0add0aeb847a802c218e71ccd032d828dc12420de10d02831cc08a2069102b781804152203a907e886d843f7a0aeb0f90803e417e202950190809bc35da01ed042c40cde059a0c9b864d811a41bd200850e6682f3e179e03b90fba8310c14020201019087c84066e033b01db8264c00020aa505da8226c132e0d0b007c8258c0cc20215018a81c24171608e703008380430a203a90584835c41a9a083103d08668411de0459073880c140ea20401060a81ad400960a59036483f24039208290d2c81534129d099780f98265a1137030100408226c0d721ab9015c872e4037209ab04e5807cc0dba018a84d5c080417ea0d0b0e6a8343c0dba09ab035882e2c19420cc10ff4829c4042a0e090434835a40cc2070d05034226e11361d010f8087054071e07b70d6c808a4337209b902b9814640ca20d1705748004405860ce10f8881a0410821e8104648118c0f0204f1048c81f2406f9057382b986e620f6f0081040881edc0b3206d7028c819440dd604f107508237c053202eb01b38003c11fa0bbd058740bae06021d0106808140417aa02ea81b3c13c43a020081028c8194439e208df06a980a64330203e10dc087a041d0206810d4082a041d82088104688634415a506d782b9863d205d70d950688821040a2202eb0e4681b5c0f410b0f804087c0433ea09f505878146439e20367068b8352a161f057300fa4003e3a02038d007e81a043502074107408660407c21b8083dbc0c043a0205790cbc865f40f920179027883a84195a05c10d4083a040f6e051903288345c0f020011025241ede0f6e1c5481c7c3ce40b320fb90f9c836d40dd604f107508320e09ea05978e088130403d61e81074081a0435021e4105408165c1d82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd01028082f54105a03390f3c87b7413fd064781808740414d209c904868191c07da050105ea877b41bda082d0f3c87b74155d0647800b8191c052e073d070381fb20c8f0b3d0e0e8381e32920eda800bc02043e0219f5038082c0418121e3d000b40a5e06420081014b86694329207db00a181e1c1b371b3d02ee83b743c820e4106cd8381c0d0206410faa86904148218a10e34874b411020d3d02708191a052f0dab018586cf43a1203210c5080a5a07ff0e5101ff811ba003f03ff00638007c070d062b8315802ac377907c785f48224407d207c700f480ba21bf703d101ee403ae01d60a9506fd403ae0e261a850715437ee1bf61d010ef686974077e00ea86fdc6a143a0203bf0075827f407ba02f50fba837ea0e2706c9066a8151439ba01790d6a87354077e071281cbc0b643e0a039700bf808941786038301ab80b4c0cc20a01010081d4c05120409066086a4408a20601048b86114334a0a2f000087e143dd20aac8517c08043a020c9d0552828bc01d609fd0d2e826b4335a035b857880d6a17870201019087c84350a03bf0517803ac38e20bc3015083b8408a206910490871840c020a91007c81d4c38020c010f0286814140a1851041880a441fa20001033080a54362a02af0d4883cc40be205ab044980184160a0853039d405fe040203210f9083de402fe0cc1065087654044a1a8501df828bc01d61c71036c8035434c208fb0490826441ea21a91002c80c543eaa09af0000405fe05420ee1022881a4412421c61030082a4438021e0504a8810541bc21a05050281d34308a1851041880a44044a0201019087c8402fe0c9d005e80c5419361a910711864140db202890ff8801641d86073b0c5082c1410a50ec3850080c8400c205ab076186d4403fa0aad014680d3202ff0b170d42805fc077e1c710075828be0d920cd50e6e805e4123202690d6a87354145d039781cb809dc04020dbd06e983ac43ae209210d50810541bc2037101f982f2a072f027706e980e5c178502778d428255a1787075306604255e1936095705e180e4a11f70321020a83784314203ef0faa823ec04ee005883a9c0c843e420bf1006a869840cc2005103e883f4412420601054883784106206910c5081d4c00b10dbf86df81f0a0e4f1c310393813fa170f028f050080c843e42099b0601810143a9208f50d7687c1415da0d4504a286314170e0d0b0159416de01021e5107288232c0b6e0ac701e142b4e1ca20ad28517c28bc08d20ebe82cbc0e4c066d0dfb838983092132f1e0504a88265a00df006700374215e04c21efd077e8074c126205f107488215a12c71f21002883d440e6a029505754167e1402053503d48264431e21ba90d4881d240a921a948081c1c241e1107138e80836940e260ebf0cd68040c04d107138e80826b402060918875fc6d543a0204f1075f830b438e2035b038983ee40b3e190d0d648166412c5071384a68397c0e260dfb02cb8308a1bf7190d0d6483ee412c60dfb0627838fa12c7096306418034a12c7094d072f81c4c0b2f059706fd40d6e0402035b01698000406ae1f7504b180f74184a0a5704a681c4c0f460fb902cc80bd431ea0dfb03288016c07a20c43016c41e8e1f720dfb02cc80bd431ea0651002d803940f4603b4802dc0c0400b600c7073781ce40145005b802d80b6214af0fb9052b813d41b0204c1017a81e8c076a00e50dc08244c115e0e570fde80844112e08d6852bc13d40b3202f50fde82bb43e0a1aed04ba80b6439ea03d100eb8295a12c719590d648153415fa08d704b1403ae3eea010284bbc73c410fe08d08081c7ce41d7f0f3901a7c0ee4069d06278e0a807ac38220d11031383c3200df0301003783afc3d810e6f8180812cc018e0781052082e041cdd045b804a815440045096384b183ef40cfa18b104588116c19620bad06608040c054209310490864c21c7f1ed5038987432069f0db5018087404010203dd027880d3c0d721ab9055c830a41c7e04c1032882fd40e2603f481a7c0d3c184a0fb904bb803ac14020321004080b34066e09c704ec87ab439e203f106868072c07a619590c8681db4021a1b6d02a682bf4143e1c690356833dc3cd2011b03f880bfc3afa1ae90fa681334059e05cf05738034c12420c1306f08033c053d02ff8ec080bfc37010cf7818081e6c0b020cf70f2040f4e060200810465821fc11020ead035680f4c14021e69008d81fc437a204f5006f830ea03970a010040816543daa1d0d00e5879a43b02011b03f88071c321a03130dc081dac01f901cb818081e6c0b021e41034081104071a031306a04271e06021d0100408271c32b21f05043f8072c098208d10c6882ec40f360d41022081a043c82061103a08160433020dc1020881204165509c7818087404138e0e8f03cd8014c1a8204410340879040e8205810cc08318c19de00de8029c0204321a076d008686db40a9a0afd0029813d400f608d10c688287c09b20653067bc1a040c9a04410726832b200a703210f90813040ca21d7d0fa68133435d205cf06b482b9c12420de101f78035434c204510c508180412220831002c43a3e1d1e190d027a8019e09820bb10ec08019a1d1f087f027a81304176208d084e3c280401020595046687b5409820b2b0f3482ec4023608d1068786f4433821dd90ee4825040c82045b0da081bf40da20313054f425de129a0e5f03898165a18c70c3906e0808dc02361aa904294072e060201cb0e788194418c606810220817441a820c410468818840f3505978627863d206270811018940d3e1f72059901a786564321a010d0d648153415fa0c2502cb825dc09e9059781808253401be04c102cb8235c38fa067d07de8116c066e02cf0d5482eb43cd20a7d003d87b0407e20581001180584138d08d78e7a825d4196205ce81a7c232c184a034f04bbc1c4c12ed03bf81df8235a189f02f50fba8313a06271ac905de4313e06021d01004082044189e05790cbc864b4177201c906568194439e204410da081a04128202210540867043b1a) (ReplayFast.packedGroup 6 0x5ab802881f441fa2099784908180415220de1041881a441bed09738c4c81c2c0b860dbf0fde810cc12e60bdd0612410ce360a0c2484b9c25cc1849028383f280b5c18021a0104908180405420f5106b880a0a12e700c10042825cc048d0283851a864841bed0dbf82928200436420247063e4170e140218d502e141c2e140200a50f9280514048e007c82e1c280411aa097f840c8091c0ef9097384b9864820e4f05a506be4102e010204810205407ce0c3a0df68205c7df40821024780608091a187f07e903b087662099f0da5000f819a43e5202c1075a81fca0ab701a302ad437de1bee00ab00588050e06421f210e848035431421f55076641fce0fe600c700a1863843502018101ee8133a0fe703dd03f942bae0f521c35049086a841bc20c35005583fb415d509f387a8827cc143904bf8607866020ab703010040865240b36055b025f869b20b37030d006580b9c0b3505a386b8820c401560aea82adc032c05ce055b076d8168a1d9f0e510daa4168e3702038102d14007e003e0ecf061f8102c08d206eb054a8397e1cbe01f3074487ef401560de106b882ac4124206010324802240e4d01f38d42807cc00a207d10490818041bc20b0904bf4397e02de0e5f02e1803ac0e161fbd0d4283a24198202a107708114406e209210e308180435420439051886814109202310d84820c43ae21c3106df828040402032101418100417521bd103f8867c41ab200010219820e41ef200bd0f4483e2400c21d090284875240a92099702d54102e081602db037b80142187f1a85061f838ac0a560519072781d0c04d6046901a78669410e603be81a7c0d3c08fe06eb06dd87404096608cb05da80b9c00be08c70f208232413020681042086a0408821a410064817f4359a0d410e4081e0c3f2204d100a781b8433fa198104ec8111c0ead047f823f8256a069f0a01010080b4c069e039a8135c31cc04d5052b82958275c0f0e034f01378119c19d6184481a7c74040e26034f0616871c406b5052b8639814aa187f0c3f054a86514162e1fbd00558358407060de10588835c4394209210e3081804354205e1075887cc4132202a105ac86fa4111203e90d00877a4011206a106988196c1bf6068b04d980f7407a202f68345c1a2c167d0dfb86fd80cbc14c60577057686bb412ea0c8b0e7a415de04021f2102bb8000401f20289065886a44341202710174415de140202010e8287d1412e205770d48867c418ea0ace8645c322c028d0a6385008375414c61c7104b8867c40fe204010f348035c079d0a638500808043e42000105528298c362a0bf1007c8682405d20e350138867c43522197106c282bb435da0401023d830e40dd204f50c7a825d439ea1f950107816da1bf70dfb058d813d214c703310c848298a162f02010fde802ac1ac20de10588835c412421c6103008264400a2089101f4868043bd206290299811fc162e000100e1808040cb6061f033080cc4062a0d85052186a420c3f1f21030f803e4362a02e9013886a441b0a1aed007881f1c355204210645873d20387065b00e142c5e04021d0502048198406620469058b8070e13660b1b81ee80bde09e202f68299c08043e42063b02998741408120b1a8299c08040002053281e5c04d40796027482c3c1f2411ea0c378055835c40c021a01061b41bde12420de1037b4290e09ea03dd0c7a80f4409820a4302c38163c18a60bb500e1862c412e90c3f8fde830fa167f063b059f832c4140202010d0480e840c860931072582ccc369200010f848040a1d9f02010d3480ac439621a510eac83f940fca0787076781d6c00021a010300835c401561b5506898112c1c3e03d103de4387e0f7a0e1f001f86df40a3e0d090e6082fec34fa0783053e4344e08961d7d01ee80f4405ed075b850080804312a011d02a286cf407a2075b04f68394405ed075b83be802ac1bc209210c3a839441c3e003f0c0c81d6c39021cc10e468344c33d90ecf8d428080400020ecf025d83004340202d304908180408fe02a107a8835c4198203ef01d18212c0e56046900414007e00120143000f8285c1d761a510eac8151439ba0ecf00eb813521d770ebb02a2823d40f920c02875dc38ac36a90acf872582b3a142f0d7d03be869441c55001f832d8007a048f1b0505ee834be1a5e0fa903f2810143a9202250d4287c84048e02ed050b837a43e420ebb033b4285e142e0737075dc31cc1cbe0ebb01984091e040203210f9080184048e0a0f004b80cc4043e0be28123c091c0aae0691054883f44012e0331010fc37a41d770ab106394155e0aae1ccd06f4831ca1a5f0d2f0fde4077e3e021d7506ba815d417ea078501fa8077c06a70301004086ae437ea0bf5059c81e1407ea06dd01a9434be1402020106978359e179a0ca901e6829843b9a0019018e874741f520d67075d8087c0f9607e3068e879140a3a1ce500e4815540b060e47049086f3438020c010418830d40c021aa103e8870d4066200f106c98181c093e0ab100bc87a841215021f849e81cf4167a1b3d010f80b72093f0a010d6487034159205830490870041802095107f48127c032e1a710c7883bac1b960dcf05ad4359e3e420da506b38266c0c8e0f51050e820c4186a09210e308180435421c0100828781412a20fe90502808140fa204510e1a80cc401e20b2f0fba814da165f19a5059781a4c11fe0ce30ca481cf4167a0dc6829bc0b6407ba053706da837a405ea0bb502cc86a14025609ff0777404ae14d209c9079c87ce43e02012b0c568005a0c8f1d01019087c04379a00b10ff686ce40c8e1ad90546878e4037209d500ea82b6415d21eb904ee82bba0c8f030100408191c127201390edc83ed40f6a0e3906dc82e14376a063d00ab4191e1e7202d901dc802043e020647076881914377219e504f28772404721add02b14191e05ea032100408191c13fe0edf07dc83b2c334a194903ed8050c0f0e073d059e8366a01df0e4100774078e03c60a47000d8620401c2072d007943b2e07ba0eca84ffc0c043a02)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb90612813d40602008102cc86d5405b203dd0c7a813c41e8a1f050e7880aec076e006f03d38314c005600670c60816043d020881026881a0409b20652815dc0204321a00e50e0a8232c076a0bb5015d80f3c11a218c104408136405261cf500f78794408820681032940aee0ba219c10340825043c8207410da08080c153e1cf5015d825d2072f028f01cb418ce34d21a510eac8006405ae0ec706008680408d203fd0490818041c2602a106b8818cc087602cb0729812ec10d20353079c838dc0dd50973816683ce412e50d6786b3831ca0c4f02c1013f8359c0af50ec783f28006410d602d684b9c25cc179a0ca901e68773400321d1d07d483b1c0cd21f290160803040c4e03dd05da8309401021f0101838304c047219e9030c83b6c0ab61c1102c7807ac1dae076d008686db43d020d11037081a0410821d51002a8144432220bd10f088636400d608808183c02043e020f010cfa827d4161a030700fa4304e0b320edb06098156c0346010d073f8004431e90e7f83c087a040d020a810040813d431ea1cf10f6682ec431820e7f07d6822020c4f0301004087c040d721bf5036e82ce40f0a03f505fa830a400221c110313839a43d020d110340821040e821bb1018580ec40ffa01de8763c626405ea0ec706d28216c076a0bb501ee816640dd60fb9001f43b6e121a0eda842dc216c3f79003f8d64813c4007e0dab05238031c09561bfd052081cb40c82001b00774291e148e07830d20838440d0208410f208184419c2004101dd87f74307a012f00888029a025f030102c08758404220411009786404088e00f701a082ff4176d085b82128216c0a4a00970028824841bc200ab06b34216e044a1a85042d80f740b320de907dc8167c1f4a07a504e286b2409e203fe801fc00fc09660783006d8124a0b3f0d6700048167c01560de106b8824840c0200510d0080cc407b606e300c34216e1bd2085b00428359c015604e300048167c1ae206010d0080f6c1f7203dd02cc8061e09ea018702cd4216e121a1b6d0e0682b2410b60a0101908399434ca19250d928305c14be09210c3a8086a14bf0c0104a88297a10b703dd06b38158414ba00ab02718167c16b60de106b881c34124206010630861d43402085b04ba813d4176a0c0f00a9809d2181f02010c3487024181e1d010e08807ac3d020b93068843b1e04021d0103858170c1b7e0ec7048686db435921c0d06e18032c05ce01170391828cc0d920a3501ca829641dee0561052e802ac09c60b5b06f0835c43eca070d04908180415220c610c3a8014434020765042d80b6c07b607e90ecc830fc382200c306a98344410821a1100a980f2c30d21c090df0812fa14670a0101908091c17ba0e650d32864941fda0a328173c0b9c0e4e1bbc8173c6c140f9206c886e1c11f432421b05039743b1e1d8e0433821987ef21d8f072f076386f9413ca0dc3017343b1e1d8e1e7d073e8370c022d0ec7875b83b1c08ca02470fe443ade18ca024701a443b1e1d8e02e68397c148408fa1921039783adc141502e781738032e1a4a087d012382c8205cf0117039180b9c138a0247036440b9e010a024701ca8359c001200ab027180b9c01960de106b8824840c0200510d0080b6c07b6058b02cd4045e30fa1bbd06be81a7e0d3e0d2e86e1c37a41d8e187d023e86ef40f7a1a7d053e834bc09e20dc28763c280406420ec70e90834843242072f0dca83ade024203a902e6824840c020a9107f4818741d6e1bcc8763c1c8c09e20ec700428091a1d8f0a35070c80e541ace0dc380048370a0e47013d012380b7212e7097306d2862640e45018783288061a0e471fbd0e6681c8c1d8e01170112828041bd200e3046a8679415d604ce808bc2f9407ca00e28763c3914123a00e28575c656435921c0d02a282cd434a207c9057583b1a0e471de506f28038e1bd200e30d3480ac439621a510eac827a41fca07e5016b8300439121a010490871840c020f590f9880a8437d20be906b881c8c058203fd021283ee4022e086a8391c1c8c12c6042507dc8045c1c25096384b187b14378a0bc50e4c81314067a062d032880afa12c70fb9008b821ac05ea096303754045e38ca046504e2804f4022e0fa5011686b2407a209268391c2804064207230212810ec101a06650e328319408ca086504e2804f4022e0a2d07d283ba4359203d100f48078c0f490723874481c8a087700ab021d4038e01c607f3004280bd40b0e042507098168c04d603db00e7802aa0b0f07c90daa86b241f72042502cc8007a0fe7008503f9810940b0e0e2b017a8258c36a90e0b850080c843e420c7307058300c07060a3702028752435da0a3b01984161e00120d6100558161c1bc20b1106b88728412421c61030086a841d621f3104c88014405421be9044880fa4340206a1032780cc401e209b70cac80bd41325064f82348361405ea053307dc8193c36aa1ac9000f414ce0a660577019741fce0fe6042502d1811a41cbd09638d648264e0b320fb9000f4168e0af6059f8212809fe0156027f016d41fce0f92057b05588109409c500e3833487ca405820eb5021283ee401c607f30371c6b2436a907f3817a81fcc35ba0ad50f6a8743407a204f10728807ea057f02bf0d6480f44030d00e383e4823d4010a02010f90816ac132e086b0071874140dc6059f06a480c540d2a0271079881cd4052a0bf102d1818043bfa1b9d02de8114413260de105888248438c20f5104b183d941bfa0d61042c4264e064200ab06fb83b34143a099301748718415d609f30c1680184140a02050c788278410ad059f810087c8435221b150c82815240e6a05a304788180408a2099306fb837841242059e84c9c2804143a0c350e3086a84162a1c350dd48264c31e100e3810087c84000200f902048038c0e69086b86008680412420601015083d441ae20df68071c038c10d602a107a8802c4379a084f00a14038e0156084f842782c42132f099105288265c052106278180802040d721bf5036e82fd416721c1103138038c1e19) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdc286dfc06741b7d00af8e6682804040200af005287c9407da0f35008c83f14363a0dbd06e983ac40b6a0b710dc4875c412421c61030082a443542041506f08212407520fd101b88022c028a007d02d58203c198203af03b187c14067500af8c4c802140f670de90d4281ecc084a00ae81a1c6b240afa07c90d6a408fe0c02023e8057c7ce41b6a1f7500578189c0b5606eb054a87ef4360a03430612402be040200af02fb82c7a0f6702010e82810943e7205990fba80bd41b6a07b302348189a0f6707b306ff87ef4072e1ac9037541ece0f660dff02d583adc07ae04cf05be818cc0f921945013440f5e072e0fbd01eb8221a072f07c901cb4133e059a04cf0cbe81f24360a083283d9c37fc0b5607b30417810cc1d6f1e7d03e483adc072e1945016a420be16fa07c90d8287c14105e02688219c10cc0d2e1fbd01cbc6c14072d043381668133e099e043283d9c65f40f921b050f82820ce106601788443c221c0f661a91044781694140202010f908221c0f660ccb0d4883ac40b6a0b710dc4875c40a9209210e308180415221aa1007c80ccc020a19310ee8837841fd21a05058a80bc41fa203710330823c40e120567047140f5e3e4200af01eb4159e3e4200af02b3427fe34d21a510eac81f94084a1d010f80827fc05ae1ad901148686413ba00e68193c66940b5502d7818087404350a02d7060086804064e092103008118405420e0106b88082c07de04bb06608394c10d20d69049d866940db605ab06808140417aa0fc90f6e8120a13ff09ff068e877b434321f6906f286794128a05450d648133c12fd09ff816b8300434020921030080a841ae209ff0cdc826e413aa01d5056c8246413ba1ac901e887a8406fa0ec70709802ac087604690d8286e6405a61919041487ae4096601e684ffc1d0c12e6073302d586ee41f92097d01ea87b74015603d1072980b4c13fd0973866a82e3c0b55062786da837fe1cc60743013f83f241bfe0626813fc16ac1bfe01c90614809fa1bff194506ff825cc186e0e7d0cbe879f416fa017d06e1425ce39aa097286ffc25f4186e0cd48313c7ce40b55067f818080204179a0ca901e6829843b9a067f049c804e43b720fb503da878e41c72063d0dda82e141b7201830313837fc3d42069f0d6a4189e147200090313815f20cff067f01b187ce40e8f0db502d542d6e0392027e81b1c669406c60e43059180f543dba0cd50ca482d6c0e8e0fc88721c3e1439aa0e4305a9834ba16470e63025bc25cc16b60a5d0697812dc04fe194900ee878f435ba0b86813fc0d243f92027e84b9c2b5402f202d501348370a06c70ad904ee8246432920b5b041481d1e14ba0d2e833fc2a540cfe0d2f0123800240e8e036304b982c8c1cc503638180804b4105a1bb901ea87b743cf203390f5080d8c180d067f818081ccc0cfe012d0ddc83f2407aa1edd0278827fa0cff067f02d58189c06f9097381be816aa04ff002905c3419fe001205ab04dc806e413aa01d5041482b6413ba1eb90d64813c40cfe1919013f80df2170f0dc302128398e1cc60b870fde4370e059a0dc304b986694084a07430fde830dc13de057b06b0809fc0156008f06f082c441ae21ca101978007c12421c61030086a840c761959075887cc413220051015086fa4112203e90d0081a840a65057b82bd8382a011f008f03158047c16750c37847a830dc1c550743812387ef21b870ca901e6877341f5209730cd28370c0e8607bd0f5086524022d074383a18189a1b870dc30ca480cf20c4f062706b341d0e17ba0a5d05ad827ba0bef05f703a18165a0b5703b904b9418ce048e002884b9c25cc399a0de90fde86264084a0085011286a140c6508f78190811440c021851041881e84334200b10de6835e4160a08f68329c69443751063383198194c0f9208f50731816ac132e086b056b80a3c158602d9019181804009a045101f5837dc03a50ac381008000405b203230300811441bee01d3056142b5e0f5202f10e1a824840c021aa106f08114415ad03eb81008741407d50df78e0081a8412421aa107a8872841bed0ad7861a837da0ca70653031382b5c1d9e02470612407ce08c2020d049082a441bc201f2856bc2b5c1cc60b86856bc19a43e5200c1075a82b5c1f0a0935076a815540cb218c50196824b4347a04f105d182ec439e2006685d1c0c0417460c530cac86bb415da0c790f128116c012a0b5101d94314e18a6083b05e6800aa107709970435820ea18a7190d0015420ee0602083b01008790418a606810e0a81104365a079b00f782a7c38e20c790f128097c00010ad7853083d143e0a0fb9056b80bd407ba04f5004080edc1baa04f107d887ec4061606c9056a80e6413860741003881e9c18a606810420819cc3d0207b104388287c133e18c105d88220400460cd905c0811c4075a0e68850fc0c040102079906388287c0b020027035680bec3ffa0e6881dbc0edc1849002b8180802043e02002b0629807ec3d020581057e81a04055a0b81026883ae4044202fd042380c641a8e1c59001083ff439f903b78daa80edc31e9006784688019c3382190d04a0821fc3682055281dbc02043e021cf101db87b44361a0595046682cac1762006704d18343c0d46190d0072867043b920681011c8250405261e4103a086d0404061ad08595c351c1656068102e882b4a076f030101db82ec4174604d102c080aec18a503b781808268c076e05d10ce0864340d0209410465825dc3c821b41011b8350c18810ba381808020417460581063882e041bbe0681030882a04046e190d00378164c081608d10c6882202046f0d410da082504338202370f6042e8e3c820c530340864341745023781808020411a218d105d8822040b02048105c0808da15af03010e80834b40af219790c9682ee402f201c90056871541c7a04f10656811043682068104a080884338200810e788268c0a2a0ad70c6881364143d0653823486c141e7202f5032980b0405b20a6107a280cdc02de039300754194e1cc60397033487ca41d6a) (ReplayFast.packedGroup 5 0x9ef039982cf4367a073d04b983b1c0c350ad7856b82cf4367a073d04b981c8c13fe1945030d81a4a15af1d59005742c9e3ab20eb5005740c2e3b9a093d03a3c00640e8d0dbf83b0836fc12ad0463813f878021b7f04250c4c802143f7a09738f82823d40b5602470399825ca12af095702d5866941b7e0da50ca483a8408c60ea50f208232413020681042086a043d0200c90f8880604359a030b059382b5c148a04c5042142b5e0f920a01021282b5c014a0fc50500808041f720ad7054283e740b5a0d45014183d1411ee01f303d086684391a1aa9057983ee4159a07ed012b81c7400220d03041387382164f047d003e8210e0dd60ad7850080c843e420ad70fe282614030a198507be818d4018a0dfd07a283d440c3a0c35049082a4435421c010106870d410850ad787dc82b5c164e09c505c7835f41e8a08f700f981e8433421c8d0d548018c382a0af38e0882bcc1dce035501ef4018e1f720acd0256879c402e20063011182e64059200e500088112439c10ad78500863540efa0ad706a742c9e164e008506fb83d143f790df786fb87ef200c71cc501828018a05071c15007281fb404ae071c86dfc30943132074284abc0ac439621a510e668255a1c370e1b06df4255e1bd20956870dc3a840b5509578c4c808040b5619a504ab83a843d42070b02e1800041802092102308386c13fe00c101fe80a0c37790957866f82714148a0d7d02a2813141d8f03fd07634186e07ba0eb503d98186c12ad018383de816ac1d6a19a503d9437de140207c9056b823dc03e61a710c78866840f421fe501fc837dc08010747818080204179a0ca901e6829843b9a0fa903a387994127201390edc83ed40f6a1d35071c82e140c7a1bb506dc8060c068607430fdc40d0e1b4a194906408243435920343073187ca4058209e683a3c7ce40e8e19a5047980f720cff067f03134398e3eea0b5b811282d6c059a02f5073182e1e1f720ec50da281b1436d20bc505c342d6e1f720b5b0f6283b14368a06c50db482f141b86010085adc2d6c3b9a067f0d9e877b4128a0819013fc65240b550b5b817a82d6c3e720a01010083ee41cc6027f068e86254112a1f690cf281514003e1959032982b5c0ef90b5b87e48206416b50cdf8d2880064148a1cd504e282314038a1ad504ff41d0e084a008503a1423ce11e60da500608337c0e5e1e65079a86cd43a6a1ac50672802d4170a067f02794337e066a01190d0c8026411321c19064c82b640cfe0cde8397c0b643d42072f05918397416d204b68591c2c8c3d8a0e45048e87194043a04e50e6a816941c850b23825b81b9401d21f6907b481da436d20b23013441cbe07da1ded0532837b41d8a0ae504ae833540b4a067e825bc12dc0e5e0d1d0f22809940a3a06c50e728797402f20b2382d282c8a096f015d03228679408ca09e505e28079415aa05a5025b41cbe06421f210173836fc0e5e098500c281c841f8a198507be803141b8e0dfc8397c3ee40e1605c303978032c010a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f2102d581bac16b60e850342814840bbe08c485adc2d6c08d202e703e486524098a028f038941bae08fa087d03be81bac0cfd091b848d80c9c015d091b849e87374167a091b05ad42b5e152a0f3902d58669415ae0ca905308773400320fa9047980c2a15af0085056b81d140a4208010db4811f413fe1f29016083ad43932062d06df80cf213ff09ff03d982e1c067a1b0507508648215af0ad7063e821f416fa077d003e8386c13fe062700c1811a41d421ea1057b82f3c1f790e1b8f9480b041d6a1b7d0ebe836fc0f790ad7856b801741c360ea10f508032c0e1605c30123818cc0cb2097307a280efc0cd21f2901608766412ae07e881dfc27fc077d0ad7856b82c9c12790ad7856b803041d6a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1b20866fc337c3e5202c1075a80f741e7203b9027a836fc31e90cdf866f81d0c010a091b002e816ac35ca02e5040086c84012e01c5013f81f44047e1e0082d5c08940402) (ReplayFast.packedGroup 0 0x15af0db50fba87ce405ea1899056b8337c14c20747018581d0c08c6)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x200000000900002000000000002000120020402005000020000000000000000, 0x200000000900002000000000001000120020402005000020000000000000000, 0x100000000900002000000000000000120020402005000020000000000000000]
private def outputSlots : List Nat := [1339, 761, 1387]

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem checkOutputs :
    List.map (ReplayFast.get4 (ReplayFast.runProg 8 (ReplayFast.evenMask 8)
      (bank4, ReplayFast.get4 bank4 0) pr).1) outputSlots = certifiedSet := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem certifiedValid {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    ∀ c ∈ certifiedSet, Valid (CertH5.Sinz.extAssign p w) c := by
  intro c hc
  have hg : ReplayFast.Good4 (CertH5.Sinz.extAssign p w) bank4 :=
    ReplayFast.good4_fromStore2 (Replay.init (bankLink m sz extraU0 extraU1))
  have hs := (ReplayFast.runProg_sound (st := (bank4, ReplayFast.get4 bank4 0))
    8 8 hg (hg 0) pr).1
  rw [← checkOutputs] at hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact hs i
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 86, 97, 106, 113, 125, 128, 145, 193, 212, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h86, h97, h106, h113, h125, h128, h145, h193, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem Packed34Bank.L0Proof : Packed34Bank.R1.H1 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b62 b64 b72 b96 b106 b107 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 86, 97, 106, 113, 125, 128, 144, 193, 212, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h86, h97, h106, h113, h125, h128, h144, h193, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R1.H2 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b62 b64 b72 b96 b106 b107 b124


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 86, 97, 106, 113, 125, 128, 193, 212, 215, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h86, h97, h106, h113, h125, h128, h193, h212, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R0.H2 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b62 b64 b96 b106 b107 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof)
