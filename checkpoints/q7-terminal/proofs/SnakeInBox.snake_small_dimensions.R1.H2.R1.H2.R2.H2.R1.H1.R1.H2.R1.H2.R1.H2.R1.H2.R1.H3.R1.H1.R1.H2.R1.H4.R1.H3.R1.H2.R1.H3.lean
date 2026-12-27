import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 5000000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 5000000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 5000000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 5000000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 5000000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 5000000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 5000000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 5000000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 5000000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 5000000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 5000000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 5000000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 5000000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 5000000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 5000000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 5000000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 5000000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 5000000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 5000000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 5000000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 5000000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 5000000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 5000000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 5000000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 5000000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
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
          apply (h.2 i j).mp
          unfold Wedge.Glued.near at edge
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
set_option maxHeartbeats 5000000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Wedge.Glued

end
section
namespace Wedge.Glued
open  Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
variable {p : Path} {x y z m i j : Nat}
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
theorem chooseC (h : Labels f idx p m) (hm : 0 < m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i < m) (hj : j < m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i < m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
def ind (n x i : Nat) := n + 128*i + x
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Wedge.Glued

end
section
namespace Wedge
open Wedge

set_option maxHeartbeats 2000000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 2000000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Wedge

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 3000000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 3000000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 3000000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 3000000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 3000000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 3000000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 3000000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 3000000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 3000000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 3000000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 3000000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Wedge.Slack

end
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+18*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%18+1 ≤ miss w ((n-409)/18))
set_option maxHeartbeats 2000000 in
theorem step (w : List Nat) (x : Nat) :
    miss w (x+1) = miss w x + if x ∈ w then 0 else 1 := by
  unfold miss
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
variable {f : Assignment} {w : List Nat}
set_option maxHeartbeats 2000000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (hole x) = true ↔ x ∉ w)
  value : ∀ x j, x≤64 → 1≤j → j≤18 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+18*x+j-409)%18+1=j by omega,show (408+18*x+j-409)/18=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤18) :
    Valid f (neg (threshold x j) ||| pos (threshold (x+1) j)) := by
  by_cases b : f (threshold x j)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) ok.1 ok.2] at b
    rw [h.value _ _ (by omega) ok.1 ok.2]
    rw [step];omega
  exact left (negOk b)
set_option maxHeartbeats 2000000 in
theorem firstC (h : Counts f w) (x : Nat) (hx : x<64) :
    Valid f (neg (hole x) ||| pos (threshold (x+1) 1)) := by
  by_cases a : f (hole x)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) (by decide) (by decide),step,if_neg ((h.empty _ hx).mp a)]
    omega
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤18) :
    Valid f (neg (hole x) ||| (neg (threshold x (j-1)) ||| pos (threshold (x+1) j))) := by
  by_cases a : f (hole x)
  · apply right
    by_cases b : f (threshold x (j-1))
    · apply right; apply posOk
      obtain ⟨hx,l,u⟩ := ok
      rw [h.value _ _ (by omega) (by omega) (by omega)] at b
      rw [h.value _ _ (by omega) (by omega) u,step,if_neg ((h.empty _ hx).mp a)]
      omega
    exact left (negOk b)
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem capC {p : Path} {d} (s : Sheet p 5 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 18)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+5 := s.capacity.1
  omega

end Wedge.Glued

end
section
namespace CertFive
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
end CertFive

namespace CertFive
open Wedge
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,12,48]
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

abbrev columns := Wedge.Slack.side
abbrev mult := Wedge.Slack.mult ports
def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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

end CertFive

open Wedge
namespace Q7.FiveReach
open  CertFive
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
structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t d
  num : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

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
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  have a := h.num
  exact if_neg (Ne.symm a)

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
theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertFive.near at edge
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

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,CertFive.near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold CertFive.near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    assign p (endpoint (project x) (sheet x)) = true ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1578 then Wedge.Glued.counter t (start p d) n else Wedge.Glued.phase p (n-1578)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Wedge.Glued.extend p (middle p d t) 1706
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1578) :
    total t p d n = Wedge.Glued.counter t (start p d) n := by
  unfold total Wedge.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos b]
theorem counters : Wedge.Glued.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Wedge.Glued.hole;omega)]
    exact (Wedge.Glued.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Wedge.Glued.threshold;omega)]
  exact (Wedge.Glued.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Wedge.Glued.inside x) : middle p d t x = Wedge.Glued.assign p x := by
  unfold Wedge.Glued.inside at b
  rw [middle,if_pos (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Wedge.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 1706) p 3 ∧
    Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 2090) p 5 :=
  (Wedge.Glued.extendLabels (n:=1706) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Wedge.Glued.counter,if_pos (by unfold D;omega),start,
      if_neg (by unfold D;omega),decide_eq_true_eq]
  simp [D]
include h
set_option maxHeartbeats 3000000 in
theorem portPin (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (total t p d) (pos (slot x s)) := by
  obtain ⟨i,_,_,l,_⟩ := (h.sh.ports x).mp a
  have b : x < 64 := l ▸ col_lt p i
  apply posOk
  rw [beforeF (by unfold slot;omega),cell b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.sh.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 3000000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (total t p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : total t p d (D x)
  · exact right (portPin h x s ((delta _ ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 3000000 in
theorem absent (x : Nat) (b : x<64) (no : x ∉ d) :
    Valid (total t p d) (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : total t p d (slot x 0)
  · apply right;apply negOk;intro u
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at a
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.sh.ports x).mpr
    rcases Wedge.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
variable {r : List Nat} (sub : r ⊆ d)
include sub
set_option maxHeartbeats 3000000 in
theorem uniqueC (size : r.length=4) (nd : r.Nodup) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ x ∉ r ∧ y ∉ r ∧ x≠y) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| (neg (slot y 0) ||| neg (slot y 1))) := by
  by_cases a : x ∈ d
  · apply right;apply absent h y ok.2.1;intro b
    have nd2 : (x::y::r).Nodup := by simp [ok.2.2.2.2,ok.2.2.1,ok.2.2.2.1,nd]
    have s : x::y::r ⊆ d := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact a
      rcases List.mem_cons.mp u with rfl|v
      · exact b
      exact sub v
    have := List.Nodup.length_le_of_subset nd2 s
    simp [size,h.sh.size] at this
  exact left (absent h x ok.1 a)

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def regularClause (x s : Nat) :=
  if mult x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
include h
set_option maxHeartbeats 3000000 in
theorem reg (x s : Nat) (e : eligible x s) (r : Wedge.Slack.regular ports t x) :
    Valid (total t p d) (regularClause x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  change (if t.contains x then mult x - 1 else if mult x = 0 then 1 else 0) = 0 at r
  unfold regularClause
  split
  · rename_i z
    have hx : x ∈ t := by
      apply Classical.byContradiction; intro m
      simp [m,z] at r
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  · rename_i z
    have m : x ∉ t := by
      intro hx
      have := e.2.2
      simp [hx] at r; omega
    have u := e.2.1
    apply negOk
    rw [beforeF (by unfold slot;omega)]
    intro a
    apply m; apply (h.present_iff b).mp
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact Or.inl a
    exact Or.inr a
set_option maxHeartbeats 3000000 in
theorem jointC (x s y a : Nat) (ok : eligible x s ∧ eligible y a ∧ x ≠ y) :
    Valid (total t p d) (regularClause x s ||| regularClause y a) := by
  rcases Wedge.Slack.pairCut h.sh (Or.inl rfl) h.sub x y ok.1.1 ok.2.1.1 ok.2.2 with r|r
  · exact left (reg h _ _ ok.1 r)
  exact right (reg h _ _ ok.2.1 r)
set_option maxHeartbeats 3000000 in
theorem endpointC (x s y a : Nat) (ok : eligible x s ∧ y<64 ∧ a<2 ∧ odd6 y) :
    Valid (total t p d) (regularClause x s ||| neg (endpoint y a)) := by
  obtain ⟨e,b,u,o⟩ := ok
  by_cases m : total t p d (endpoint y a)
  · rw [beforeF (by unfold endpoint;omega),atEnd b u] at m
    apply left; apply reg h _ _ e
    apply Wedge.Slack.endCut h.sh h.sub _ e.1
    have q := (Wedge.oddBudget h.sh (by decide)).1
    unfold endCol at m
    split at m
    · rw [m];exact o
    rw [q,m];exact o
  exact right (negOk m)
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Wedge.Glued.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)

variable (ext : Path → List Nat → Nat → Bool) (before : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → ext p d x = assign p x)
include before
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      pos (endpoint (project x) (sheet x))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with z|⟨y,hy,r⟩
    · apply right
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)



end Q7.FiveReach

end
section
namespace Wedge.Glued
open Wedge
open Q7.FiveReach (middle basePhysical)
variable {p : Path}
theorem phaseTotal (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.FiveReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1578+x,1578+z]) := by
  let f := Q7.FiveReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1578+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1578+x) (by simp) (negOk h)
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+x) (by simp) (posOk h)
          · exact anyOk (x:=1578+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Fifth
open Wedge CertFive Q7.FiveReach
def Fits (r xs d : List Nat) := ∃ x ∈ xs, x ∈ d ∧ d ⊆ r ++ [x]
variable {r xs d t : List Nat} {p : Path}
theorem pick (fit : Fits r xs d) (ok : ∀ x ∈ xs, x<64) :
    CertFive.Valid (Q7.FiveReach.total t p d) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,a,b,_⟩ := fit
  exact anyOk (g:=fun x => pos (D x)) a (posOk ((delta _ (ok _ a)).mpr b))
theorem gone (h : Physical d t p) (fit : Fits r xs d) (y : Nat)
    (ok : y<64 ∧ y ∉ r ∧ y ∉ xs) :
    CertFive.Valid (Q7.FiveReach.total t p d) (neg (slot y 0) ||| neg (slot y 1)) := by
  apply absent h _ ok.1
  obtain ⟨x,a,_,b⟩ := fit
  intro m
  have z := (List.mem_append.mp (b m)).resolve_left ok.2.1
  exact ok.2.2 ((List.mem_singleton.mp z).symm ▸ a)

end Wedge.Fifth

end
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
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
namespace Q7.FiveReach.Reuse27
open CertFive Wedge Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 21441080778755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 44535120011273))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (.fork (leaf 25840603766799) (leaf 668530540958600925356459376646)) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 4374799) (leaf 9346855575561))) (.fork (.fork (leaf 18143082831885) (leaf 44531361898509)) (.fork (leaf 18143082831881) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 688339999733882083300511727622) (leaf 4276503)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325655) (leaf 4342039)) (.fork (leaf 84114854322197) (leaf 84116464934921))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18144022454287) (leaf 17044242358287))) (.fork (.fork (leaf 52228882915343) (leaf 53328528793625)) (.fork (leaf 53328528793617) (.fork (leaf 53328528777233) (leaf 53328528744465)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071037453))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365777) (.fork (leaf 32439284441139) (leaf 63225610018867)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98409982107699) (leaf 63225878454323)) (.fork (leaf 98410250559539) (leaf 98414008655923))) (.fork (.fork (leaf 31339772813363) (leaf 99513654485043)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 66528305684533))))) (.fork (.fork (.fork (leaf 4243765) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 4374839)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 66524279136281)) (.fork (leaf 66524279119897) (leaf 772530197463219540782976663576))) (.fork (.fork (leaf 4227385) (leaf 4276537)) (.fork (leaf 4358457) (leaf 4374841)))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 33539064504365)) (.fork (leaf 68723570810925) (leaf 69823216705591))) (.fork (.fork (leaf 69823216705583) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 4399639)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 12, 92] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (leaf 4227397))) (.fork (.fork (leaf 4243781) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 807196751205662006868798095366)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 4260167) (leaf 4276551))) (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 4211019)) (.fork (leaf 4243787) (leaf 4292939))) (.fork (.fork (leaf 4309323) (leaf 4391243)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203943693542834188) (leaf 822053844696854088489839919116))))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4243789) (leaf 4292941))) (.fork (.fork (leaf 4309325) (leaf 53331750395977)) (.fork (leaf 44535388905489) (.fork (leaf 53331750395921) (leaf 53331750363153)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4276563)) (.fork (leaf 64327672045637) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)))) (.fork (.fork (.fork (leaf 4243797) (leaf 65427317907527)) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4276567) (leaf 53332287348821)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 53332287348809)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882121)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 52233044189211))) (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 53332555817045)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555817037) (leaf 68725987057755)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 861672762837914890463374573596) (leaf 70926889394269)) (.fork (leaf 4227421) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 70927023611999) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801482793059) (leaf 124802288115811))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)) (.fork (leaf 4227429) (leaf 4358501))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500738633)) (.fork (leaf 59930565173323) (leaf 67627146567755))) (.fork (.fork (leaf 59930564993069) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 69826438324271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 4334095)) (.fork (leaf 67627683438675) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329300533))) (.fork (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004)) (.fork (leaf 4243829) (.fork (leaf 69827109511283) (leaf 66528440377431)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440377399) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 137997233119347))) (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4358525))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243663455) (leaf 69827243532351)))) (.fork (.fork (.fork (leaf 69826975227999) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841377) (.fork (leaf 70927023808609) (leaf 70926889590881)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 91818818592899)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687))) (.fork (.fork (leaf 4473223) (leaf 92919001325703)) (.fork (leaf 110512261111943) (leaf 92919001325701)))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (leaf 101716168220809))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95118293049477)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 78, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311307055253) (leaf 134704470073493)) (.fork (leaf 100615985504407) (leaf 100615582834823))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 119311441272983) (leaf 84122774184073)))) (.fork (.fork (.fork (leaf 88520954929289) (leaf 88520954929177)) (.fork (leaf 88520954912905) (leaf 88520954912793))) (.fork (.fork (leaf 119307280490633) (leaf 84122639867929)) (.fork (leaf 119307817394313) (.fork (leaf 88520954814489) (leaf 119307817394201)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 106115288539289) (.fork (leaf 4473241) (leaf 4538777))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 105014032031887))) (.fork (.fork (leaf 122608365592731) (leaf 106113677910169)) (.fork (leaf 106113677893785) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 100617059377319) (leaf 96218610196615)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 128104447402121) (leaf 101716168319113))) (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643))) (.fork (.fork (leaf 4506027) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 105015105904807) (leaf 105015105872015)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 105015105675311) (leaf 131404458745903))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 132503030849709) (leaf 106114751766697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 132504104607917)) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1074605100974796305447552958514)) (.fork (leaf 101717107974323) (.fork (leaf 4407731) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4555187) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 105015642841255) (leaf 105015642841143))) (.fork (.fork (leaf 100617327796375) (leaf 100617327796279)) (.fork (leaf 105015642742935) (leaf 135802505322663)))) (.fork (.fork (.fork (leaf 105015642742839) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 101717107875993) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 101716973658265)) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 106115557187757))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 106115691405495)) (.fork (leaf 106115691405487) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (leaf 4456895)))) (.fork (.fork (.fork (leaf 4489663) (leaf 141300197744829)) (.fork (leaf 141300197744825) (leaf 141300197744801))) (.fork (.fork (leaf 106115557171361) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 112713432342661) (leaf 117111747289221))) (.fork (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4440517)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 118211393151111)) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 4407751) (leaf 4587975)) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4587979) (leaf 112713566560397)) (.fork (leaf 114912724033677) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981))))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 131406606491851)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 132505178595533) (leaf 1148876064014398190837610709072))) (.fork (.fork (leaf 4456913) (leaf 4538833)) (.fork (leaf 120410953392339) (leaf 133605092925651)))) (.fork (.fork (.fork (leaf 119311441764563) (leaf 117112149942421)) (.fork (leaf 134704470319253) (leaf 134704738771029))) (.fork (.fork (leaf 119311307022421) (leaf 1158785629363652716748094996564)) (.fork (leaf 4473301) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 122, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486))) (.fork (.fork (leaf 4407767) (leaf 119311441764505)) (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 4473305) (leaf 4538841))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (leaf 122610245099727))) (.fork (.fork (leaf 122609976598687) (leaf 4563499)) (.fork (leaf 127008962797667) (leaf 127008828317795)))) (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 135805324288227) (leaf 128108608643239)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (leaf 135805190037671))) (.fork (.fork (leaf 127008828350631) (leaf 132506789404841)) (.fork (leaf 132506789388457) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 4456937)) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (.fork (leaf 138004481728683) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127393965)) (.fork (leaf 132507192090831) (leaf 132507192058063))) (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 4588015) (leaf 141303419363565)))) (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419347177)) (.fork (leaf 141303419347153) (leaf 141303419314385))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 4424177)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 135805995344083) (leaf 135805995344051))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483601589))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 1238015001726190974494014079092)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4473333)) (.fork (leaf 4588021) (leaf 135805995245751))) (.fork (.fork (leaf 1242968575382764907675556167798) (leaf 4588023)) (.fork (leaf 4497955) (leaf 139105067229403)))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163835))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768245) (leaf 1257824460501553204927940493436)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (leaf 4522493))) (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 1267728283084220674327277469824))))) (.fork (.fork (.fork (leaf 4489729) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1531963) (leaf 1564735)))) (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1941613) (leaf 1957999))))) (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 98416558759961) (.fork (leaf 99516070404121) (leaf 117108256710681)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 41 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98418035154991) (leaf 100617058443311)) (.fork (leaf 138000722780211) (leaf 100617461096501))) (.fork (.fork (leaf 117110135758901) (leaf 138000991215671)) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 1138755))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 16107044875)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 22 26 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 26 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 13691412556) (leaf 13825630286)))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16912638076))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 1335363)) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 100067638165556))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 138550545711156)) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 131953610063926)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138550679928886) (leaf 13690830915)) (.fork (leaf 13691805772) (leaf 13825065027))) (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (leaf 16107044931)))) (.fork (.fork (.fork (leaf 16107724912) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (.fork (leaf 138552156323916) (leaf 116562057658446)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 138552290541646) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 138552827412566) (.fork (leaf 138554572243056) (leaf 2236427))))) (.fork (.fork (.fork (leaf 2236555) (leaf 2482187)) (.fork (leaf 2695179) (leaf 2891787))) (.fork (.fork (leaf 3088395) (leaf 3481611)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3530891)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 4071563)) (.fork (leaf 2482323) (leaf 2531475)))) (.fork (.fork (.fork (leaf 2891923) (leaf 3088531)) (.fork (leaf 3121299) (leaf 3350675))) (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 3858579)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071571) (leaf 4169875)) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2482211) (leaf 2547747)) (.fork (leaf 2695203) (.fork (leaf 2891811) (leaf 3088419))))) (.fork (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3514531) (leaf 3530915))) (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 26 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 22080241710) (leaf 23690854446))) (.fork (.fork (leaf 25301467182) (leaf 27448950830)) (.fork (leaf 28522692654) (leaf 30133305390)))) (.fork (.fork (.fork (leaf 30938611758) (leaf 31072829486)) (.fork (leaf 31475482670) (leaf 31609700398))) (.fork (.fork (leaf 33354530862) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 22080290868) (leaf 22348726324)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 38 1 (by decide))⟩,⟨(endpointC h 22 0 41 1 (by decide)),(endpointC h 22 0 42 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690903604) (leaf 25301516340)) (.fork (leaf 28522741812) (leaf 29462265908))) (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 34159886388) (leaf 18322210870))))) (.fork (.fork (.fork (leaf 22080307254) (leaf 23690919990)) (.fork (leaf 25301532726) (leaf 27449016374))) (.fork (.fork (leaf 28522758198) (leaf 28925411382)) (.fork (leaf 29328064566) (.fork (leaf 30133370934) (leaf 30938677302)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 38 1 (by decide)),⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩,⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩,⟨(endpointC h 26 0 25 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31072895030) (leaf 31609765942)) (.fork (leaf 34159902774) (leaf 2236483))) (.fork (.fork (leaf 2236611) (leaf 2482243)) (.fork (leaf 2695235) (leaf 2728003)))) (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 2891843) (leaf 3088451))) (.fork (.fork (leaf 3137603) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 38 1 (by decide)),(endpointC h 26 0 42 1 (by decide))⟩,⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 62 0 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 3858499) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 18322391116) (leaf 20335657036))))) (.fork (.fork (.fork (leaf 22080487500) (leaf 23691100236)) (.fork (leaf 25301712972) (leaf 27449196620))) (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 29328244812) (.fork (leaf 29462462540) (leaf 30133551180)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 42 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 35 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩,⟨(endpointC h 37 0 25 1 (by decide)),⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31609946188) (leaf 33354776652)) (.fork (leaf 34160083020) (leaf 18322407502))) (.fork (.fork (leaf 22080503886) (leaf 23691116622)) (.fork (leaf 25301729358) (leaf 25704382542)))) (.fork (.fork (.fork (leaf 28522954830) (leaf 28791390286)) (.fork (leaf 29328261198) (leaf 30133567566))) (.fork (.fork (leaf 31609962574) (leaf 33354793038)) (.fork (leaf 34160099406) (.fork (leaf 18322456660) (leaf 20335722580)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 42 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 21 1 (by decide))⟩,⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 42 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080553044) (leaf 23691165780)) (.fork (leaf 25301778516) (leaf 28523003988))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 34160148564) (.fork (leaf 18322473046) (leaf 22080569430))))) (.fork (.fork (.fork (leaf 28523020374) (leaf 30133633110)) (.fork (leaf 30938939478) (leaf 18322686064))) (.fork (.fork (leaf 20335951984) (leaf 20872822896)) (.fork (leaf 22080782448) (.fork (leaf 22349217904) (leaf 22886088816)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 61 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩,⟨(endpointC h 55 0 35 0 (by decide)),⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (leaf 27449491568))) (.fork (.fork (leaf 28523233392) (leaf 28791668848)) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30939152496) (leaf 31073370224))) (.fork (.fork (leaf 31610241136) (leaf 32549765232)) (.fork (leaf 33355071600) (.fork (leaf 17517478012) (leaf 18322784380)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 21 1 (by decide))⟩,⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 49 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 61 0 1 0 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 20872921212) (leaf 22080880764))) (.fork (.fork (leaf 22349316220) (leaf 23691493500)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 27449589884))))) (.fork (.fork (.fork (leaf 28523331708) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 29462855804))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 31610339452) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 21441080778755)))))) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 44535120011273))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (.fork (leaf 25840603766799) (leaf 668530540958600925356459376646)) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 4374799) (leaf 9346855575561))) (.fork (.fork (leaf 18143082831885) (leaf 44531361898509)) (.fork (leaf 18143082831881) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 688339999733882083300511727622) (leaf 4276503)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325655) (leaf 4342039)) (.fork (leaf 84114854322197) (leaf 84116464934921))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18144022454287) (leaf 17044242358287))) (.fork (.fork (leaf 52228882915343) (leaf 53328528793625)) (.fork (leaf 53328528793617) (.fork (leaf 53328528777233) (leaf 53328528744465)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071037453))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365777) (.fork (leaf 32439284441139) (leaf 63225610018867)))))) (.fork (.fork (.fork (.fork (leaf 98409982107699) (leaf 63225878454323)) (.fork (leaf 98410250559539) (leaf 98414008655923))) (.fork (.fork (leaf 31339772813363) (leaf 99513654485043)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 66528305684533))))) (.fork (.fork (.fork (leaf 4243765) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 4374839))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 66524279136281)) (.fork (leaf 66524279119897) (leaf 772530197463219540782976663576))) (.fork (.fork (leaf 4227385) (leaf 4276537)) (.fork (leaf 4358457) (leaf 4374841)))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 33539064504365)) (.fork (leaf 68723570810925) (leaf 69823216705591))) (.fork (.fork (leaf 69823216705583) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 4399639)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (leaf 4227397))) (.fork (.fork (leaf 4243781) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 807196751205662006868798095366))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 4260167) (leaf 4276551))) (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))) (.fork (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 4211019)) (.fork (leaf 4243787) (leaf 4292939))) (.fork (.fork (leaf 4309323) (leaf 4391243)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203943693542834188) (leaf 822053844696854088489839919116))))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4243789) (leaf 4292941))) (.fork (.fork (leaf 4309325) (leaf 53331750395977)) (.fork (leaf 44535388905489) (.fork (leaf 53331750395921) (leaf 53331750363153)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4276563)) (.fork (leaf 64327672045637) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)))) (.fork (.fork (.fork (leaf 4243797) (leaf 65427317907527)) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4276567) (leaf 53332287348821)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 53332287348809)))))) (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882121)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 52233044189211))) (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 53332555817045))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555817037) (leaf 68725987057755)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 861672762837914890463374573596) (leaf 70926889394269)) (.fork (leaf 4227421) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 70927023611999) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801482793059) (leaf 124802288115811))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)) (.fork (leaf 4227429) (leaf 4358501))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500738633)) (.fork (leaf 59930565173323) (leaf 67627146567755))) (.fork (.fork (leaf 59930564993069) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 69826438324271)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 4334095)) (.fork (leaf 67627683438675) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329300533))) (.fork (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004)) (.fork (leaf 4243829) (.fork (leaf 69827109511283) (leaf 66528440377431))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440377399) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 137997233119347))) (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4358525))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243663455) (leaf 69827243532351)))) (.fork (.fork (.fork (leaf 69826975227999) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841377) (.fork (leaf 70927023808609) (leaf 70926889590881)))))) (.fork (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 91818818592899))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687))) (.fork (.fork (leaf 4473223) (leaf 92919001325703)) (.fork (leaf 110512261111943) (leaf 92919001325701)))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (leaf 101716168220809))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95118293049477)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307055253) (leaf 134704470073493)) (.fork (leaf 100615985504407) (leaf 100615582834823))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 119311441272983) (leaf 84122774184073)))) (.fork (.fork (.fork (leaf 88520954929289) (leaf 88520954929177)) (.fork (leaf 88520954912905) (leaf 88520954912793))) (.fork (.fork (leaf 119307280490633) (leaf 84122639867929)) (.fork (leaf 119307817394313) (.fork (leaf 88520954814489) (leaf 119307817394201)))))) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 106115288539289) (.fork (leaf 4473241) (leaf 4538777))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 105014032031887))) (.fork (.fork (leaf 122608365592731) (leaf 106113677910169)) (.fork (leaf 106113677893785) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 100617059377319) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 128104447402121) (leaf 101716168319113))) (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643))) (.fork (.fork (leaf 4506027) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))))) (.fork (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 105015105904807) (leaf 105015105872015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 105015105675311) (leaf 131404458745903))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 132503030849709) (leaf 106114751766697)))))) (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 132504104607917)) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1074605100974796305447552958514)) (.fork (leaf 101717107974323) (.fork (leaf 4407731) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4555187) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 105015642841255) (leaf 105015642841143))) (.fork (.fork (leaf 100617327796375) (leaf 100617327796279)) (.fork (leaf 105015642742935) (leaf 135802505322663)))) (.fork (.fork (.fork (leaf 105015642742839) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297)))))) (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 101717107875993) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 101716973658265)) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 106115557187757))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 106115691405495)) (.fork (leaf 106115691405487) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (leaf 4456895)))) (.fork (.fork (.fork (leaf 4489663) (leaf 141300197744829)) (.fork (leaf 141300197744825) (leaf 141300197744801))) (.fork (.fork (leaf 106115557171361) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760)))))) (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 112713432342661) (leaf 117111747289221))) (.fork (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4440517)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 118211393151111)) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 4407751) (leaf 4587975)) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4587979) (leaf 112713566560397)) (.fork (leaf 114912724033677) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981))))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 131406606491851)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 132505178595533) (leaf 1148876064014398190837610709072))) (.fork (.fork (leaf 4456913) (leaf 4538833)) (.fork (leaf 120410953392339) (leaf 133605092925651)))) (.fork (.fork (.fork (leaf 119311441764563) (leaf 117112149942421)) (.fork (leaf 134704470319253) (leaf 134704738771029))) (.fork (.fork (leaf 119311307022421) (leaf 1158785629363652716748094996564)) (.fork (leaf 4473301) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)))))) (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486))) (.fork (.fork (leaf 4407767) (leaf 119311441764505)) (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 4473305) (leaf 4538841))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (leaf 122610245099727))) (.fork (.fork (leaf 122609976598687) (leaf 4563499)) (.fork (leaf 127008962797667) (leaf 127008828317795)))) (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 135805324288227) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (leaf 135805190037671))) (.fork (.fork (leaf 127008828350631) (leaf 132506789404841)) (.fork (leaf 132506789388457) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 4456937)) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (.fork (leaf 138004481728683) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127393965)) (.fork (leaf 132507192090831) (leaf 132507192058063))) (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 4588015) (leaf 141303419363565)))) (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419347177)) (.fork (leaf 141303419347153) (leaf 141303419314385))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 4424177)))))) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 135805995344083) (leaf 135805995344051))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483601589))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 1238015001726190974494014079092)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4473333)) (.fork (leaf 4588021) (leaf 135805995245751))) (.fork (.fork (leaf 1242968575382764907675556167798) (leaf 4588023)) (.fork (leaf 4497955) (leaf 139105067229403)))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163835))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768245) (leaf 1257824460501553204927940493436)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (leaf 4522493))) (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 1267728283084220674327277469824))))) (.fork (.fork (.fork (leaf 4489729) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1531963) (leaf 1564735)))) (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1941613) (leaf 1957999))))) (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 98416558759961) (.fork (leaf 99516070404121) (leaf 117108256710681)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98418035154991) (leaf 100617058443311)) (.fork (leaf 138000722780211) (leaf 100617461096501))) (.fork (.fork (leaf 117110135758901) (leaf 138000991215671)) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 1138755))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 13691412556) (leaf 13825630286)))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16912638076))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 1335363)) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 100067638165556))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 138550545711156)) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 131953610063926)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138550679928886) (leaf 13690830915)) (.fork (leaf 13691805772) (leaf 13825065027))) (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (leaf 16107044931)))) (.fork (.fork (.fork (leaf 16107724912) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (.fork (leaf 138552156323916) (leaf 116562057658446)))))) (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 138552290541646) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 138552827412566) (.fork (leaf 138554572243056) (leaf 2236427))))) (.fork (.fork (.fork (leaf 2236555) (leaf 2482187)) (.fork (leaf 2695179) (leaf 2891787))) (.fork (.fork (leaf 3088395) (leaf 3481611)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3530891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 4071563)) (.fork (leaf 2482323) (leaf 2531475)))) (.fork (.fork (.fork (leaf 2891923) (leaf 3088531)) (.fork (leaf 3121299) (leaf 3350675))) (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 3858579)))))) (.fork (.fork (.fork (.fork (leaf 4071571) (leaf 4169875)) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2482211) (leaf 2547747)) (.fork (leaf 2695203) (.fork (leaf 2891811) (leaf 3088419))))) (.fork (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3514531) (leaf 3530915))) (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 22080241710) (leaf 23690854446))) (.fork (.fork (leaf 25301467182) (leaf 27448950830)) (.fork (leaf 28522692654) (leaf 30133305390)))) (.fork (.fork (.fork (leaf 30938611758) (leaf 31072829486)) (.fork (leaf 31475482670) (leaf 31609700398))) (.fork (.fork (leaf 33354530862) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 22080290868) (leaf 22348726324)))))) (.fork (.fork (.fork (.fork (leaf 23690903604) (leaf 25301516340)) (.fork (leaf 28522741812) (leaf 29462265908))) (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 34159886388) (leaf 18322210870))))) (.fork (.fork (.fork (leaf 22080307254) (leaf 23690919990)) (.fork (leaf 25301532726) (leaf 27449016374))) (.fork (.fork (leaf 28522758198) (leaf 28925411382)) (.fork (leaf 29328064566) (.fork (leaf 30133370934) (leaf 30938677302))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31072895030) (leaf 31609765942)) (.fork (leaf 34159902774) (leaf 2236483))) (.fork (.fork (leaf 2236611) (leaf 2482243)) (.fork (leaf 2695235) (leaf 2728003)))) (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 2891843) (leaf 3088451))) (.fork (.fork (leaf 3137603) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099)))))) (.fork (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 3858499) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 18322391116) (leaf 20335657036))))) (.fork (.fork (.fork (leaf 22080487500) (leaf 23691100236)) (.fork (leaf 25301712972) (leaf 27449196620))) (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 29328244812) (.fork (leaf 29462462540) (leaf 30133551180)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31609946188) (leaf 33354776652)) (.fork (leaf 34160083020) (leaf 18322407502))) (.fork (.fork (leaf 22080503886) (leaf 23691116622)) (.fork (leaf 25301729358) (leaf 25704382542)))) (.fork (.fork (.fork (leaf 28522954830) (leaf 28791390286)) (.fork (leaf 29328261198) (leaf 30133567566))) (.fork (.fork (leaf 31609962574) (leaf 33354793038)) (.fork (leaf 34160099406) (.fork (leaf 18322456660) (leaf 20335722580)))))) (.fork (.fork (.fork (.fork (leaf 22080553044) (leaf 23691165780)) (.fork (leaf 25301778516) (leaf 28523003988))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 34160148564) (.fork (leaf 18322473046) (leaf 22080569430))))) (.fork (.fork (.fork (leaf 28523020374) (leaf 30133633110)) (.fork (leaf 30938939478) (leaf 18322686064))) (.fork (.fork (leaf 20335951984) (leaf 20872822896)) (.fork (leaf 22080782448) (.fork (leaf 22349217904) (leaf 22886088816))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (leaf 27449491568))) (.fork (.fork (leaf 28523233392) (leaf 28791668848)) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30939152496) (leaf 31073370224))) (.fork (.fork (leaf 31610241136) (leaf 32549765232)) (.fork (leaf 33355071600) (.fork (leaf 17517478012) (leaf 18322784380)))))) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 20872921212) (leaf 22080880764))) (.fork (.fork (leaf 22349316220) (leaf 23691493500)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 27449589884))))) (.fork (.fork (.fork (leaf 28523331708) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 29462855804))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 31610339452) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348547,62721974620447916003340,249914984625695158228834904699001540667,26611551472501694385986224773140544,289787362923792259055307651535326548035,2795589178279578608743152335584827031729545696354209435730,252573765135816230549585931142220648531,42512821916204311943080085215842388,252573765106100831984798803976665862236,19180040270022906191279623248289334568771031147,32886730854116157514563312765433374896712696565875,4496476306026850073976747790454,25151990491887668129870123727786105,2308629783299049774904388932634775343337869,43567269502090665129625028923593103,206045106198743160584691743550461383057,252573765581478272060221599536183153043,180786691055414826934773596026428461460,180786691055414826935007800800579948950,281811994949073091083036218040371122583,34400878286054996355003299541553562,140940972443,145237709212,143085244829,19982861662626053416401790695795479808386797985,281815159004971260743622292214492959139,41216362200273177183272971102196134,337644682622678749505226878858565652904,233962301564954217193286210091148644778,146314006957,139865002414,146311647665,281811264772426257750606996552715342259,142013272500,1287211731688800043706501192404475069912759643485245878,30506011840789780518678424959226297,74902376890,3288099321908733349556975440315,3723878398533872701730916635070,30506011848043778176203174583112128,2991094064391856910206391095746,3268289863133344097525284803011,233962301564917945434128989302559871428,249914984615784383621548223609961157062,249914984615784381850534671952799076808,233962301564951795799709967101868380618,2206991148294064896001969964121238533673771585601999573454,34401264525765547754731697400451536,209004190203027195483829063202642501465242642108880671530757198289,43162096766047774152942870219264466,751328401830199965595201289394025873053751355124290003,43242750948432238402841872903016917,180786690857339584946068513693184037334,144701559257,271180037251692689122488069898568995290,972117851174270762069073974779991250774775374241932245450131905919716983625363965454512556121031845646811,972117851174270762069073959958603828398302360024846164338079700701158946423371768403941803108151251735004,112104977631986409024807534037405053421782244114771953421309558945546190478582047472638237076349293021,105543225457625437493919849839119188375343221324452738810334243065933732315993335042953635136916722142,285803329829594543882776625237187826143,297767842154862020708585894520412967393,20743072342043673864695520838187078323790394498445457249896037732342538451272347576261993009011008984546197186886710201979363,138792767972,309095864624435810218684685787351118047544415235521305122412224057822221960646965691095263839845692683848581703569894,271179956122054274810828167504234025448,40242836246231324739646833957540329,37321971159045143031472553543995883,36348583891762914624395108503523820,37731098487516112247896497467928457392554047354474170770345936524197146733054739499845384950686529818901116129774,289791500822561956476607493682885169647,34887794776707811614253449079099889,4536095224758220198756466627058,4952060006904763897976056320499,41657524977320113908159717963498964063937754141175,253903155380969617994779996591278756344,35374632025900666463176820036080122,1916619174338915858696245878534242788872700,152295709699862317377382084943758345059767217909795154638935089777946477673879995401856229295784497661,44542568424457712653901311507501567]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 16827573328121859407891997990703994616764901372434273403978745048532001103011433079452672882699438909457598395096266693749273729414755079776657653926378252733874480955783544235341869364628815632095881223765882583933511867020170812805210014710212448138815450089722150717709219161044905569966116193831285938360459678486547718257690989272543280459796908920560904528890635128227305493450353683788849334277560766371320781473267729196247938178324356376346937472691535598109658907933322054561046113646808839419748813603867874292482129330724135020161893624443823634005858936072860575040722513605718984314460771728741623868906543494877165083532455858137352743704101921028192423687254680967131605204282750833599019323811947034275604349908458200242933639126421875702301640477209078397855833466368046954088220033669726149832414214386129120353103866352643365212234273820682615095426562727868338448313722264963399901087893762602955288743120243464615505110502896491970828558099159910406175654358757426698900925383624948409336296996771678156523450068670597040145781095240226916752000121790854832235635544408136114138420225572062899404634280660525869364286696737919623858629821766358489508575035317314944800754729850923163521382361341785440188733384067050340209109021803586081676561524120013574687944531415623804590830826801910818891018519661520878759406830796159177502478917423110634987650316636938275625181675261035863466110352489125720096543845512941140460473877085156208479435313003657994617012828480343428981467454772024929791815149879261786871833623364959132261935283791308369287759882701516881251946789813973281638206663007039315755324765534930882785679376247109070364968904123954125933450101984420839561026650982220064179223835118358216478237615961099867093280530215043341498293974446230205084577835416227786720370851215772736202766342759780132146055367051796652615497024090389171428718303521871620320911027636336843074205455899004338462620242570170270243033496043230975893445955680564660987577623671189156089001176617107452564401062648274905782160964539370599645839152707899267515489226903159448351598868968154516408208134530751976256786473692789546168652652434080757260275707329445472211164945642839841432936691508954057451306478467085378795302814840760997349936080056016631735117851167936615992847195286211416566642802315613144757989688643923456130874726994901223316752382174257579866952605752142615844414800244736216228568081136372541163375607227495112601397068022069373915173924995465999971573104778520861740133382521087879851360297284417419004461205030334706852385433321313025685507606443305566693389780394216427911377241473917082128974889971755951219776606726209487152890516473576444537967464101308251930982005915707201142712925833397616700195099054532866398113588402660616115285481987747988990709656620920719784174523290100301965616903146926451585733484331210168396290416175827000388641190096972171251611320957427833458373020004420864490633687360378954054636942319920198985456831406601474617839309774242927538058838838747835335195460600872289563429950641850889644779946264510519305008234524817435915885382583988438532073434566657405663228762113511427531285514919106505293980101733365830603141547994)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [200727545010123037155373195676716569088,2753282619418823563321563877889,372204367044940739490769006057225261573,38133366589275718217158620500136459,4555904682500627811459051950607,30830976061325863755319076650914322,180789044280418483373714350468254405142,329668097554835392831448998308226798104,30506011848044368562085525836173849,34400779250852148744550678072136219,200727545010068633427437175704557556253,150108458975079305453009582716640723694414048478901942202509319171536524674680619478632716118761443871,30830530399284353119650679734309409,2911758290802529200292499755554,2373977959347879584934389398718513078211110,26611551472501694331934218119287335,4476666848432088471460024291880,24503517952928574582014416839184948,380176407275923842260080016913644009504578146004177461,289791419692923541869961864077247124023,149014833612699735248593509120014913962116978261094913285994437928714147340071516177035021938613326395,34401264537855543892709526683783742,42837340469862738669863241236419141,43486615319706200879726026239840839,149835052634493364720233197455184021974124416797679867949654101906117879714771282148243839379996971596,150928677996884870682419448568742832656801001513126474167866987209322856214370970109855595968508498509,44461359499843887198057040104985168,45110475893359959425771834543510098,45434994447018386152554990564086355,138791064148,138791326293,138790015574,138790802007,138791850584,138791981657,138793685594,41944676733798531495709248820712027,41944914447302065171209562179834460,139867361885,139865526879,139865723488,139865789025,139866051170,139867099747,42269195287456958222492404841288292,42269433000960491897992718200410725,145238495846,145237447271,145239020136,145236660842,145237840491,145238626924,145238757997,147921208250296293528637080489523102329060879048008729766083548565126571675481243555409202941738390126,147921208250308229286407258006456103279440393545648307067781552625509170840471828215423265350101799535,146312172146,146312434291,149014833612687799490823331603081913011737463763455335984296433868331548175080931517020959530249917044,140937761398,140938875511,140939334264,140939399801,140939727482,140939858555,42593713841115384949275560861864572,142011306621,142013141630,142013207167,42918232394773811676058716882440832,143087669889,143086883458,143085048451,143084982916,144160035462,144158790279,144158724744,147384472202,147385389707,147384996493,147386569358,147385913999,147387486864,148461097619,148458738324,148459917974,151202084337470811415195833830199534377090633194348548420722204474741501174280307440244472707272970903,149531955865,149534053018,149533790876,152295709699874253135152262460691346010146732407434731940633093838329076838870580061870291704147907229,150607008414,150606615199,150606221984,153389335062253823339568336057317155742443802625241760857147975081151454173479683363467985884296024737,153389335062265759097338513574250156692823317122881338158845979141534053338470268023482048292659434146,42269848960903835281478738002481827,42594367514562262008261894023058084,167493437809288859307717168816780907173,41865151564820039224544776565166758,43163225779453746131677400647471783,44217594224227918884573400583508648,44542112777886345611356556604084905,45191149885203199064922868645237418,43893095480028267547037878207058603,44542132587345121000604190248211116,44461220852975272587126889360790189,43812342201985809133755960339600046,44461379309302662587322272380752559,44217990394058842542234905365320370,44867027501375695995801217406472883,159526507950930367488157768059916391092,156865618070208097541899280269200265909,162185288936490540856786329507153973942,972117851174282999702377298865558530966045485879200471088900029581230384419573050568952097616715024208567,26936753373896771997326899487871673,5031294213900534324130001359546,30830976061325863755319075576124091,37159692081219339868212979138925244,3089975717721452691906410320573,30830500683885788332523516058833598,3723878398533908730527935632063,3723878398533872701730916668096,3723878398533908756916214698689,5070913132336882697309109883586,4952064843050818288247934423747,3763492480381300689683561190085,3723878398533908756920510714566,4417277155518394959670354580167,2674044787859293618926168249032,3941811461496542637806823084746,4674761435005335321266385851083,3248480404358026903089242706636,3248480404358026903088705835725,3446574989898129970780940669646,3347527697054273456135469601487,4714380351965818014969986159312,5031297842006212819711761978065,3288099321908733349558586053330,4555904681762703998716461060820,4555904683533645479585176228565,215350837716757361802056450171237143254,4892646137688395506226247963351,4971874301531059630702224675544,4833217762395335503453115126489,4595504256057592763350442840795,3684259480983130226464554357468,4555904683533591429792578015965,4555904683533645479586786841310,3248480404358026903089244672736,3248461060364195340917863092961,3248480403177309174984658391778,4496476307207441694694159094499,28559851264043388645279596993843940,3723878398533854687332139700965,28559851265248772635984480359682790,220668399459958907385740074008964403943,41216391921713714539212265485669096,220665883688486002845391156707193164521,30506011848043778176238358955201258,30506001937269170889557269914817259,233962301555043439782256570371100021486,37731171899637729434181243437502787820872504765576237213134910645393891599368080187227295977462681486175096050415,30506011848043777960030392737829616,35374939035030261663501614721929970,3724019843887875384250965168884,2308633109533045621389528261846635585475317,297762730957925294472843897109504594680,1341088527779806512478786399002533896846022052727231229,297762730888598233683335595109912679166,2874789851868243525128761589852884775015167,147921208250299774852148569371571866821252269622530852909651216058823393780717330954591648249209721601,37731098487516112247916868822581160562992713362309374450738948446080623930505870453197316404451205292009716224771,666203901915185217858809167544279298421674135249778486758923870807459367684996528733799556716217646918437775686013703,149835052634493364720270252733433217535626778417093983884684416745479971074410950404330169325303927561,37484250253795169637294855231476490,354247131342993247830427383323773178636,36347989616469660892570702428738317,37321812696675042628810070742700815,372203474579307724337596985681841820433,3479275619725248328983523385117586881175982867,36347989616469660892359595926786836,3114405128403832712753000328021233302698056496500839650070,1341090721102698283015580637678019413928446970004149017,353584951541336113086410922290035364635,297767842154855974898752072271423083293,2308601204166914234778217746422488242590494,26611719851689850257485671195480863,297767842154862020560867822343540445984,30506011848043777960030392469328674,297767842154864438117377160821046514468,149835119494091163910153979677961339240223299754016087589918504371824351208135661937463284931718845221,149835119494100614933658129823815646611716571386545829249333544263346088209079580900105594440478397223,37159692087263968966286125012456232,233962301564954217193286221088143971115,2341280274929994897358997897899396608463660,28559851380101300345963122765861677,37731153544922731527785911189572985212646183159579093087307786697248301425015212645567918400164676123574258930480,37731208588888148224379584260431531591760854141867066335777853866667361453689300041459626570972389942062228214577,37484250253795317373236293199434547,233962301564917944105729211220783797045,281815159004980933183323050757386933046,26936109651121710621469840138179384,37970849813664483122722174388540217,22068687921332918247471179847045946,1916619174419807806578237947275339799302972,174443973988401363246565036099699655027577094983116954663274222397,200727545178486508832921899180687037246,34238985495089327422093531833013055,285803329859305104825625751834766807872,10986215180696546966474573533091207212052285381694469870402,233962301564951795799655930503409701700,281815159004974888111430989679873495877,233962301564954213651331188558778078022,233962301564954217783582020451196474185,22901466548466307962862031509591272367467648541051324700365642,35957838158070603951602345933139628638858858880046782633808716,269408099156990343750078204944663368059641247310123854,3666789717468756055520180534594975302442822852179804280407148453794642,7405832655303098032860191661111268814701209764465127920468,37484250253795169763518807280128854,353595011675925481313622101479824364375,3248595254672217664877706351449,3724019843887875353464639558490,30506011845625926320820933382345564,297767842154862020560975913133717590877,41216391921714895419063365491626846,30506011848043777833923005833188191,233962301564946960096377471987784618848,30506011840789484884347094132560737,297767842154860811782766282090261517155,2853011777545171869053897302618575758234468,329669314529129426429441249515931177830,337644682622688423272516633379289797479,180786690857339584945564070951157764968,10128652130314353840522489757471825557785801970097267639968552906710694504192672089078954426157816419858289514,3248480403915305045320213468012,348928272010818129802198241841128772462,341258444614200919313745958197302217302307576102359921,3723877189607836898926196953970,5476929649892202222477537252211,156864157617870762744337563727712850805,397739251164516792961962873,19148842992262549350840910433325946,18323786495981360528931833827714932091603277411188810247441244689459357062833109814084471783723900,2814859607507293618933214021940750292456317,26611551472501694385977413647635327,26530045435023261973509337843340160,52093929536524157817732,2337505251030925999026462626695,43243127347496064133614159702168456,2814898825899734948486219871193763530478473,36224436227515813239275981672735625824971357410000959866926580311827518350,41297402677987046171928926058320784,26449272401930184010181749831209873,236968727547448260767086522290024252662352056466834517009813836694,28559851264039846780347651235779480,233962301555014424824607943530302182297,289791500574969112473386983034631885723,22068687926168621525962682699879325,2015838965483185568033564449499937298326956250369031940229898281883492889244308383,337644682622696886934710375181049500576,297767842154864437379381268491500786593,2308629782487614741473922008970908514128803,285803329829580036330057194135986017189,297762730957922875883280852911151649703,676054403464283839576724559756086909771300187679826304088317172519059940379700460531755046628281239009400680402686891,30506001942105612253966901412795308,200727545634048443732645679314963469230,296527399492453702408841963754091647839865519492051315051504354191438823016392190843839601761016136606735038192321021478550672306,3044563283066340295854652872512047436733489460699725194020469623415375470322355794580025920162811988011515866785556688559644351173560,297767842154853557047076794422966358969,281815159094115033863545688613008446395,180786690857339584946068513695331816380,281811264772427466086040704641112740798,35038498459207231343075620613688770350642306473863357566208499078781012105072791551914094369291701818932103506718416997749699,4605846983339369170885802913565485521883291558346407360920341586509130728844027013407029283017537136330576836,10794834846150292915268020629002363708123714502,296728714551664012925327803650626100885448857810607469945131023466586731287498,297767842154853557047076814216054707148,3723877189608053087101741962190,372203474579310141894088338353777873872,37272707767767716013480925635081369065620982830033,271180037271499730046202059479529034706,10544838494668413763817148472316243839324755123876230599637,37322139546697403061859105378800599,2552298233192628668995632880758474345662697361485494037587375973458896263365483152607702092076457397600867732668174341080,353584464743682867896637870471059149785,18423910888291610190725030342864120250863659128348878420617627813469253974608031134611470887195611,3723878398533908730527935534045,289791500624483086086589599843102626783,353584951580955029456525739244800512993,353584951561122601090581810463697343459,206045106198746787804854419809362547685,289792230989307687936742755783931466726,30505942512518736502702754286441448,269408099157033899893044085076450046244453651451057131,25394705953248910861565078092714988,37321961263987309521768161523143662,24503042582760059558288850816504815,26611551472501694331934220267066352,1481004571746694988077252312197259619046385,37731098433761964395114482324240056301957159226521819026457640220030628909813143768596484078999200548652895998964,1502723302341950000475438147745099728807613035531867126,289786957275600183955413381805773591544,34401264526974473574346300805321721,350936555684355638941192705867319153659,329669314647975301553575556216891380732,35038498446892450849170263749631196329889366591338780480539123821551848353042008422626199276755543898275037971256532252791807]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 108676325338793607010467916644204814872827717933191890130177230700712189030236919100702788391018891058615939401161961348617102836593015355765323844988262996956681860961619165187423871270674270379766736670551631539093421151310291299019956776414331562440789870156805484950031000638985079960798281910336626328011390707753695642935566787970174087633537123506136378716211759224300762744284516564376521102901535125494637023502926759093615385613715873526924927808565876032765598144277472659211783319722162053187143765009473757235763522033450663074050413993812691888147527344967770461759060310535590698798526385611481522281893233659298470005146240865427900295551794476811384897750366499336239894050357677047087685849589016439256194243382552665985397909190112266110756658594840145582812561362876730669719113916780068439062930710142353051117261195008811718688129917862500275624266471063403538142890390165569691575410727896941844371749906562716647345806978921833817015031409272896823580637555994339622168035233687436912542459875654764414112991494473042896674111057322540794474713610912259028252371401248817133050464222773493676101276077240927266921987273402665197865520508995655241502677852350105461834864514966793318911423529365378765759942451906223362445888421578192201135683691294739517721398651657045181110154137509527178455814061350662371034173165947934931033854371699939524355812311408921562880412665921058505152716547510597624417515473061489163810247558730824364295929088708002477565803911974855013032156989940061330292955778261725072970611888311766895709115433174495924240471721635977855626928187292983429377574085473058367609225021612681758210346485223223034292777738296522394444053572976052782268537738440793781019214644813908040351408820554303703529729303714699910573771007034004775409699898536347819175983178394260649412369096492520772046989043975792143940932018545127146122336975793227571782199891395963306977779113311380860669082147312927531417542666081829434114901041919421727061408991761414624881499150582787656654541530536985142552176787785893438104059564521868707098061922458047820831743849263090240329691809160471184385833757243148221571384217434137037007314452078561471885293132200990552368275892403864759138097181723197494166037152374712650001701183347026975686617100158404986425757929319641848747317246196622114194163609811037146144722172464122250570553734934507717371954564020571379133907242709998902907941037806682135454001227212664340474778272327908593244102564156726385090629226665906245974325399727609299519086877974367621777753200166511956007981396852376614175312232802062294115827061931613797585962945506147933941591242770836846743852313088487307534506088887268145879004073851934522021319019545177928006712336290341843006742325933339217341108593722085809391280014214946933227340600923394873493005015529239623049801702134308368754606829282496280625858635886787662385048825575129075535180553400197232642269455459063321063131061664991896786816704049768042092007342446945012474856713879306677327767568211395426515494957954987250006657870351658867209204114171710356099891118523434159891185310486249705783984911552364610249889280835205829923404290049438885869549420357376619704051811943785078211301144942050145920434541029082583087986939710810737613393760132843933203166221009876924107585503848716542911850665843084056197992384037335238352528440943720316572955584063606853461995347945453323705892910588964535342177154686260847197703167590092011082802573201382075260426166874729541267697351123880772956932549994540640006267900229461543618763380352728247218037533925395142156217675543988767992469380741852093613217470605527170558118305989995439077040227077584626776811128576621691685988448605210051020658115241713919849300738177160558423812837043561628543817438779783031236045898545019044684246616138175352758540535578927452984303155809740314281733824024172067726503331694432878436694745316880470536977605239784990722051253984630799977909752419177440339471986509245833078632134970531250068663551707470103322393984115900742729783653506982757540975474516439398796506791460822148657054926859359130992795250614489991635800810217294063847266851153473331535844846450340034330480800720354758725849740957907968670065123464565238452209338522890286297523449569676048473939724206434)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4277160454942926129049104461624901895738448070231784686185098597412552775511311083791036591258244152178452511272823460864,41216391921714895004714603023602689,36348613544294975356118543554843650,180789044280397931634582743388680098820,24502874167286566609022247913329670,329669314529122172874523561740882940935,43484089617517742749910672974078077134029203805195,297767599241321796603224905860534768655,180786690887050145888953636101090939921,4555904683533627465186666746899,18724284065216531169380900397621723113091284509130682641806314990926023261416979917213777175024661,149835052634493364720270259970438794867888992390280546927678657574854012676946202870429169819874530327,2308629782568744379888528690664498496017435,311559842919022054320755966877526381867823231544094170898104118878356704517326893999105192401490851900694909426373660,354245183993957793293813470082250150942,233962301564917944991317048532981879841,455767690506018993347859492,2703702151933648721566110946341,40242836246227044608562604036068390,26611551472500956462171267321205799,1780494285048792361831075474638842704575463597493078309133976684768950911511478698662387291178,214361554361911441503400150392434326901131142129343038047900194895943588438450406179771438,167502038204720104756529083238304879664,14185311613884597244291479272011424869560439304442403322513470757688336037330629027834413749670962,30506011840789780320504644432991283,297767842154862019085020181464122135605,35537218124944732582975341588059192,297762730938119463065245336917692650554,297762730938118252958780025388350313532,40729594278142440278533253109584960,30506011848043777960030392468411457,180789044280466845571623338057090405442,206045106109543777467506034965490144330,157130338172143902267518732275659071711016882803788,30506011848043777960050183677711437,180786690887019922300471196623978009678,281815159004980933183323050765439997007,3723877189607710771739761480846,233962301564951795799655915099240567951,249905249059177049409469909313231000851,271179956122054274515806374113321948437,2901971893276794588750624522022908462208307,36348613544294975482225925896017205,28559851261621995177147189905331511,26286993318060046896767398479762744,289791500822568000662839593871653606713,289788985605692233279457030375621662010,204715715923878001794837172006498735419,904040344814216246511890287541567807235314452946687292,30506011848043778176238367545791963,2582558973801097850801085745907145024207751016699652353904849640330912836376490982337951343145199500266943897287578981877,2750661649332158016714113706328416581181293607536637697173065769478388076778873107731710567528588562518264344876450053817037025220095]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6725853384809968241196402649942851946355528186029577957262782624788438974135919758005275906195143635366519283921030645315309796606119902124167217758852470739276405460148475638162760265511584953173852639867898240989000644227873695099898164950458672759220768998191109882909501919137646082674380782945779445590531244915759024040111907830528483247028002397564886069450101710713945832362051519626407920970088632687507081099503665126098157042319801980268375378736713449097256704548982719727883570355218879749343423989644995031859638118155457730741838533248464851683707959576629627121095308950717211524652216312007474467040356054379134421399263531322233306267760717595222166230378471139772835003450070464822275767279079544297908534947402591672736612409244831906627907271410989178194622195717382227745645180154762901366135547524315959668117473811419742562102301566495480298497277823584483036927933259846664054202216046483310902631026439598629818100695852823022802173855394244297461568628909876141547955882654723185031174276643458820200468651104704823526988857862613722386143378186012944811698958024116537960156816924573048690521905956757275574674871215967277908652955387094579068737927084902969259539897824130097419566217723569051299687958865624054726601994955673634354336799673290356246701132262087801772008080380726913262223904014150881390816106192272790288255267165813168437220096410795665774928580327910242375849814609313051063263668528997180188020945269330612112824958683689001306649901924118084908581579321617042225733799011762033047071698531437210940794123374705322980361744411322417071244711571732046163950639394743048692009361675204767406750095418224142760638188982703691382841468459709854550806498250637730283080133259563909545065545097601158489753457036732526977399585636484433842393789219485018376601829575445350459652367937228147350343926435592733591463605201991422772551049916702541680404518045342983391400896805535332874943302039834130502297526654788872356839367367873941513447356445154245808487108331363692275419788212795757370226135947015722546118890402482299844451637106079457537763520087336538235617985910216515193326044848073166923287270364286992535979384462733792659455889017972583304744949335465894249892123132440196969256198274042897539237549562961971523335472429843511141943745223271288624595074406550913660803216716865367849231696235985707112930884510202972057871814744522065819083059899254438516861524345159513777446764696700779931434653355056123916856940649688380576258796109949003949093477441694651836789806381744897195483442344049947891414206307875754583264685708656275754214426968615458208889948967639960429311102602845441509893464673206432453657948977684736940282385449661792917155589713232499327936761803661284536922783882594223108994581687093065909704681512356900658521051826598533985619165427836135981369375112224844378743944255106327672741573456171333102894352717517360343738398487725907982227631159942581961713194865593602830616646784409006976740117446704908228847347379264030777)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [253903155390880393487528398838243989002,19262618237854905484708366109932946926712092637176598754789854383332584227408023353350521307133864791513133722914729569397249016085386773,24502874215655257753887394037700118,904040344814216246511890287541567807235314452946589210,281815158975264327168581900466495165981,312388539307321819456145146676601624094,289792230989302851790598324310127547935,281811021314183953288591506789509633568,271180036964461581656322212317681587745,281815889647099267244372945263656179234,10691910169163352806344408622477431478374183553507003209252,33103002145452433817909320525551142,33103021987555305858152680596969000,2373971975063193693958798697673589622707753,5110366402697681060245363627562,351586728002387962581041538487933834796,30506011848043777960030401059362349,180786691055414826935007816193742738990,218001829662727834746766376423557010992,1774997241655212254364048418374820850406968,5397724465529006885500142130745,200727545178482882498184913062997464634,311404546550770642115450133289221228656485593604824693953870916530215144284434374184518188046951175532204847546277097908117542471,19148456740462739592814643741038153,21905774902143333542426947486848587,32291319492581300620417374741435980,23853123972658047144816119916893773,36835133924361464071286379633546830,36672854840491326993900825301063248,26936753379942138965160789619938899,36348613544293942338454814940206676,36347989618887069755918813199603286,36348613544293647046421249882330711,40242806535670677038394628600501848,36348583891762914606380709994042969,36672854840491326993900826643240538,5159836853209985630387390551643,3723877189608053087104158897756,5268813058533514346204580943453,5110356733504985671017493042782,5199430377267353556949168985695,5427395123654208079483262867042,5397655544949697129464526444131,5516497788721093635854842369636,297767842154855974751142090884727707237,5358043881839388128300522247782,28559851265248772473837299709253224,281815159094115033715935707226313070186,34400779244806634040597222914266731,297767842154864436936659410722471548524,3723877189607836898917606004334,3723877190198438934259764467311,20445896999212123640973902074779248,19798008903380192975681924988671601,163707095676245912167810699408232620657322509997682,37731208595615584674550549393210463373897837583907390914981451899303198276152966077708822499007173234938104813171,180786690887050145741343654714395563636,5308116408388396331776202835703656451886126712,81323718495506008039405415959995024133111114074400625907289412345691373663118502362223599276429398079089630811770,1341090720299871455868478204582732670669390417730377339,41657524977319448158416254658033963592196535981692,32886730854124797821054468377034102546341315057277,904032306555553959089378864881746533872071292051986047,36197192320856164844829341278575640605452333922369545294373090111259621950243187358867138886842790113126835590730873236395648,13731926382360396385415947527518626607452636124319827105409,447606166683197760683615782468577704922341420401486074406953391746,296728714551664012925327803650626100885448857810696602837180574401582084494979,48552154674371923908228,217345493780370161356332443881315251941733879034127124352542978757302545420525606432970373,211377614943452721650467856903553401860528405224558951743257411034584631456375205926573702,55635704398676391728775,330041766593454182076880520,27422946905149825990960749471700617,26773830569670458164952863059580555,44867007741484650152229848714679948,44461359499843887198057044671305357,562238001002710036849473342048865216308317341135221735298535732857104556097568930500135511787403326559886,4605853704214033747879725650334790980645665885071800586724960471095670339560377309359233162224022684783122063,10794834846150292915268020629002363706244437648,676054403464283839576824806370554282500577630428949943299021637612145456650316552671354327913756219149448999848154769,233962301555014424824607952326395205266,43893095500583696027472894103885460,21905774932368840270103697900541592,2221506863867792269269239825649769678378649,33103021952493062383989320865027739,311559842643788780019182561003045619033607028030385583392743717285346187588133330197449399558955341157932745650968227,38133128896325399268616717212522148,44542300985878451421402722958808743,15700944276849499767464787981228489605051356842,233962301564951795799818077685403883179,94766667438,271180036964461581656322210144965105328,22554891214652225171886366141912753,44708025659276921287771090613803110154408569068028098835317169530951294389898516618454723956468003492929370703644696297117376,289786876145961771415217476801295685315,36835133924360283479665671080613573,38133366582022163029149299929454280,309093609840038373922231658848423887620971553844091469384200583378017026582907685685842437347898142041027904981276367,271179956122054274810954279288916678353,2896563935017990779398043879188531699062482,13045727517036719166927110706241671148081301497456006076115,309095714189261146534072935770069226116114149927764748110781546392569458527800236419169359252310247791577972732958420,309093609840056297895776151867545619841898146586229103781852733907038615285320486491441422000002946212653348795029205,311559842643788780019382809787663204353831561315338978903487720834317123785315865348182732658247276209497398346618582,309093609840056296254670530848132317335855850009984434565233531335165271832180020313831929423686273012510957584357079,311559842643788780018514983570891259806941401792356938191001587883382171454320818827304656382170610375425237207586520,37731410445892060442887325492209110464781262062921637163471870281476716044002801000190992303996240722030265210585,38032207376376390301778107874269769771240613154381035569412302532939989753047557959738991377273739926073277257434,38013250300291104162554863282666365083744907978034236992186680096520223822789885466804400286050923678642615365582480587462363,311404546550770642115670322594824728588425495755427377710853055499048282680210392113033938425806897154745241612640629603669481180,309093609840051815125081961110243976198209446879651819943197445686531933673158424041547341046895074536455952220133085,309093609840015976474809880806318313198165870284733785318420401674316777063357305680872584176253812326898289556428510,37159692092101738279995128829875935,309094812348909360835167245824022021037420392029625028970496168036885990254970250706549930659189597200141279083730656,4595504256057592754539315238625,37731153544921090388773786613214555257755090368056012155746939089703097287876945731885965613844209538923539568354,37731153544921090388773787607982511582050643954913526317857190836406967093093235749406432932494121568064399054563,309093609840029414943262947631581657851849280950402515191403809571526176997963088432099665141926097591857919199123172,311404546550770642115670322596465166632012754698706754381191271523063159753380301440353266380614361904144773555058264486436771557,37731337049456859276243345524825576236862268016598692784006611608833877460543182426316812172640786211465081231078,309093910508557572948810500826916110008447397397634627489652362025847414731059651092429817865449570218490897224537831,335773713834702480041030946645712593736610543868221383089992721849168906191841568492728101872476113203754632995146552880270513896,311404546550770642115541886673969722627362548728569837512506663883669736010450996465347598699553406754892852516084097447989712617,408833545441137642917783814825603207782951003101799900910551675150594836141294683805682878764568830446966052648752874,335774127095555804649096422143792567544448025593052013035965023141033534314436520027136445288457622015834857620711543760692025067,2532105934074959123526722952963412724459549038590861001528218905417279590041350362795359514528204572662489946004039767788,311404711966066543471956512762882799940220684696954091446505548723615809672450039182790022671745266997759111317148536955201492717,37159692092102476149758077211940590,343897182860236520634348255867132361415200959027244475836578128010073476031815834023366598631785492540712885294794674185250641647,311404546540683728529393335919488764069365372017339155019900630529414127536201654439616087093098530367393845103026463456557635312,311404546550770642115670320355079986410621285197985097142408777377402785445560857213044837462015025974584296231763136332062365425,335774127095555803747256070358640608034887476425946594523702924360238703962836786958768179644447979725774442240960361796428994290,312758389195026898418914512241020623856844914372314730534035053068376577625887649114430895030138006694291656489504218781308786419,40988052623969214232869551003996741558148817950543841305251090476175748906411979936583007256529449928107051433984153880729332,45367497953082619477249529540606535390712740090519642798712754546369824258928064924003209530462541795672525855754837515409141,5568527966194810448762444609696160010146639630040615346209676578067975781137402775467877189254695180845747684884548720374,101210363639,233962301564951799341646958827802236667,24989711416489013764852949767591678,281815159004974887521045105129060308736,297767842749079285079984109962943010561,281811021304280432974074240026029594370,36347989610424589054654002088646403,3044561250153699906038241948859604396286177228028444438284148680104503521394762635722743049111656814041375455896396543962683386468100,335773713834695091413280414146961023609006977477977574880895818246075571354928556560660067329907060997896079722331966712043378437,30506011848043777960030401059264268,30830500683885788332490530710001421,26936278024267008336379222115620622,8458985133772386420403177965168523964831995822870427009996624878218352202482192586631491425846866907995674566,38133128897534620452309307853838279,9991414494102617751018983689755499596302260170,850780496270947030184113091622970377538553910440664842034571483084,15386804330046972064327176747052913572940976903206025578950242261451113156658822459043766149355494,6330054107818043714790966990642828437078586050307673469344110791088735194330550955201153628217361836026665397732096431753447853297164695270237234139160014591999]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4667508305932726468581799149509487942981534674230095246395460679595660975477060503386293804111716525884625208979582842671990799400878301589038432790920482098731375882960498754007548047546612153360406781291271818919022151610555386431321128210416384306175044921415437890164634975165208700156035235336807666457798139550293445256781298730497440085354721294012567025888294672856181559634947314393253234248927928944743764507668944257291739378481666727093216788738820631298193253582510317521432094130604792385088587180152197117483891696821916568813822233606128588488830015357224973744758893621594896497716365168766086089432355831945368411990506854507624014733715717797714252719281728081780842201396938996449680758016414399332888336985017336941405893834207949131904916134917528876059102419184889392968918998495169354676130935962833874490749014011432577551315886337090208694702816790255462067134353058981941541338162868146515886804005969449174554739394478347829149019735632089541920858457094621974700702742796038280224320005984549874527535459506743284142601551209682813538778694107666721705074176816306848123992352137802925028011176585710987696113525332977996874842418787194557942868772762503719271137482328909005187319460657280677597663470589631908664613967153083878873854872520138795323654600247892664078603792888878310328999739231409965254400010491939644428612872619101143688305943773142203779654446685573720579117049723588406778347460600176049373373272101237575374227953679467268365598230439856609312411287128985603175326990963479855434999054626305469580520101934227474926663530248506659097755355622584839946455143101888894543366971379718418864806606191705693775913678782634885221625414588198763167430611612463813461988283794649280805306306491846966805780063810272821278529492316146400468396467927729630706544101616271582568306228217136914909925409169836419059289551518741488067019939010227140060326569857107857249780728652563370831140912745013897227790661894788954326560229874404556391103321825703180008952681202330130713196372541188678618882095613346299766777999241191582624416911649822482635276281423621646611231374023667467187859212062430767565493975643258361292637876171740538112908871163952773619023436974717036214111420188964644038583329808790574923283268583757868989889023782332815074302117922709360330314673293699880987031035125350208969819640555911196084736986312199419178669836286101380110462645595329672124449195091671962666240679571634906708863842365503358507243654281901110185195691677445877309851259233820500528784356403552026184543761676104218670511083611296458820506195972402753490375545169065274822448572583621193753001661311631544453626899020526642580181687520107961497815434045751262882674279066099312005842328339238618147730880407900873992582681080456827602258874284412519626187739173579738160123080843862765927507425464365729296307587487911707020788771243356432919014509262669857633820180690764502128891915099940835755874175465145000435830646195158108964946233123687543032734636082875931895444503415596256619477780817386752905044142227246811568406436033894201641345787494157440416338343584459466884330160549804614044011531450807052479738163883505917556926743999564731780688569421418471857462291147312510221725855536659859938477951190887600034499156866062056446899017605377156804143090225934776683343413540414030604023454009738670122918334129202532733625870116478330056127498048134625432904504068257251683671022909456191387390019308239791353221499042621672921687031642387858588194427206912551260552860721983025034367389948977749297216403967714357302133616345614396)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [353584464634741726735062828236680894479,233962301564954213651421284744609404945,271180036964486970131641859677476362265,42594090240179210680047847661017114,21905774902142890748511584419682336,26611551483382469574447648922146849,233962301555014423791446169010584721443,8386827364323144773689526587715219921422374177395412408356,2206991144274846239364512271444438901310160609638155917349,354250944505346348348954637560327706662,150883037255315317555635079811276478506,20447105414891166189249900288088108,38032207360698450613124775261428718301306761695672664697615593389719320040734350862819358320116689890544397621298,156867321842132405853503949265734342711,2532094851809722819733070782030293611638707588066883319374368241890826701983081856020685767294799906120674143637484967992,20743011811942065139946593464758055713851741329668422029948004159040380482277847021062361427687757595483034010095212480796729,20743011811942065231699978213252026590806865074811980665695357613632106498900127850473014029918980283488003817094752352966716,20908427107843421646326067126329339448942833459065914664580197559705768497942845292896986221779223149746804881534259564746813,20743011811942065360133659323515809849543334490071610567808851346681541608760875547711776491538199974931719496133636425619519,20534586001309615333920296638562900879097679152296752398231353179615439208998644295091135476088992606713392280426386642424804726668367938,16588297029297078088666808564124656466064204306117515273228391635560231145811061798900904497813572,82372783110446607218410654135994876656924847433436496672028771461064884406441228838641144108484568822922361739337,2532094851809722819730609357246785009493000977640123167173707639349230133349913626153225915297017108623977168166585473099,20742921026025099124281404436691460081861663439496349887554830110490069380220558515732383409804971251691566908724478505752653,20743011811942065121585165247497882750096616004000206242424771005329340061252932115058412912410866428576514847529098773895253,40288013329350044784726,4605846983339369170885802913565485521883278075079051564030366169741852294174234034682814661130213552271431767,309093609840054055142963481132840910426753416000361418243515521132423806619237333433684868642039865748135500694263897,1628363481420091566185249349191467960009255799281358942,20743011811942065360133658502629275803938120980503500972326867979300158074846070622375746750369591730323021774025749650577503,30506011848043778176170189234280557,44715231907040337172591,30506011848044368562052540487342195,3733735970368301969457898133621,190364379786527528689797573576860951731489330010232,312758389195026898418914512239652924641603556177712028725366269672397867501214952678818517306227940542280151355765109104295647354,1644360053834293193978214742060758534101115,2206991147198206369505637401433013694905766997897446004860,107789537277331513811289380528390961120929141332093,30506001942105612037758934926006400,297762730928215942750962290320453146754,289791500822568000662839604866769885315,37731208595615584674550549393210463373897837583907393526353853534777812918776300341835671385338637435796212717700,2341280274930123644332304671070783234545797,18824324433768419273541641257097350,30506001937267399659799836700088458,19472915877828194795347680277338257,10691814390018791876026720408516232651705098579888109820053,30506001937269170889504483959412886,1211770537986525014314551814428305808131964642886001661187848523369935839355060622130013154289208154167447,18290419860118550281989457646484175925399422445192274399856153459448817203520774359650997006538904,297762730938118252958780045181438662812,157130338308266154443240226799142852143397593159840,307070978049389141609337979003818416289,41979606316413828300337390576181169239286681966960208976279307612213028920082177756026003947182680755870765690206749330610339,22068687843956943137421666868926630,34401353679209778997006357381781675,1256565432829983320798350922659471230066520042007786059800334817006856023236584660360544290222761660946607,281815158995067740428888890052562917552,204721557802541106541533055160083585201,420719489729468130065467503389145186420931611418192647270389996724561786730237294745999415043421261611141503872120083730488136139159441762812794288470071477,223313372617287601062197030859077102022939352843695296961828546480020459384676006939367609,200723731917054684432660171225414703290,348268039251119611297962568813996480699,353584464723875827563219733036420634815,377065913727982534528708609712426565391026909778720940123606454077279186890595853427226792193674744519839205941213357742441470145,40988022363228455401909515973693944647853415649304081587788049491886414445697659426725257690372966176491839294493857325095106,2703769857682865580741826779332,3496096222969965023273751255239,285800814840509416315214717268281202888,28559851264043388645290593989171402,44461359549411616743750903688960203,4496472679249391230081975818444,3763488853013203693685460867277,34400759436557670040780546606635214,5538024652475905697906436711499821214686613780580679773036065109251349770789410413917283581636163865561322947021474207951,40988002177086803151035206805048949002204517476262388194310732226380822383461721814162080315738250380140425436975308646488272,28559851261625537006028333647435985,3288099322646693184499247093970,28559851261625537006028346532829395,45284865956983838750992329757593308778065824688259794748920617644549604539582425899649269405094286145904075185640289098373332,82522998053246256985640497239722853397359030418390460999387223327050180268449986826032070373963336484543869262037,1341088526040293936497535012316846137013114790730799319,3016268536164266604342101360234427708220789828257075796185,4277160454942926135776540911787715900976150641421953146331524740125992671223927170612993433288514729847704550842753915098,171944422922350416422360118762806521964476728795135958219843231917604965605239846331191436079281943240602205017987649529175306496428489152731,2351393827863147642176314222403924185389659745749096505448607986959573747739308801599219373345226303441099103361728795175535726074076,422397307002909603670698057776098055228181248274758677950452325421595290619373313107720905243450581459827829618420085474544948273688776411590685543956060382,148883677931155638797698606565929523423,10073608160796528718265562898728996321875332322962093060663803012016138204757515965403857239627716304560494816,36195346394738011339721935630756322010224460673823092102504780882887179175871076100327710411886062180770920450126576083310817,36221766913044923452798804156570568955743268775719800151023019336130468066,371185247731116927129183045797360699957502298067933411,2532094851809722817491685501603026404756167124435935765600652043502873771386133341536678244712130406983968679125273647333,33103021987555305858137282870778089,8192297503906061567385854473526284746338950968220512629912005510472606152171286040925630250457185538718126162635536956496990434170547445614571002094,11419359161535729140109969975728502133705283826,348930787247542048227791371861170952435,15746111981151217004351306873393275298763610357,20908427116463512507313604755603039853088950033457899125915933530728195966001267050331655008603439694032273713220792181364987,22636060504625674927611778955548924,329669071140206929201836254181430139133,426761587546799704031467775,290167876592982002906994944,980554908393378670689491458307,21294430418506025786934206514259845263562551551954648928950532,13470597561009150869015588264451101484585687301,159524560086853817837866151363186268423,41216391921713714413041105025014024,170161711596484910754253942039917304076,43243127347495326209808013375740173,23853094228247181346479905446140174,18912295178802991661134153389917943072250140943,271179956122050645967460099145922779409,271179956122053063819099328404272191762,1372162077331204079098363712612887889189140,8238809268004471508976906182487326769238080331627468161673731940506599903886728118947842397139615755316795669,206045106198746787804854426406432217366,82526172297886210752331444990793565292559349617540013680565267220212929419854885661994838126543622744607472261401,135891329296598717114850334464067239810719689162331918764240933244294731654056427090663103482605115677,36429317316824530308452022712277282,4446975634582358083198315796772,26773830569671196034715811441645861,1829383148480820027901518238560534448734137112724120266171791131031201217001527023603754244390,25152079700957245532521807400737064,21905774902143333542444542088812842,28559851264043388645290593990744365,26936278010966315509361283783072047,159526183313526001480518998880649746737,30506011848043777960050192268564786,1796763348301050979183616621874892530358579,552897130541643073070053814146042989437413972864673179397166329402121643340479218505651611170558557457194654399764791,233962301564917945434092967102612150584,233962301564954213651403263746882574649,30587131580520512534162464670554427,41522631667882115703290697276061140239324114362590993124672256557085104448,24503042575490565536828683127822657,10147000114319858787236998403281907982973149948819210179164057251464927169151510444898863755559412067337804099,1592496034794521382681532088442474977773873690062166340,93791043154857546053854858755781230357363784647721227424790895861811950368751604656477154999758588410195220812918768129762469809726997764424,6294210359497465997501882391980931801804997622449211761167438022811602404815755819570446380371037941769347253724368028435878585062673328932860827978,6363291263467382058709500257885062039218043454455400903915780430371147,271180037271510610378578591142101391693,297762730957922875883280833118063302991,189999762744103641826122243552342881194195961354577,1644360053834293267722837348549924491827538,14185311613886054245960648568760696218563013371953647018228457932785130768526393439816264882624851,96166438843315760955252945859008823622482077102874169514435439599103845489144821346751439433770379888041229909922239637697468057064137611938191662160213,28559851377683301132772476497959254,24895618340990634270245126234791178709131540749704051530723679522751640656749127404434943083915218796674918243028169341302033850415814999,20892646864586795759316194190902671780450075600534528195664219,250567915559458273633900463311363873121,20743062246509996745067051040687138033369004992137876763580586320497099043284743064141359101799006227623739728617464018344290,28559851265248772635991076624144740,4040897443360881755720910543206,353595012795028115630153512276848646504,233962301535236399153582388585734084969,3022379892600733387161614635386459726658685731425437905682784843459586550932317630738423253862823697416596326208705315388051593206122,233962301555014424824607952337401551211,233962301564954213651403263748223277420,40242806535669791162333526314457453,329669314647975300667681436734557002144,368631792487253364985483866905718778343869278924737992144775059887,1408686130622419114259671578748502100419432113086094459397072560325433909538187175511143904659166281933614379827265791324407172536831]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 19598753121219066252288911014741299289314979786708898660098337519793860239852396886624345248884845682889799022787566785115817854992982392641429154803473178752875101700062819197441341128377329862731537366253531674524612354624370722691039159458404564482912197343876367417902244714091962284739578715009168716085559764474697708332429393065499661608852656023772428100492354878488225103220137293781878435294670461689854392105257085372490008809219259517098256937335930197051864735577812852342262188713259014440822204779867890593582118326465160900591470043883649557142212010998623026800573635033331312284034034369536280892069975603845051948183047099007504889761256144805012442813336795009370284194589217738215036892570294473734116816192047420032818285544097563963646132020012081536854609980924045338536898831155316735181855030031956273280742745277709689118498015542328104045930833022200304874166650190992317552053403220491288053438944671910797247629598273411296762587058758630780760648526540333308696659853450146422080482818350401798452729955794849353028977496729382287831404448028105743027489383763937955402519955776716787426667060041731573914385704997357276175585633965153863083790140071940889718912895785056831601585563255590800330409060252617916325446085516223934935666258764688709319430604296832929300177843240715881839703440604962466298802866513968294572452785857014813952620613541269709700559140706591476363109726481218403908668426026040727990744735460921434874145838329209443252113640822835293922014157129603474184963014673332793745769468994744074569420844172416551018592190763823395537521114820960505821713371544959750338764864497638486566079574466631048051490302080791671825118193220942205461587752983386841882902222886310752828680847089686424485581582148799268799185810828778713419422123753295353045485371511469909137247614201864505671560811550554490710050271519570209893444671848585740249130159208643699268824743591663637321953121365040439399296224271428548814415598453717934832443733940233304296856229387273938660790942154469371520542583803764256484888703864800416815780606015248281405900373994551777925866953807161740470067680032234175557749917886519117354541998114417031121078592786990018945662710173998866585433520202591963716104237774237651970094896707059155731799547254010539652049477509803016228503253347578027630670672290154754041707658131085418839074609999624079318459186285269678236599642298155246701717272412373989839776499861886110656206945867513614160215092169393975844480577175641880064921192819644162502181795131317310879965082110074509904269453192225710928435005535269800985423633774108006522034720562250992593803416201458879249925206750706692211153776655575293248818346337919442761106819425221911206271452500960744339909203075897513657261962326234892425769661541800437492718357183518413144562465277689812925514908772379954472124786028334510099342666540413317898358646755466124938389549166279530943659070453281831041828127250859622254985701924414179452096980642717695528156050188183051428117387027869128506690718679228965221455499241769357737067084840850989679062402892264804759751334536059299910820540299589085884535874380405764800951973413395193265451122817776784106273676455513046284439146313778417539099557413700826713053231712911949430852457532501019558186530451448904795575933562334084598172800387917762490036041790261580251339173956905810011723996151439364801047041313695478862575557002091730911659373032878309865304965149610824878621792495514875979535826283430550724733544624677374064683013918641147023358883934802667309408250543493263556659458172114575629487324)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [312791155337426099837887045682190235087492854879998983811997638960810021779259835769621451313809195820919631592397394,447606166437992490392351740450328299844841674001001433064397707861,220665883638968400831200044745595853403,28559851264043978941089957041183326,204317046876234626091143269285555614918693928263849608224800994240460586398233990541122337993750992406945533197977581766794723613713639774816,233962301555043439782094423179441773154,3248480403915251002112605723235,233962301564954213651403263748224850537,2015838965483252979420170494325955854148586923985504904908794974160318153950861932,11329566017580634615902195384389431163394223972782988270191,2552298231388911267206907458427045247214969487623531782377912048866662968007436289772409865595259711621160101480631933552,312388539069637331913352153700063976050,289787362894078070596967764326000237171,3723877189607836898926196857460,2232716272766612468693537537718776557406219357575699819886512973391860064590873991874154633847,89686358585906531685659163138448153736043115782207525431040775572607647277173857285511799703093746302,24941045761259109630266512363959425649254629915020703886125950117288169978924609054465649344232238448675336048860365661983037599728638592,380176407275727795746611374063621244163412610817038977,25513157709174282682218376104739414928141933905928956340705927,30506011840789780536624645155887753,6154882267793845573696023048294701774722933952241960557195,233490234516521771023173930061291403431879913548913292,370973621919611607048496152033800931730249525959020144887074486868204623633221923293808896246818551619857713211093489877524781718,26611719850481367339888204340009624,4179091239545613168086849102242554022410383078242870462282227849042589,3763492480381030438511077399201,26611719848063515574542745813031587,16771946276237039124156189548710120531133373095,233962301564951795799818077683256171179,290370052970161854091564477485846026588871671232436910,28559851264043978941098753941576372,281815158975264327168581900465689860789,180786690857339584946068513693184006838,50624384756831494724874066676921438751685946805982794200160966,754345674949172414117142047153971817620136186691459805,238303738990202899393122070860877758282289637849186046407847317356808895654759116648182422342562676428367158446941286962542254814,831378619002477501220882307389710036466463686708182655323080604537423929835202333372908138061175088278753869105285332362283422891791559907657093857935465186,85175122133508940499292995526119079468504206339053162094402278,425749463946957704065770085732548061223516910339733417084135418744040661785977186769782460393785003423644807500339709863346187620569510242426191860843256606,20825795111744640516424305824718528745349690109694069501455950878158821602973755851618451956631407162976908687358914791512878,414712147443047282176013994025246895874570083610385511446539934525,11538982678284302081183237168882638808088979024194367911398109509907006186921935334557668793842075389020206336184408397315084007755916382611179674431,2542211319455989904089079040547587346124082177578644249871862225291824015480846351410871954255574516986462406929530592065,1372114217901758221361273008110946715474754,304684876171286770165947203,281811183622982011441178835392545430340,167492788306722134821266299056900184904,289786876145964189709578563828674337609,414705920312932479823075956259341028897141091439851199222257032021,8141520309579322202982049289868450396948308727131544099671,11539055866597933706069734890393511150759726826437756015799271451650080095584860321564450911512378619681653759205260885047594279836486980122580196186,13045727517036719101590237639160722680409099958580824578907,233962301564954213651403263746077137759,271179956122065155143330810951489035104,30994037522091017821628415673834337,353584464723875827563219691251489119074,233962301564954213651349196348943276900,1687921514361104516017138574120820961123174,23729359549638095387797845109231385463923743591,297766625210288219459963653745130085224,754363214886777036142216990919383917864269929845791597,167498387301676477991152414037833194351,13687111502994248028361965256141600276131250164208492859008413364189505710979618289878311832263831919277204765205410449011196856150577268210859613048,5268819102129108300886286179193,371650543231652817705481050994919655417824215188686225918152720148652328984857332633853475083094190434332582164339026078594079610,180786690857339584946068480707029900155,37484250253795169637154116935850876,46825518616197769787405677231235006635960620501555098592421988085984074625,297767842154857183824535631713420712835,855727453299151705431290333532192108031511412372274419098173152132,238303738990202899393122070860877758282289637849186045502779881449322703090581347023329018329416843465207827093762368993323228040,106868932620060419162341170035458502721772819674982802552134539,754352982591147203610280700342369474110483263160818592,3397303811303558013584450591211555546355393789789542198741755493096390,170604913555412091652759258157645905225361520075631698763047730938769993179919507355479079353015883545049096613007258250329037819,1397595451845935879450768584605997519005996774277928296986589134032862162878044719720288807274952956398103012237013795473598214937599]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 13693497140984579870759533158902236376238297012877444970156149063714005849080609120339923340801960965458738832974080869466599328585752644549847569520948077659699196335751873764521652901443789541419737184724847747485742841105831118729558252667938654209575599987049153054088897053900224201238728308894689868457456818893919531687874007113255107226075369421849492809568980071971999988864384796553294102157605656724556820319150021458076088380050162515329050081957274941122807284697122374829222473153606577512358883541912761007874562795929371021391769602328217225939415077899679046663076091889604050215714558132296019459914359932538841254261125853857109162022559868522548205759347860640384805989669184662642324677851473191058993525524754910859454689008866007462560814040080159525674109190520953511794081881534007805765208133087756508759966158204614376064497299957047251562811093150473473483679675213161254038837565548072522675768430079163254206435055481921143162826685584197004908499065653300285251736298898595896742740129607329368650514994355321979708888648208275492434894523272132852312498016004668443004809030931876479938320653397998074029244914722223084571892338013201710615215115782096433548869357326037503872556167023517787739428255095340935553074243602496404320659600488236492744764413206954365494875385463608438907604139288065195557549123072537607094311987003043648571798179563332714941625172821318879712386335902940409509461519047613104370988132192626740064999178409824985504833357065319835845087938849210698173814391809221353803715807202851081344551526329249046001841009020124848856535563269415737211879074203249448754745653189831519339320539935571794246381195571168028289110694828439984103524768800785037218271975461149474771579026135507912237065197828220872555827973834426468806779835580396571051791488909582729860078175173204633674823074172013792037925097424704528211554892887549877358956143849471061414540388904524256039763856838411275102780859318420848021926492933963281703749170583231493022314626248558386017057047828009681083997381742170285510189527300897029998704697255849086616878123246587389149919572192348436030379906579386704234294275214785292380296360381447404342171592468545981098855118473410639339845618105130912792446783124547540170614559039552738860045988058830317008669106740580341757119268883738776768349600977420588136342551663986367193308839344686685450022957398826873753165140796747895374057093476781441425307948057159760894933689109027567907138359581384762737533947107503880863564519980232794033331392845713522222770955573399050068598582379192623985096017885349301305505728539928074221286441417143901299599311648817064789232986742625861047328026087249940458703803329187158309680102584598457124835104847398469862375504430733209068126000872999490426565470897394727103604213270826319719551000928013399714519758249275903246616719874621771538911287483038231229166692907781770358782188253625061515778331429186630866951628795753824024642022822103085731566477654888953945756659861495746372025927029703620257953264283935059326298481378974238296)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [227993395701229340607974447442779711531158870290932253534124269440757467258059,310328529950151444887086214580714850354273076073935405953393876077407172815436765368477110075283470260447897156951410,2542211317351640636515283809697225891507638668182535857968335210640322668911137306247328272800023735385418445425188380051,37731098487516112247916868822581160567516504429274597584392658794185274935456451922906266494235578816479126658529,310328529950151444887086214575244173270251654925649767506831755667144509173934535393861260889213375766708706621890019,170604913555412091653089533158986498071927749764667234399962725740232010552491814846150263916513026127849425859638780870623600125,12163153803728328555771884576670774241985103502910233517566,309093158754730584822688979889771972746677444006623822389479653330416068139523912301384700414390596463200991089040895]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 494487931665750505441976486435371590917522510759278133427847340577340874096406941196518289366377096811064340551708708149055948922012055581058718152967673300668230171195843357508563612288804152809956877679658959217994159367609827281132736687612514513169388543181042974786443002055752537008655169628189198923430241164459870820670277425878032031941230553897135879110942841255004567104022347947679126241698570750287821922129123826308264086743878649602548866641946456674066475757121809125923425851403294527040449525838415693334285178050113034753502360767190330064741110439146559570319999153132730381047089291972617142952353044374657953511286375286387298223329571562337252128657579921887974458087506826855355596600164563898998573604743865444708432933463208293148002321427166010862860679085797506878842966084134918155469120855826209073037777463621388643857611864095139751363022007635188581253518827536327375832594101665572652994988340697672000960597310245770117536259520624056027424412901514236307816813543958573686345620795971935102345087531711377594688639122595624362296700357509556203145362507103432866085965070016985457756602478262449734587896628830750544991777490055573602766916802851689503227317777288452073196180719207199331791022932917261521187042544965076957126551637847496959292876606079222592808381260847557041849499935208363456217505341751591307941646261447208022651396722134044938982800437928885251534969777995889851987467884344368413350428675092732983161594042467421013023858814708887414794739724107022969336165150735230925262638079233260441084570957158020649223224425213733242042825892550936498651400413543396374119067581840303899313783053024413339422646416057434865543978804401339017536997086197528105619336225003315949655250179852092936648552687438231410091511851368326527736310798308359556320590197971424054495612217687835514066932122875212540346519683652178826264171772321796579229227024390755110497749765528821121426108449335353486653190576079609641736060856285669325042947780579901865222282821010494635216987429489479673442218386051240166819923255184979029627073788973901629931365035520962994386074975567615048391060847812215381006521708838902032652651927901579512389430965533942530589534476217494049033924264247087296956869705682694817903012622688494820612207954252857642405025467691441832342512851717046526803480134195256239818556906638996049423701037219828677763593224217347637950799233819883539059511637255636604224520409434321939640873267270519416813049529504054280731583466968481012339000477517030765550530594113771887752070168430681323756022453970404573276201866897574293148727632262174169261816496836073601630940217142576766154817594043118428000774089168013520362214639809655490260504927918327452871215754184341743883388077)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [737262781603288903140196611669498178685925898286137835864488681157,312791306084509859343764573936317576688815334225789899158224690194499628537476630533690809352847408203546238300299180,20991069220408496246099718006039567841197617402487684873286382681371275862831082080813882022273434485140235657239823210618804,4277284828047224903412023569552588781865121202180797558668826873201787763150455613136672091331202534412554209227213742048,75941475560163183628191823097019920997875012393565779132648937021116125918549239035866578556895706654496125300571815047092141613747390196024698471387078157172684962500480721932854189596748391899207933951]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 31028111006449931170704088072948827611533906049866596866693914028988683983842843296778921875585567952287465767019046291178651254373152340102176022796908738734054685962398474967917506521233391767200284037450057167308057808243802176986842276927462333901200880250425279646355906388446261841979352694912349620419606332926665403281729731787679346741021006451721142248588113825986425277640885482470896727645805515175800502301099331017893877511841006622432900810329314868716249704243243111422713387528793774651605944702140664430457326540246501050822783040204745206416634195960482115203948296662942486696726915846160537744247527567186436525968450690298739607828929880123860998158182997208165386567724284378273648765030286153732482013718299703242796011242125379821163264821750000678173411083494307801076612152465857526656048729497536888875444625204121453591505974869967203055117408539823178430404968531674017041160477664940463545344823630327165076622117764964943382055641219514538992196251881120191930928379213464735457018747901946867894973233009546478721123066287803480755479582494255844406350379437677172488249410979983415001649033355138826137156167380064022781776844646906121285555318187044875619391164799438130646949505303413237638657923327430385227156612067490236084451605933819477094103552410797691580262429678677601626879783164753599324096077835030051891483715689884694375413083707364242629175686149660952909968294855114838965213541549624912672616347061626527921524324771020661231292508543351043037223632406142517784153777862520884419566814855132133221615326059292197544163247290344447763005204056622454857264366082283578994307819496578064542650468919115651232624179619835487431071154576367071713200107711163187150820644198949245846054477855892341964279212251925936779071557433325336228529513436292198989072215047445167320287256196408151986937824338149004097843445482146947844169381988733980458498421229130355333700011890524993824976181495263396363958573921028319747287001089574233916139536470002313711541921976083811191714414481748616895292161357807180540040610721048979721048794153421499758284218806536509272511142363444367326076124729305640616166570506488387268363183446957461118300403147661482100298214502889772298183786175175570860846699494314095987374317737962271740223203946776328111815371400129325232295482436584915591572320940459630789040227082148237876801618905386428714578023688670925883068121376764678820801933376433400309029946785776338586566739755695714503683069739614333963662197007706631033202612308694320596099487326074700108521449233737630906266875790076752021375630458422407206294160355261128888390220648586076607034446486336626655669038651344584432431413625689396784674868122725043815505781045908260653032)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3942829226965860511807944409680821580115255285896928236176639536067185626429071384,2562386379444304767744119389686313588234775217977670853904176662073340956978740921161040321572061190381327018078572224636,2562386379444304767744119456452211711220684432293321488995146271279199591805828969784830390744370752474337150812668666119,2562386379444304767744119389686313588234775217977670853904176662073340956978740921161041132917972609426116103997986283877,1408614110335985556620759567578866619323431184241363441231666916117355259621719767725252995215759498362898418434523465862818508356115140024836500,2562386379444304767744119656700996328806004656826606442390657015282748562742026152319981124077470044409388715465364316671]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1705313779800262763382196940368485242865665239140516781008141605413596600452404787964034529540866405124968998079905074186054342676837527063110563484694937741685244940156738023065671447452579521633780873731535677273131199311163839262274571600768875791971961949721249166983425514307189406581335650922189177126555258197832859849377400783009381272792380030026292675178672140629373093336207351195288224199048281615715373845157095362978609467612253358225945515170881885969479881215221685719938025963107241106945087136368767435962573962977647666632065083915285966341990380865582424775664420812840383016329648847698562171227783941735537909862626272073785835183327594937616162365884448786344591060528470818985106030571902777365301421489533601602949587566466875398549013615636053362337511559330298252579593232537612619446919505130198555561024699976976802605455852444256428318224676972132507750875790570098664322238076205061445930501868373451473197256570921124900288112058899673472067253181258146332626270689880467766926082913517868241554963131746761129389360441495167088776264599536686054455010214905968709979358067174683529673905190019926413204974973127955622756842269838479435146795699865727450379843392527977943343393111536738168918996333067187212871103682240126941964450604255792153685384715232115183605134754903167474180035722234294256012887257629403852369896250076511919499578017144895086844082611280081530112305311224637305320728283776986916882738234980116647529517404603106449529623042091106271332047428331094094338500088837190616133492801843635588012252786466529900119249350656312360413181410336083923201886794851651110262474589036668883536596897050286115607939394149937098905297447334934367835991096505554622539305015933560717821646608655211146083860509344912962587752195147481175233005120003488158916614335075532199504489804875916911280193308695519486080998861324788774942059186836394064475504977926209351372560430727018214771527687673042805431832386996856363997840423646118890080293674522636353417714130910923068672610038373363303527675720829164584253120811265721583133880527557164655577998468170108835244701111300560904432684038124293559426271823546049038455164673264289301010658854315137365306312570634610650541219441655052637608410399200018857641844320780930317976053648192271787773369346342414509896362892414677286928675198167940084034688954319031585176944792384230301758150602262795532000827625879303960652664999654412392023666785174338603164048428868827651825780011317351695155566892944945787454825045960466645984813328563166561449556914522315250055635580698781923833513046460855554509663141277843484739437904295559770390752706028675490403976175206586408448889326679747833162069236999125494152)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [904032306555553959090758237076506007704358698726203912,38182532481019269939424386466835641685646403103734118549587974877258255436699702160969977402270661956428546286297,343615579333458902830439810956124037850,5457522663485952303395827270708532668932242420602374866715652141319148462903613419852708724280478098266816596707358843612,1486422505706690100470352123051400514085598,1673765248010114056938645661997122700281684896284830460532860102646921837348703762421912605565160163661086526012520494416910764091682385515619039,28559851380100857624096555494548192,3268310416200443119517873316580,3723877190198438901274415637221,5538217972176168199062319487011431000562488007196732379613255743372133450030066142947476355447428510066366586238301414119,3248500954916242623680628400873,10073995641832113229525245734927925991281028620846395809457475188864244769067335659231831678553084560725811947,30506011840787566422932642013618925,93547390294867470473851696932787633774436465386222,233962301555048275485372872900047577839,171958756320715009589742444446780137060704512431200215836515777638026330386466215253970465863327040187469327042477736852245816052,13470597561009150869015588264451108081655456501,316485544778903794068213115055753092428509922449875616302190723892476000626668651497662115762932792202370938029843191,2674044787859239593324167930616,13462078443581872428636162380511486737112387729880360166140,3248480405686282557185776165629,233962301555014424824607952324516160255,1916619174420104952083103929555010114069248,10544838505995675841324780566001187306464323239841277158146,335773713834698786102950034663286442576601155404427156864436115713543786039334920456312024008981293116293237534305227258896425733,26936109651122743585088175274861318,10129093363857119491080892857366517508394820580485260496377046813812958775190012373917371192076931439545328393,38182514079275646952928182085416727798194258456898625295197396420631129321104916899910435661614095308441371386634,5527937738889628738105030416991417030212792631398647493704889563835438861747157975935412953244516652222871038802419360523,2562116724285660351847296910908861073965109636318657321461256937339980845729477262962905132689911038043997355577189476107661013525260,329669071140206929054262294993610220301,23079614046728661290687822404942280802415653828316580700370558086714644812206625760968766055530517301026006679267465325086904644930741011,45284896247276553222816070297383160125751914557065142882803023754091214737053328444000873031501612816584118087041244494668564,2417939932029530052076167082852806824188616032973452415263904721187468920519891729359184267166828127679261047180333795837996420932373,312791155594327070807907768120382143688285211721382404564203967088814722919100280743457377981946633726671193171403542,36348583891762914732481497681371928,30506011848043778176238371841254169,238297292907727934739677328775836566044983630443694910913305252965463447257110714141766119529614890523948892904204324245455610651,289792230989302851790688416096840196893,10294171508966859688855462783670004215815874620577825838104191334498008091820123090491796526532847722652279586,271180036964486971459933571157525799715,28559851264039846654222670534550310,14986306759319285190780893039722471562405747632754610069341490376220398399412248819759965599736623,1343970969298977853263206788986633599878428506212901685,14986306752354877750090486957070452168707876297424104272594950964155085872249051099141041168098108,281811183622982011441178769421579330365,312791155520912716827549979709147441897411844812891490238905479069267500464730992640387723294861076763894657333699390,552897130596704963006473379401258848558917283440339113916948265715686702190479623178367729159217742829942518505907011,14986306756335528023512612439131043898754964914179403919340818722222041034368156135921972886938441,14986306752356395526875065633893146135178382166719912894868490659107884144400345577800471256015692,552897581957246032423229991106661167004273282122718882249921430207232910556455654509425454308804625071027243502904148,285800814840509416315214717269086511957,30506001937267399876003405139452758,30506001937267399876005604162708311,1547571668767034081261173200452866979016253982134870886,27259933180821240364037723493539694284635094894171462582563101871122629117670012265352,14986306756335528023512611666095006553380674802790085799344712890441672928743852665054706562278282,552897581957239312094877347038283834379154555027037695252630345827248314634898062284568189806799024409840491178337175,34400779243598298606864944455754648,37104328633497226810817480255362103613696420256887146792191607292907601393388083770213796989114761205771718678404899971113972,1368908108657967461355523139917886392294349525759448478940402724283600141857911438463730963871048334918884071725831356183814400322576270162502655]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 176316515604394230172040157760400558829797687962830563441262877376067146869462686920698598016671604824365968269468387755008758145977587992258441269337039792238789624326283991666765341560550261291593152363208151075164786089313078644086498701162848476287510865495206424892722832776489819840397909926564569217946321707651053373177762963724005004133190830040223338273042456089858826247866849424697955801756257218326516374992141325302402226727019848868028551931245177984118731113365093360646598092925124027158053050426944118423688168085462827689456621435828674549462262069065485338522976862434634489131518907652557697814889751743626355100388021892608063967645493270262292069123225952675790281138728941764834569827674403826105957315602399675446032438291601864686757854553124486861269819969625766879076221034857078398953687881730725850715961600048806963774223124090311975115989566016887879591753347529440295678619692352372379190119423680661287594023149972391695980398047067474391163266727566132582587833525141243988188576483518576509168020989295403851117767242481945631156924251406097887286620831896703389408419949299382290720044048479063842027207921986441899048814950060395942054818620185425653615531805925564332443464193761492999914088776397413908881826199971843931067902767749055510089053473554686939817502272805036570347808767339661587923224930405861186025467319557561195815496253707517165646132782229968412541918087309649778407888716531428044017852498973896763503626209540107121789459880365688223329885284612228530280749752997939453417144380076672479372603298027771747654851563064782396359351488622862888060850006643383935841560437394475199377118437206090700757340826213160402786464143779797826155094992399844267401129627639647586099060600689705665991298289859298229562033810720413080874670729985700674291031706479062165740261759704229235037616507456917195534502334552546401677145638490035085352224876435926048382723110128605858623624296850394783964546485088994577218636658629617464679466852341896945520819744159506649485824232556009828858955007433332463704577623185819469678443669049636307865792380510590455159212610801383864374984318494969637616051407311253971766208743353512180867888060143021356044157013487684472164558657820806587743292123516822337878189393010975358777103328839920748747048972893433974407444319346248418000458442140619145470980379610260647838838641197283599944819905100801827700626399348544569612383849497685377224198951632312937334536135940510136688657627848426350727914471132505656929933894932231532607820630672688911020883147319737167437008310022924423520350690803789880688727650829948607985757123871650605458687880628002432737901648642097737566679686897143235287992670345518975860570402618484774557660240696635993402641088695170028369035649633885891255176009484447827876701551583590576499024003819525817931644378149326321467793397004079165486853522436552185302915875861894360287148350164850262297766505361193062456349073857377583097405125213898104506041947205399349553974148621638)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [49585812592791359151713796349806009276613401081489591350717456378409100454,2052652364263082177601238731893233334461624,2052652364263082182445058595743188119561566,67492380610014564464629293569406484852242887337054785866203231686520934949583942767193536164321384614612560881071,2562385144524194672595486974002586476257409186878157853501997201625593413921093933004030132558324462615507276301166814640,2052652364263131703673407469817862817949106,303968741299423626040061162557250016199061679189076716669128318368681499885005723722021692757218011140466276655723754907947345350,289787362894072024639505948485996914119,3723874771756197669667310642632,303958660165609282033959881609032550679895334490758734561312664627740101276982141848079814043622582229299332629255749056709371384,45369495195222203807519864874474372142877845096619892579277779584347446580366983026853678122540040229522130213476186225485311]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 410188993185619625949663797994205704715221688408072041146092390270909654277648317517889894572476790848447675963344911426436645273500728371202230648246849971995000063933661515351925625150850881874117455978934790027975125803143160496297331883366537522845439967378623076308690791229698283052074478465001574931181653624717055604589551567004328617909971965684459051667554096466549755422878409074526692611253614115948879991035365836004783363309007552846897625135261469959367306825634593990962669082426238932067123276293173758167023861202473993554004232444180338175537704407699016943158142498608254635103872014933341064834481837511628148571684939674944610567154546528967066318357558673357670817845896113022404247961854472539019677756108186186837422361190317647684602505216430696683469948981391562611043432811031362984516440431686219891643005858953333681633232016213679570253141064617197152469824236459826243022865733567496822392113789829950856402429630378904454866937902695014910581193627953588881129864580844730179613320529277803581540900549374517890430892250221098003817239181846141842790244126407463149574181945383129904229395679363439623950050795618345174354513081695443479612078996356788078799175358364781487602121025042411525610510213314584109028621584145536680164215952171178362452702419817237086835572066961045456887023593090932797051654239247087189608170563004408427118657969949724633323007932517731775390956366408018086626221379415295935649894509916378611193601325688521512172651750375251753975689500087292362056760825994932826219589755642524673551777893507646693935642832796808475186191016457413323119595518862204360207585230994167813098261972171351179588188470131956551540305769982565204769013854795513189245992900206322216455465944924537943614001033460415301017472233243058025879098407935884989079577850817756033707006185554564726419755103194143708122172879005057931379885940998122855127796650239895095420296340434815428298495665546568386688977100361947495203527108252452489742430149395934066780613128298791036702805261127912358719452615474236051213084703389012925940456739344904984650586981705252498686608522380708098288212376175609426048493277708311977322458355592154044401923452008687991608620002211153285780936790905400409833049203274253056836754945431362534372179078357053132421552214131094189865466812709845368165117888040085986774810900395015764779803251002583492652261649813080112376260981141284235033861671025398221609866667295579940120801510158768162952782558359358556099283885425232613500155460829568717901094003026056410644453356579909827063915490986977078047471101276725978827561963229330273454171288372426377595682355240694433333769047170161074617014530822373879874676391573421752924134567811486827954467867379124954235773598047224789228370)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [26611551472500956390102677898503853,238303738990202899393122070860877758282289637849186046407847317356808895409553839414116569754208949374702973828992395171405604543,1921983935365441812475122746504782826022758,674797087266800383069461659711078275200018021074338909307980486810559982609540122741326924220015003215598161970177897,3248500958310695756813893379946,11419359161535729169855591981099876800440969069,1287211731688925273599216377685689891085294655686059886,38032207360698450613124779737337845989386541094112898019003133340275524386852062811196764153202851586511097866097,35957838158070603951602345933139628634022860435648894715668338,10948041819568668418659565812798846891606825657007754569115397504726175029558388744792186682451827,58750010629891417510096454245977253532441324010191344332110825287211624308,233962301555048275485535035486210893685,41216391921714895419078755432703864,1921986594145951935965295767297415696197501,22068856289640741796490969813886846,8656052683305351138320022340064064946265499619441110001581,8238815992433418513748692637683214431236080817767306766064040975411622615200845217572837218139800747393525738,26936278010966315509361283783239660,2817205722073689563284860437849601596636625780044632237446912443736711733254990047670222114937945149170290290922201575164630565758957,30506011840787271275027462660728815,312791456391266514116735370119606434153769223650948586319493550219318147149982041870785317089412444464649310140737520,373681555305875317134246403459970923620626366432614708445971507730624272726417552115496641650364574958069810785608259171004819441,40988032450142041770642862839332714822986244302232767078854134628241571268247633286481626219851919445575891135326465093117938,121319355060043456867103959883122723962839407634419,21156353386432479361071165655782821443456958157862523291572556637318716188064605056012506875720750041724210359877747838396404,20991059103942202244107023813518528625706906417603366035007395805608961790963649061682965398014719863324980007394257232046069,21156353386432479361071166202729034423022830092452280766038649773980022592678237292287294594115591538488541656150989609215990,2562387610757255283644296152064632689906394494410332909235163827137684105621726163425664222157895088944161647174269118455,21156353388898712164866361452289387876858663994542434825526306876149087761452741143618027748638516320618269065587029809670136,315254232085235109345185253061285108666049624514505136044422377859106768064657326707751442826538610204929745517389817,2582562669242246015755757526336601876458586576147174040424810155233899707583106003667425679505024596875472463183546001402,19535199401575966584883336105166815977527291975713557353507201147364889527904801924304517308164275983991610721107532243670807200802121723,2582562669242246015755757359454466551232148444691029463174913689253403024894944606552255506596690995063876145814899369980,21156353386432479361071165382376509365576348903642084203403663940622494872139495502629125817613429397098680886283700728342525,312791155337426099838421075035735862609786472403923881023858501577467159474191792166278822518605780787513923555403774,315254232085235109345185216390658705853714006928411693193725671907004467647087640832850521269251152737175153888307199]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1935757245323254423478923305121911802720416682280043002952294331777047100282279884235786526640526919038013021895307552232101104678707965420506584766188749608166882740340144353696041024961683102728707335302254982327076357460552935461937780130832377748410980559580573919981569201886639401166607135096983173082281524290200929949169029615710963265032655031164540818545283559082902647093170224393310789032320782091444446649079295944706987185608695510149776869723441074072797994738279901926138752209587557833526488473888302969246715485106008926103279905697530029374283858825294794331831357245816916068148851045440000661617309677443483098488705187281168373351550502905444386858897514285673173759418422044404071053764918393307768625386872718984478647217126974134487634975425609111820038442086470879514680645475012639325450076347449597755409267860710077076951930376822414616383730424074931440986917891089581795054799859808580039342317514130779849866851255857126314724832011804735946265549709172034136663881661879363835000049454235951234988330937345721684766423755594262548125678275396924673035844413583876789207754634736498060424289165195091885663877901131837290438262450740406006618686488709115277653683932328756675004169374934577249190208403545056621534031950516878457693387993084721447006398579048434938156848589198550253599588291893933815324005104039603773290898039090058306568502088791511721576638893444141640206955706434808222532772994356005114947578128915148414772443322350878187349763552212306825686775735271972771654128713449472189627376695747864259732925475375644337613179692071872050382596586638386342912016700147577088654886378592346271796036711217354169868077155209051528983899454947364805623667937944170064770507755116897245170239273988340498342207394473714272272922412620494900331229708121270516375973098411384990560848986043581641522513348938576262205734019190632178764673317464958607399906861779970463341470218373333414919752160125718126742462138005798923105490249618039512052305360070348960412370572913218760681035679181603919741684829776258220237979530807374142070012745536297265885852487325786188893442808920881113047472354515966805522340856792379321649731025163002552955506409617903375156215845258010219688629383834254870328249932940873930707652803327402990512721423858816507538005562902597174356487150105857918965123324859204503067824800319536559198494239114504645183614791675719586526312682883150005353150041960655894028666499532358314542577669650521373615184804199211408841305094643982835567798689416700831267400903337054447152691667953072121860825348432190680576237419281278415163157732220193758047040828470721693233005155498277631522638553430310727243560267123788663632533787318983409551685320636544898025508001757096321596671727478506451121084801217621576060372688030902511594219430276623675341355102415987726569367639276599465463026822680469861127926592466596763314175805214328803499650429148335452914496113775132048469512203537605)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [315254232085235109345185244909162374536519214686651330925019926627561978970195149738816812230589349423889040455870465,2562385144524194609875798700769297439791413995929523413519117990741507404031958203528344246740034623369539809479223257090,2582562669242246015755757593106567606073607921640928970489655664999770815621315224366554768906911733677620030996320724995,20991059103942202244100303485633258024133007684473124929203448940741875137590908181964348292302457597585553254563745116563461,2562385144524194609875798700769297439791413995929523413519117990741507404031958203528344246740034623369539809479223257094,2562385144524194609876345446704972392196736018814411392438771458086817320282997457836168771444176799304855172968280598535,2582562669242246015755757392808892632843628261824524461722557363799039766225151013543243691287717756427876234860882405385,180786691055414826787433848210903541772,40988032450142041770642862839366089620422508522270189293013033880032238526409455986012048744974141628791213643920573875726349,45036969968687495397949436834252770642320599100525069846826822654773898801574773948980408157890844251920300457057717758044386,5497676998130797778069999613556241940268290060063689142661776057465936623435163433782063388639455523661364180949131176163,367550364733101961323340660517142538468,312791155337426099838387700238299598352693771388402745997173130219192975773892508438272929870779448550118827243972840,670512476541635137553519058059565440353916723797272818,11539956784089952191125123215664729188539386119444069769329361468604819162148827277493545943173961059130945182862892841675525586650507587,1640335372617608975415354258397123522393869995114342724,1073195599497080955697113769366027925235066656912836270799470092653829884822671489848562258367839273504247376665686032043027494744835825168656712,348265605361961126402360251552511633738,233962301555048275485535035486208829774,2562385144524194609871697138331673797698102383657290749193648804523047764934771932864357446423468944062228826779778394447,5070913132336810622118587705680,316485544778912753047181826272595322197632196226988102884179662490615600583072506665146836406714315712344024458307921,2562385147229807481337058378237729027099433286271637899758760931359458875944169648244867145568028122667775521505218242898,2562385147230064353182049266247029439039707120009007115037547778845317485894180983606989055866531964745723855582112360787,20991059103942202244068942957213071750742854726920525817394371006652807299325848529206043568290345345397463990300072912988500,20991059103942202244068942957213071750742854726920525817394371006652807299325848529206042239062349560481591086493012632643925,2562385144524194672597127412046173735200688563548496069526012078698763323248413260958837597307723994557924911183934105942,2562385144524194672590018179678377965472564376736227192009325677564704193752901839859804396454103948045205767132983437655,2562385146628543877441391107256117926469114506771719321209816913552130737898645916371107437474712789363455763516827478360,38182514079275647820689211716097124659861974153786446877834520375170644602095659201282034310397425448919186385241,312791155484216738972576661740146373551103907880463560362762253778297681580202254743154819969289350650664458848938330,312791155484216738971708892562371787816297895090983918903666972448469567401176261456291650953115368267177156300351835,20991059103942202244068942957213071750742854726920525817394371006652807299325848529206043568615052071988409816473613291858268,20991059103942202244068942957213071750742854726920525817394362778728065478927031697607070925025913748405907228521436557715805,21156353386432479361071165382376480845580467574244466100507650193277833226300689502022319871592954677191210228137613181692254,41979616403327865754378528729080647365653974201625193560248867711963271020178726019106171945292431965895496264607445867931999,1408686130622419114257717499539369851142844136840788137523301723432887863762167411160333371894018173712406728124878404811881430755680,43962784309696056024912239681317605822386609519508358373178350054691519106166083772111810732040795130507796827502769525074273,44375944290189961399257186748838087722279362446361034135231244030594626410108820388464297206080854912907252022430656633088355,43714888321399712800305271440805316682450957763396752915946595235320220618872509042639107995641139628059660810405633274784100,42723304368214339901877398478756160122708350738950331087019622042408611932018042023901324179981566700788273992368098237327718,43053832352609464201353356132772545642622553080432471696661946440045814827636197696813918785201424343212069598380609916479847,2562385144524194609871697138331673797698102383657290749193648804523047764934771932864357446423468944062102723788772845928,5366550819054694338978544882973340554490552919861860152975871403094579855936796968510959114907361333790719192408642398569,171958756179494520783412780705489483782085465922932947496094660328199036757943197020667568584032685023540072218921708605006784874,101234008057085456862845030003471289990046072633927661088696085653069432627674990348073174268260363802714842605474081814521170661952303769963,38182514079275646952920033941511389853849184674144987782553190547056465576102372338113018136415041961616637798764,112324559391770437633583806473440867979545093477980928700551735800094079188682738442604173411876421242523529825420747303990451887888139667360719564810605,20991059103942202244068942957213071750742854726920525817394371006652807290346382469444976038846905733188621117534023368943982,1408686130622419114257717499539369851142844136840666705888007126084327129815666540879685897160181367599225028207714273362406723922287,20991059103942202244068942957213071750742854726920525817394371006652807299327675495482912574256261272032111758973219924715888,11539956782058857383999221756226517820562179168998741654634558900563554738884671454436048642134776566796278030045475748893935035310254450,171958756179494524692029903174315506310523978092023396900788458777116553577924311883139510990308263704521528436318005436222646643,20991059121181031443999875950975890478895396259478287636044706848450529682897229411048493485624088307968670903804027006462324,171958756179494520783412780705489483782085465922932947496867790717127008897608978733772995574458466829478728620752107302606186869,43962784309696056024912239681317605822386609519508358594061196389665727506570407273115075021641191730066686833040555243579766,40988032450142041880741995951353429751404397868460295268289161623685118429032047074239903562265242852090139926996146771306871,43962784309696056024912239681317605822386609519508358594061196389665727506570407273115075021641191730066686833040555243579768,5376637732640971325656888317238977319624653333115099307322866166132497987608723720160119946394164705869562550833098369401,43714888321399712800305271440805316682450957763396752915946595235320220618872509042639107995641139636522289247770214175713658,2562385146628543877441391073881320490204894469349505162310565122884872576075946385948582315252529574040947169408044870011,343897017576058180217438772589489642504616477223923402468832498541994448726587645141885658593974424926615687928750920807192045949,370973870057709225455896453461099340809265671391477952877558253543699838957935927468028768933995943548578602510261337241673640318,11630828274861076386167246190571633289577645479312054419864845355773617114473301100219646761648139482990479819740978789143304883667052927,25440764036478351065185071602934223155504813364033170126191591395094941934809774471965339739101746053222305263841232151694596048580356480,360143129065030090956081067469353826896991105183812471793077016688086257416112620902145547626066474833530775186447580808601512321,95279745227661937755482080796169303050600682429947219602138261095739383008594427976420987871782217312084677385690120254473140531007223605634,11539956784089952191125124568425256866267325383784893519987489236224917817670480771134912599014453919487743173134344255943250999620249987,11539956782058857383999221756226517820562179168998741654634554376882807847449940302886386138562346976170405696157497556656847274717063556,55653984492567364902801684656774138493719046079482865203932344727369683590338637978258182279456657011353294953517599380508373514165713432706893440199045,6793699278878261024425956659940141283362110763229879021631091996442008698442434601919191939029023222693718153660373170964036657019778806307962857862,11539956782058857383999221756226517820562179168998741654634557091091304522719810928585185049316522030799587505089795169421035931841964423,101234008057085456862845030003471289990046072633927661088696085653069432492871964998648327968217122018694761075752388348554534323556093897096,335774127125828858985875678014674891796634186200103592730050576385821808389618636082908626689079812496131115107132039540508830089,2562385144524194609871697138331673797698102383657290749193648603655792233291827517209859356107567603431954323121950009738,1408686130622419114257717499539369851142844136840788137523301723392443003028968601468257882228050294158198754463184913957852916328843,11538811950961910992249770384481566280810783609130282140693973656206562998756196949372243203227887380924988512941125296267045317109291532923764320652,11539956782058857383999221756226517820562179168998741654634554376882848298889477487069503870002854695672074756579015884445324557781412237,360143129065030090956081067469353826896991105183812471793077016688086257416112620901833309964715274027417515959096123755742734734,20991059103942202244068942957213071750742854726920525817394366070139135335707722064298491907013330379245786172110638080436623,774433390253065500178695381285932247660378533083448790620854313386946654484782728192089940339040547041577541665379909433497364754301404691147152,891671198686246259019907218698031972041550685946417537094158975357267672907053404586745589430620610186199718075567949547488238524569247965306437756377999761,5295942423950755432230140843113883198551850027089186072546908061240602749420697432827943529104160398637190576708950010258,780531672905006594092909205885915875026141469658147724633551228925452773763764156132666104094948364784732392001262647280819625171535084916943251,2562385144524194609871697138331673797698102383657290749193647800137679359559285052058568870614462611683382298664276961684,312791155594304672539232337341907048797714585859893168840013432696684193687366063325381617866764057396483426355358102,23079081627808936149317183693643744423584524888112619582548012494288898152764108662393740142407423798805205386564853144747803010865932695,19807763923185910186607960742730193505120307764672485489410937387259731936389489843441339299449378348918730415408669445590912274098399640,312791155594304672539232268080694014103922567677817037829907379471664491265420667412604131837986988388155068652824985,343897182870323434220790381168069678249564115231431542879640945942477785598446002972546961553829275463608563396682364985626700186,20991059103942202244068942957213071750742854726920525817394371006652807299325848529206042239062349560481591086493012364208539,335773961831563605433517623845914298651595159549684406902312112020278822952429670988253945258189243092343522895070909498011003292,2562385146628543877441391007131725617676454394505076844512061541550356252430547325103532070808163143395929981190479653277,11539956782058857383999221756226517820562179168998741654649387525433260755214422803552929543532802036869202140035278448655317619615836574,20991059103942202317505694657831533914734537193489986489617238855752453878434580887130224513925183095347470353187097077197215,352696994632576730737486693439672693904363954834902808139054665236855315068007707443161887884877735135782286620351745075640904096,36030112684213072837534056348295292296674871520791022690681683771267279688540726069806517343206156598720570493302571605797282,30506001937269170763403694930831779,20991059121181031443999877591447312937662556427864552725311006933874592213905166761779372090491958599478535356706430923155877,312791155594304672539232268080693710547078626918381569892290475028870343325112522680646888557064767478902929561332134,2750802449047694585441881520641503315722958199786048733890583469750160656542790839656475595987973850283728542146849523383557601470888,99757478178645828038646971660450570450421823383979,20991059103942202317505694657831533914734537193489986489617238855752453878434580887130224513438217091927311163621978688039340,171958756179494520783412780705489483782085465922932947496094619883340312403370243666707900246318608257407969095321431546139879853,2562385144524194609871697138331673797698102383657290749193648804523047762377099444260825727886980436858849808916959832495,35374671670205659435571497480661425,23594858167529844208449983543747379276386773427,101606240355417609809808451817544660429440868593032827845273904531403153451295324002862460555698164421870244605609773675274681560395623279028,192408657632726385213352208464942578779366844918544839565174172571630304338148823571862555452030869723864472681965890710507454843359563196853,2754040200208954789287595408173418384758545887272919177104227757268508383020648873831013705513357737909812511566922361274,41038396957650106985682180645665800344326285828246462003949698167233210053838359152141096665582650692008033757644,30506001942105612253966910003390925,99757478178665769460548762859192804582042035071452,99757478178665769460548762858159786913914300180957,22561097320111757633843984317953605614454500564715791129565855219640756650117596605386102508658449300822893201108773780957691,630219353301186740113128393350888758563568699519346626684110344712036438137292748998075084962654972882075959033351760705023855795691697939038740670098549247]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 637262012959304883476085740336340266263280209914423644039090470154430083628385116725659121339738481358983065732399465533026179287505481433269309400215661298174490450908407391281938197799085143253486948405510667847437044722141742648015464094302972038716357134218381938710884866863643627249517353087822794200807983916270004417660459460989545247636562203599600587885985754158540291494245067353602385696520093226343190631369889499562864745299304585088389661911170969721696632558238482696488210894284355260617995496103901183178800394365115940152549145920797311846811604381233514623034914517132508292102092988894433194987984480104115763767033343826173833701426706732344407795059316009366978786015535725545920993552297144344661153803297717753299630793588272596726310908409695713299458614074953618709137188895697814774686767290907579894182079729953748236358321774415275159368516859427212792239022529775182146120767045225924620618951779263430978761956924488628938774692579575737962432755981254640412744417218837965692366553889582897853814005425185834145174408428449055905972434841082520398835312238879919494511242972271195106574042636430305886471939760203151726555145220829734216585687655513635390922963970961701537861070395778230946530961266613129615432942064010616843809727944869701539800044813940562085059327533640402263941612905354475117432027963270435760346670982614188724871865710835236333230504957138506482989514392116363629015031920303955064300613219052578872001785050136364526548778411237108429324405877907235778078560722390475676465070418508815123129250909805647214683224576730899321160395430728733946706412197108982153967996070028304167276663282684592664526529590600698239744103856594196487009344282603922801607548461342114597509955621296123446227473143896012544828382310571675927538759844284911700862922533308053630549567029717476814025621949492662729870729128521931443797285484807925603061317831415318831953448926304862720011079094477397773959737761743931685883228909733324208042570715078286698609983376354046522831417942120579127603110397877391591954953079406753834113547893556440799155590571645691920554220353999557146652374361816793143493800832332326683592143180042079494187819964900023665924177921017516816275150152412851741270813764707386858972724555436563026013625637579002444692668956581736582726044138593863986702561018571358902925429282347800008014827858622039892550173914049865100813591245924595815944352162106234445940320991339646948559479066250994677286159457443962245809976715803303548126422809970792940672527947664586346803301405227288425012931909302297649758338107201238479417555897540586569372722500644763239047985065516399675011638485885401863042913963027087726770404414677420614210344239276338154951430662140865769639956670160276755469207352428242696689618453291950488087722752230769344418401079368505408231941177805685711973066473471531488840461783997566176864705131876431916289239571751913678931860291868362113877415934345426635681369449917851285632652406033793651044079811900266347235732638546983355026055250590929833723413203224090680657282302956582965159029431076789435848735489080563653120228394363423743749650648753643575525651172000240917463412785392363312389720288417119576166132625409320303769864743000949296027962205239564220304585372513430813961979814234223132598429082656144988538046170390655684670)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [188907204738792374731852633458182804386222992108122,2858456962545448509973350764949477176126144,95279745227661937755482072173974147944736075316282066328280392532913951055910758938092444932957458334086304681243214255698563947454642891458,119486948860724633830320146480971663923537537469230875967612860153966228572315768022749323280740035346,774433390934510099938369062703653934060406725664165088027543104785889417975991112426474295515356876889939574686745269144711917042933053859670803,20991059103942202244068942957213071750742854726920525817394362778727869313509662878745950820219812331237028385524439085853460,20991059103942202244068942957213071750742854726920525817394362778727869313509662878745950820219762802754976965785995343670037,2562385144524194609871697138331673797698102383657290749193647800137679359559285019376173577012760154651147372013734177558,20991059103942202244068942957213071750742854726920525817394362778727869313509662878745950820219812331237028385528838206106391,2562385144524194609871697138331673797698102383657290749193647800137673372883203102667089132889861750966892322652359338776,2562385144524194609871697138331673797698102383657290749193647800137673372883203102667089132889867795891138300977585695513,11539956782058857383999221756226517820562179168998741654634554376882807850741953974503781658794608460810796499028810785407900744912317210,2562385144524194609871697138331673797698102383657290749193647800137679359559285019377503210735965306071723991214269246235,2562385144524194609871697138331673797698102383657290749193647800137673372883203102667089132889867795891138300977585695516,20991059103942202244068942957213071750743461840595739926247861519376526027180352789505995266085829332782654691687756233550621,2562385144524194609871697138331673797698102383657290749193647800137673371421299964808332483988285018307737913705426430750,6344158332953112577459810704952906036131296750763782716391469735409051459170545242590709916286339788221323349078173351680152885661750800308471180063,774433390661928939601087910211402053161204790901797361566452297199794770624612537405858762864693449934751540192359543541861941647497481475435296,11539956782058857383999221756226517820562179168998741654634554376882673047716604549657481615552824440729266777335344818771562348702444321,2562385144524194609871697138331673797698102383657290749193647800137673372883203102667089132889867795891264403968591244066,1408539682050617684444155464520393668351820761551056687536603570182040975194541106637606226687914380104471529016835289952152822254398375278521123,204451227295550740930925976362314426392117679074478530905281913488956357742450085102294533406462111697600209510149296411239361316,2562385144524194609871697138331673797698102383657290749193647800137673372883203102667089132889861749933856633529045199653,20991059103942202244068942957413328687981043751661344226482849600508326047826466733250823556425252993005680010316925443877670,2562385144524194609871697138331673797698102383657290749193647800137673372883203102666424518891969293030440419122219166503,3339081188213020016631514595580350762536369855960790129229924017612143223361059965022665409821555948252170204198352300840,2991152096371856379651057462059,717515518303448555317310267174328157020163361882324139455368899375,2085285907271750385872164730513491698453036500236633908099967830942501814811015711557589245839933306582768338667185987928624585616183,1952131423417233155663986998417436416703033786530558539916790335951596268194763523250824801434066002253471830999288490958916195298111,4660951425692828050148540654865999044601219493175802416777812736651111927420913535595271603979081581527673817,5255594769605886016100540564092742442009699966868991423832604618798165816202219557200116408461365716452333303788954823643,2562385144524194609871697138331673797698102383657290749193647800137679359559285019377503210735971352029005663060856253405,312758637222158616274326862097651748403188543693677452465790657987569232332222132719406840567642111621396986288171605588889938910,238974214209652683762590799168179026380603840415191581423077963696436662977071262473618277188639019705700522704868216593149176799,171958756179494520783412780705489483782085465922932947496094619883340312403370245128432566819906630807923801797265414145821486049,5013508843535256695008771026900571601004382269229359702252733984202832812654106695973244025618694806540448097297852640246,1515240816373204366270123978413738129331822440858702023639560883130830081863769003716739810907768534916881359565139968199203123962067795004468223]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 89860525907854425525400962944705240425380089157246059268754898079072370094775139805805606927668156099335723589323206546146166482686935812510236367778074687493505075659337575385182184487912288779640039165011230369462591032873862755659195090122973261766987404529983869689787622216940508609586611175503808508119285563854389208278865131682670417181155283363350259000048232585347468086927029902783656854029295407429882904696623558756629161931605062710961651695759474554090465237777474766962241986578684963119981466801372553778810473136296242753893082625875386408014014486847854785101239623266176594776442490152563372595657575246777517580523442783125120686037961844784806426686589335877804640945087548868362622485772500687202843082342315441946110773372924937315396834166855176676454767201057475369964326058749027899856301092666874308289617679824581209903335015231635566254430635774805494287564203012822295589155213131471546146332759194675785712964087742029060752145661298128181527846316747184132567923417845645477970617017087439186168317969170429071218702872215760020517822841353914350626298111914898042426646365400025008980250974083526787518172971646475249960354749717959839604007695092046044340494594605308421119951622932499505879698369980750628537351657446893695955232084862735762792789217489630318766593576395594761663221300326961536868322420950354785079184080093435287626869127022524920700141002288470684143643771443146057541464975342229757041765570571866646734694555161280254243507196917630024952540111385149514264450711946995426690265684653809387733120306295999616111931605272267247151054737793577223662429056461668212995595235551272942384823856997308586440806667738384002403938080557236418352446921916255579851701840686576750413990833352923598854219361343299087897612678407782370479822423908056313364751142862233010087111985593419946263142650521179973659492290198474361900897737950382286140884037956145879553785836526607714166846737563081010691565742686815324918038340921179252467435602459154052741669725887857751287805093721760383216512735433561380596832719802765730316835277083622139939399331672775785715722613480228455197420231067098284847893576877890211048105533491924247454622005727770945083671432829628963940306709959593839941084923953365887015501279469821360291537141993538063908641374465101443936912400628302376772009126084314903613070132769756034574087695859248917514926226623186200382796214604844818602449766304959555301045376634713956619507198862431305677273286171014494814426663499987437533293607911999618525627589145958951907474909524808474907628626346900142012177461129813092043839907934979088586268484506687282549119289638197546856319181951441765328980325784613735942180167363739824918708792602704044472543416172509157528285843338780135245760273957054269002261439851574723653134861047760643133843480422517489393197319054305034603673853927648619786777770083123452220237678212479960219944)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [20991059115024467975873714142419384130074274577516009698847274516599412273498476077409414353505167085141546682491015304162315,182789745310231874840469613307857750163508069600691392033637093280246441030328870556627042516315370515570361922803648660146072592,17263828388151286069660698154839660499765691334623512283347193729908935086389030409735667989059521733057531553091121448503417580113996820,346604702824231659621643776455324729999948361886502546592781327381397487064952756034571205148846604723066524492855432097858432021,9119519460973605974207247861479215816501961773607926717579275089736200999618823383871724342534089011030502422,30506011845625926320829730280680471,16037288040902449441858714229028639409028355364300795371666265526548938617841853610497163230508500926161905404452501036762311801404763171,1408686130870355492080703517537198387272874282158699923013838069898049214129470991353907850772969224660890672079511893737562982951972,20991059103942202721195052711477155206674774522677777934779419577032230760305904802760631320423579163366054796456714540526629,128983095350493317943826121997978807315475684502568,2562385144524194609871697138356119224607061010269668632585409634726824123972091617618780360004615673227034347308610333741,2562385144524194609871697138331673797698102383657290749193647800137673372883203102666424518891975337954686397447445523502,233962301555014424234258105368425573424,238974214209652683762590799168179026380603840415191581423077963696436662977071260646652022099698378723512924260462024405861641291,523346077309974809932678075581507064905178553619819211308718347942433210285231839157844562902042916181462711885999279,19308062300233837327574968758151177056030279947264869901203482557491119227185488217321947130560728732284570582667320236726342913441770681,774433390253065502887537477396173444015589486574736319077699602974184531755175760945846665866120966896030110243414060578888062462146882421501115,4287251065323313642968498795163705875703222711253558979044312117414284605124376596227110165925018621467267760812476968182,19308611290864863646222285597053089184784546884934178342038754762663343270925838427456132195641422656693220414813380095277632282345712914,131377463631072865827706586964202614038760287144352116679458003530449991648441376183690416753417358689053740048474571688278944670370918149403,287712548676637371295317586729168099272837965838193774230456053127525132083743362808134930211308077786730527759853955204077694248,4287251065323313642968499496115935466448101049596608501656358409660616953945054079707303502156644710623792328142376512928,4287251065323313642968498795163705875703222711253558979044312117414284605124376596227110165925018622352873608138291523014,19308611290864863505001796790851906166352708549917567225676924468082062424396436500594757200217411576815475874681153132036539039298465230,2357007537295590259349678520490443887215563053348370040932465859936249994640852543777828559609108425385824077179498525975036723047910,86955782180579431651232757480759370122154465864839954078702648267085237354655936480541462812150346933379422660751446446000339011847153861688691819392511]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 149798576010553225456985526297390642291901394583229647607788309705837335113998470866487200251445840850586523144898246082721264742954038261315478562025417817076284976098690133511559651221839658696034980541973716788197752772991124208478628488297873906412166393409052543117513277368870387693640557788725438609793158263228645345867887591851475072943871322777432250659551826795980800724853241765819004012760978133359081474222013098400034882317923731394248628668040872211066464965247762817662596533114410783348642348830669149560989013738087387286865128179104887919436955257511793035572931119799929818607157271303446518696587486790532178253453155040685343894363930404251068735890936523472506973750015427473293917030641587820502935054543408556847003485647229902360831082006568815224802588587618271712360257700423026347739465522408449808771472354473032372916000804992770638248328902481434601989001470203738688682313455146654487087662080071634086770440418300828001035827520029095277662746963247764245369660900668994923857231003333401090249904023094593075056348474304766687758769521007451444282894090568322913728631897463520747082881957500534721587748181772825853507404969433732148252053130999796411648124241237853893523900329883710649793392624856107700617138568683174039103439503406069497572959554654110933110668158022511558939989365152789346861282084844181730473714007730033151091870854561180575617038123461233203382855663167993318342667642046138150348568514388354047558093617685995678238897858485101756571833928461541511547323799703222330171138268894014570786088537904237377596644486010269389040429828077931057385230833343533826181830878938448127162146985674900768958274846005161903743989583303004271084871371940292487386973547483002204597228601400061197483686977859824837402672197679866623596058372692517867056809952356766588188796335483831957988357425906748837808567177895626891534724383419772088450377257030771113439812347978994247023469909377686793365318720682612892976561370243106551020789595811625112133049186143645227139278587629993506984330847717311721688608742109791158541168113776843953534158845577704602338986704195382049444543686199244159191235242388765389641879472391827476311863526356690596273521064637567785035135446503157605391450549505354006306596282304997906049995767897808923180864432848236322184075804723670370444677998213585417321390605984673505331503402247333781652083564514002474241474556540904331208708474769313787005795787116753482430593015324058428597381262841230564566238939109457548215110291516043218450085576212177532354485148470206710379538775170058475321218356166539120908944622745695319532151174479480362175567548482180971359371052150562605786168386898364702792016196175320685367395316186537126177873891940594427472440311853630220695844871385684066222234795922737594434456330187059148732962976131658589843417)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [63885019202877784415610116648133186633932928908669337317958782707816553989896464416340114308294334855858899496575,20991059121181031444031234837756438589107453394118502761850305227023960342193198257044519016091057112555942713445721846165127,2562385146628635624113740833589856222306836424314820936537058344356422135810436391788205465835870790309802289518086303377,21156353386434583875488558854529154372271335701290877981661033954810853637422579946792758271712211136111380687915636016393874,21156353386434583912173337165405699762122612334753659533171794805959157784038825125242642264064894482036718663049710873456277,20991059103942202244068942957413328687981043751661344226482849600508326047826466733250823556425252993005680010308128545549974,312791155594304672539766346323103134325229858897109687324732158813750889233673158829823420333003396526962850744348314,2582562669242502894328458404279242702088468924827030035347217824225477921570908676005172164968781662880812507660367802011,312791155594315872084196879099329356476882369499991796336717793841140222973595461784101477177219729339204835135827614,312791155337426106947419851836059483671515990961593294744918071149307530291745741175345623747423288879888570693824160,34401264537855543892709534736854691,40729594278142440494719233657876132,20991059115024467975873714963305918175679488087084119294329257883980795807413281002745444094673775329750244404598902079205029,86755041270949381434228653075734859522546206217089006290467980777252848554651738143905057152557809891090102123804731834129214927024615938448751629283025,38182514079275646952891515437842707048641426434507256287382147656715500671422757443094199955557880722095054368544,1073195599497130865784933673779405326636756911752526822280608303041289516667908619014864659028714125502609383751809860658495953179179917196242723,94535326008536247509898409298093870840682034612216013663018524542550284390359484173236268667731415877026806411498352087024092645952325791524,370973870057689524001309265795214777674053955958254773500085974473123816532240338325024355811852739694771031957603520810540183351,15707375245678636131279665972535402543348938414669392076178701141201368283680564586399048269877642076088090044316334583004650861367398349111298976561497471541957489176747290427,16772077008469367518302019310351247867074097081,1073195599497130865784933815024519334159935720728919339356202186641788604558584032805475106152011210876577647159555374356825939213895631231889359,38182514110632894597074251474694056463266433949997750030076167294718007534508065812562046545652987617071966826480,206044863205979618375208078603841941491,2562385144524194609871697138331673797698102383657290749193647800137679359559285019378167824733863809965457566592070168565,15992293159139003992646404623967151468848675511424512791331645076510212330382847001150697740822827926514979038133881585459392167876341751,94535325958626159689721624627007633986045371752437691634766269455423961886309910960975556033006743848436854734428845505895495937082255323131,22554891214652225171886366141820924,2562385146628543877441391307549719325373114690287965002475425225676287107813273809294537262901588282770355616053024894973,1802583365057166528735990624254,4398207114772103617863043987796420607169714391034200897838525059926033969840693699288984180050236676678835384853484122111]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2019148658670140706400988322085278203409937294292373426236992378326008211471662464618501348212844375684486540022156726014326459689369221812252786789308403444353873366732990311573360201918405656892721953850381195336235926626311582702247326668525568183554908853042451532650064569081460663680113547557803011379073255399577053273175420551338014676242984199821542642553660576282920090638581966637201479775052372870855788098726598396187468528538009549200886935012589413518801494282894347137848075301706999233275578690149717200719631711353285730352446379634610374435968872995552025780478870737028877237020282592528565668086738496980081135355628084432881562641515694714111301264547858961431232995921972200957901685190040321172764326066694602295951839765264354599374693743867472360738946775287004515344134161991916005398714318537351536996895617252956667757932373371607854131243698850410676076051339658912458222167902431012197089742314516709203507845624125077339747359767170846478658267898410657650216894678347180316977393595350168810620872658234895732606806747345865853167647223356074776829501218080268594918894815385913760595198919417193758650522839047059159528023237588503126315922434126143337945110954096469448963913610901832325565434079088208327002636051749111579836623131462523231856114724949013804407330767749870391933485521229231607682586261315477514662615390425259023766861968225088183758408247325717022824755729630939106853925488587166384086640499493625437873802027082274095881703287753503074010491858290452062738929753784623668998411805854266646855683190723944880566998395608171340768550445612279719997585800774202035918599572247146003592184153559923411976367113819409186903125906715188558464237826683781310874816486435446639998994870065742738665548119342202192645320366723575636656333261970417048570738540097558277990039824482338850815088685518773965588529722914525513706290472506000506992776071652866750916141061646072630335540061382271662765536204375339720330419590030595167330891799977347958887168403812229446446942802954481310881369307751670974837140986314212187787113826702889685844414296051704082342399677546685828148087157795255956997608607501452457582074557715805318627458071441987254865166844539067298335400198951712703167109962312922621461273047584501098923215285401469739650147327982952454626211588144945568517024616052101098669892791255760447530988115908924913524102158436777231041683788585159324277947979813485375770765717692677273822929534059390880950389471644393968655162479843164560420396050166380497206556349005584316754665491689899105631266433435286103538492642878597870457366767752925057012636043761506618603669689900681054958519255210866918164685817571625233352858544856993305483336083422147004790341717122106716290871432462057918299471049704470888744564261544603484619429335378213100509255177771459261037158197013325896729106679713474089537109719999364540923175086243135181258822687926392186213639001909946927934003924630549464)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2417939932029701533302725246525553666669349358137331367173520174858681148096462592709784708821497595353011760906744859018440929816576,254551502352508592025410733705260217096317932157792224205012774350228806888604522473264086405120786127113701060860975600019550214,2384667895700080273758219923075252931078502029861184618377852452303487292511965387243865804972153744048472717480465432538291932082184,5538217972176168199062319487011431000562488007196732379613255743396653378683920364681209907881833457004266412193239052297,30507051717676777895601103960846346,312791155337426105853660990254808464605115188546200941537326735323397474925914921859613914202102026622752308213166091,312791155337426099837920420479626377890724512986252716860243780961562301033887072043024161310137987912649367592480780,4833217762395335503453110972429,312791155594331550297392123729798147983028972312439641623102022473065361424004157649813458085513509956077403989192718,4605855944779996268819460355363481147272857317493273463323867930958613762974873636684597240038824763202252815,291111202706453290790446409818746883182132488627697187390762963343265656259256101500764210428471870070034953922663179148993867793,291111202706453291542035149707978615747483855649924964391279363539477339166939747831272096357656226169746609314351456170197233682,2562385144524194670351094324034618365967774197428118232778079558279591093074874649077536939896553924117821301927815786515,21352296212315644867225439781937754118981137153352378155615686564556903430954724705208431039800554158362859034979682755438357870083682324,20991059103942202721206255537050871323588650720066812628841085947221272126137984861543168875341026833515840036158364421566485,2384782972571265371700228108231725945912048362137603443308590490796032952192622478753669681972636030562018497302606199447577354678296,35534320707620386388275322238163503169708101545983791596567708346885093264183278675254361589487387539068631656741636268994585,2562385146628543877441390806882940999787577326031032455648613180642364487346409834425643952580378966142953680148434628634,131005322204239607639762415046969353127959108072909384013566284788311280177223361941547061388610267555299378059557932134766593573875263582235,774433390253065519133731800140628540078960721242702738417157464888396981483612057174588743164869916919718875721577704616212188058096098972119069,6344158334069718756235001043872069111563273128268111406300732295488299547342778171968368943834850283730476293842367486684772657447118218384461901857,18418250380649432011517205115318322,20991059103942202354210636960901757502627299409249472447229493387992937654937553676251401197960220770530576022184132708773939,51971345063551898234550769294974206247987582982256908012678911924824488935494365176740924622794694528621547944773367811824682570281699212090082475487288,34401264517302033945717974477582394,51971345063551899370469197187339321402521719294210775382246807011964608401807006844456246328201685145897209969857361298975147183814834440972172680867929,312791155594304672539232304749331427445937205564762154289761939550857065390588882438205730050381543557697089984114793,312791155337426099838154044061679984582545409779801242009815888120137026899356074024315529227171485942309070095626620,2562385144524194609871697138356119224607061004841472683896832226869756798570786653480174361640866805144246729302926799230,19263311451310159244211941330038680245180688712733512157612798861894234229909517320540603171993783122858479319452645137778840072838295949,5821854612511457434897059031715297925024039266929464156561522248392125716290274010105249586766900664140518038338666866522097712134668079688097236752789372252671]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 55638489005310344821459482180389066119372894460818161527463876836116204704956553455402154237972443975308272127429432230493244986284127350920642470731943092053130082242804998109314731396587830670574770659133607129918072316264507833186204877497232276672312407737439220788683650249490417665284245001523386618057669123283831114582112087481525193683575019136163095402424684501612283696599918881323471745999147958710887333281259453817458821846210204889700500213121655222279098293151408749412220288455024726716593003177982532028533320001651813417538352600208017502390200175938542047448799414809278720382905906959096870519858216048802738299962475016283804664312060835707707166751953194395762938004801001093678244560742142087997346761956568161235880232696584917933365128005927148535347774135252399459821276344822456242333911590335213567803970476069983223738476141288641726121889747631770417621677921162479994807882876386293543935555186251022090043720468201518799077510312309872235988133931049821657725768315829649311788955423598429610432416852400339130761248683483137511599663789325907855294516418159019282615405383879448163157705384580075045239511675105466878227473274334228271826931720260664787705520614525867841403072610885876864559604079609866878594982069432508953581780785286203336866280491938967191089009498143039749824282542694468418506077136272986336884665682700065240243078162222130011856577402758092771591689195582157712383275528784587374716428923410001318371630406661093594906311071801242317133050803100349367253295285443715708345646238404030441446784707938748786735262839436613468038741880515067172689307667870110950464332267898134392038759054967217620720177599885710444217356408673968630904970360162116808347036138328198966242490640441263766660761250339815921934083064156009869695775584638916645295984088848035733521487896539566091254084272733331812223674520891748623172450024311793422449634479821772877329826664696181824300477475781216304632791701766577262116356787072772241560869350683914597349547444024106587190879687738206052940846398709646525262271810099939326330053040462098700805687038180209813814611289097561365628831463302480762145317069298094079925001405238747521164958387431857785610347302756774056886722363958593748951749264471396928082631243704431183360709999453292928347484391579118545639822958747291700662916761978693513931632385238621668901126039000676466451577371187494502957990978805498170841889158628182169496314254091482969115710540755423452590725068202984781637751525649255007295871903643088182410318352230417359861642901900312374826288803575981446622655167879700761620261752970150308856179569238370639222843701964809104328514558956194055091974734661661613128791077729908568363095992557387135591200002974801437473340890996291347513707240768862655545507544665746987058790071691188253950854815292920540892726736188441857483983677135682257270422233735421314740429551345740238546980879490)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4660951425692827997180134714568853148557922389802355200198529483677998585989416748635533055665189353628480243,11539956782058857656393913388448720690343720487459840361700785664826302801554192182954322085928487609251360947423631103819912717399077621,2562385144524194609874431402059778433176667774010724319421889754755147965205688162259503130995267790995265820977631703803,7798464258163324783519415025785213738603140339846996790306423918249333422991856134423393655942656615575040764,2562385144524194609874431368684980996912447736587957966890064871011651815453511388213848521206652770184600269938520863508,774433390889066040941233787763586486986549870986328358503174752927217305580810092822159112030667864989782977336743964230104843247077985452405539,2562385146628543877441391073881320489901337625408745726842627505980429781928006077803850358019158217796436700741754794791,2562385146628543877441391073889470623949553678779633867789293884106553543968390243825410879257926912117055396580245484328,2429030610806204966568211457239962178002855975571660235854721301650401167223240254978088230961435923487059833905953694017334991237930,20991059103942202244068942957213071750742854726920525817488743984024293078321408536788519889847408971578086257060656898487083,20991059119950470339102437433417756967444926667071162449705176965935570809944100170191763217781289918119690302241027255284525,774433390253065506949148183398766364197257763582700315250058791456497271227135498670958086832942108292076543290084922232709872051550838258250542,1073195599497130865784933673779405326636756911752827207680248105113393679001443997276019767855695292523445690219553521564527303504263913433838385,2562385144524194609871970678228499421775839494689014153179058586049269312654073062924861909180052383026397160618936349495,29171657008014243623363134937624250631850132475293597815088307150069204807614892207599398772561616996282988627764773816218430,112400067975728982243331602553712634891196251570232528919536442173821569103315657227215220245450703384637986558468374685770368071143981691712,131005322204239607639762411350025064286713490204165871860425818242344911702625563844587965085799488593740791916864332653419355933551372645186,19899295297160973721581843107835366004639869313794379093666841109358338451689312088829016416932097380050519756460684030424868122580333382,5821978654786200008736067357891053837903596735390518661258131057447570925948150283798380722966192145474761138356445480263420272483951308139555202011717890585445,2562385147680929485107841484252936488521807939595263026594796839791761694682718153947170507569046222501810248260794823632,20991059119949718750362545467655115614984733529412677556394580987036126001911089755985592981859614953459167445872311059723242,11539956790859082649242257132089534051362722642218219065696001886476431327003639296799149950103904037711514177053091398311810105012761594,589994906227084971325129245194268882523997334774962898066955613146508472091386735334460908665717305074993253033988769469771069610831304734866111006295307263]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 4924657864940175203913909735062371154752013354065004870030566883601458022830505432212887533013887387524068537299143977619479580328425250739127534392286517408416184577792554226529683339030930039005361138989185366543620868938290182817098041517575702280585305942147675576842778692825189897773092625839877892628797798691997047541731832209235061122608295816147623596007769921109177885649699975874865502471300905262928391554194126764672260660982074989229295243659050292896909709041477655513316119280287105057758411557825920345572160484931063970400857237247966084717634157046229268050503417924593538288021730029435299287641587464318974514268261197337792951390946291212689713429118848112361956810799159041764249797774230463395269556498055403153789740328434795988431244588853478817488286761114377558837295010373757121352811579487640978607913296834741634852243892824828904075743479139574950904436264535815052355706479488816838233874003390851916030255417184495156369971861742222595340437161952704070176951901359953696700527901949706652321813207021368867072579874228488329595258921105121203796981459451206226085690008923375421233606597472744116434717271637284750827630220841347067735503412268309021160418118653159326386172977164598318786669167607162286806323431821198744496117942229001231091459421900892787282478518808631977495709531898642786890479939962379143111609031135552363427422275597924842797763986057167689085407760485962369191045583268861152272586981350685302079522723861132777065248419790375157283488263207367815333100928521039210482524833185459056141079882908047478093077841866446556476410746431847945963040044892066086723401910672101346240555033670340999505560784435007103773727232739897180062373551106631255460480028550080272609482246778500354190874901502956667235204804413126403563144888806224667178976824789861224782527240344118148028340397998659892838748333116393710036433115925023513019013503347171390694310583981600410557825759827310114495651778264217012788552068928132867396987726205843692454672520881978618788018771729115088581808131143286306019711898803025745208254603065832075942570565513498044764396403875424275706031610377199679455264279254253742875230162899331509991539614591474020161707236928243370636426819448047273151993339010330734189726939556331667797473228011421436567589395578469928213761584725374278276017780276391068028490157031976659832981164825174242976964224105172218721012756216049156883236060837168171989390234762937722110293706222046643162333362416120834607847046725387555085428066842766301265149395352785839898541288178746792332033361294902489131071261022510516622096226611153705750011243384680328914030431387441520383458863435108512359437720256762150943053803768611645376623728746291895477081446045893285766362956904802638526778448182191978817626356083906144816127466745487426274370273392702508670988601420196)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [568963797081644042623981758118139894819376674840969598621864333795644291007786985330575368229281289319882]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 459 s18 13312 (Replay.Compact.unpack 459 13312 24679934843974574378375584086055902833901181636361998550114753610173609499952356473988670251640870321882406800131780494966474278448835900022956771468978050116787609975352131904647279956315399943746773343810366607404470366019595069866639647436574189445112913438298136022166460683900606403087254313605547309610497970616318443857971692093086487049860877221203634423627013517709906408975575667837647863851449747769670706768863387380858807633580018601066013976074418936046157568675372181814486487186200039668045653506364677550046753271888956984334776793971832735882855425736701800805197627731596806979163525936802332156979573930034658080320917863710211532714203562660191912537979083470100775653942371927624582062248319096576497905463633093008344694246942899711853991542264813899106235630919324757889412393591882426023399803896605191767172905899650014141680762217046271967962017005731746460828371925380088146940437201099000660848941542928724646347844588995483888052558823608163152797902599804253835413671550804230082470598524105676934694007247097485861043753596257889631819039446100435137921848756147595984094570078232003422245351278394056184967459258409556895322217478593413801158441336014584589097588417526253638418404486064141695131224236682397714718286082038259055396986361273067865049782204440547657382541225453445529416322323355819244447143406005893959202925849512195960279012065986098331252937202898609338979876584431009984464025590123401996904155289898638864682891269732058754558042194696036514157764698426478452349392521690347245187300460788973126080564314291736071391137233322359049714897463404442951313378496294840604573408614706785343182179062692898518340958449791221799089269904031816297930414677955373946344996714723032604941848205814159681511725018376988545921539912744321347096344708503063336566289043524246467489923757543482042297934557464349461096735492854386904876599357953677205608814840969783462379229193617770061503346071658812614734533798627498675607887939508547195519288903543297620662682008748264747597006517671350870787935817151846055809396370860966118149057122843854065767806197878869839269896356404392002029723038521211701847625661840655400757735989868292242542158327016288249863706200916287111951525049412457454184018657005545282336337718610011396500810168123991921911296041318595135031882196594069196879671881359129278424558376169235378250436103260708515068434938027617880491717037915123598311634318465759504857343456587715576664)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699979789313877437334934118572658974264778023593050098712838152 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13770
  rw [show get s19 13770 = 32566525340634699979789313877437334934118572658974264778023593050098712838152 by decide +kernel] at h
  exact h
end Q7.FiveReach.Reuse27
open Wedge Q7.FiveReach CertFive
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertFive.Valid f (CertFive.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertFive.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem coord27 (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699979789313877437334934118572658974264778023593050098712838152)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b36 : f 36 = true)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b96 : f 96 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699979789313877437334934118572658974264778023593050098712838152 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699979789313877437334934118572658974264778023593050098712838152 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=73 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=193 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b32,b36,b39,b48,b49,b56,b60,b61,b63,b65,b72,b76,b77,b84,b86,b96,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  let p : Wedge.Path := fun i => (s i,q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq),adj⟩
  obtain ⟨t,u,h⟩ := projection p g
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
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last,List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [i,j]
  have incl : ([0, 12, 48, 21, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,21] : List Nat) := (show ([0, 12, 48, 21, 60]:List Nat) ⊆ [0,12,48,60,21] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 21, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 21, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 21, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 21, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 21]:List Nat) ⊆ [0, 12, 48, 21, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b8 : total t p u 8 = true := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = false := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j14.mpr trivial)
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j15.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j13.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b72 : total t p u 72 = false := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b96 : total t p u 96 = true := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b32 b36 b39 b48 b49 b56 b60 b61 b63 b65 b72 b76 b77 b84 b86 b96 b112 b113 b125 b127
