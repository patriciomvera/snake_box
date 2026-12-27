import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4342021)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39035280089091)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 40133315338245) (leaf 40133852209157))) (.fork (.fork (leaf 40133852274697) (leaf 44535120011273)) (.fork (leaf 48933166587913) (.fork (leaf 14844413698051) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 25839664226311) (leaf 25840603766799))) (.fork (.fork (leaf 43433863553039) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 18143082831885) (leaf 18143082831881)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44532435656719) (leaf 79716807745551)) (.fork (leaf 44532435656713) (leaf 79716807745545))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 29139004465157)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387633859443150674689409028)) (.fork (leaf 4243733) (leaf 688339998553290462583100424198))) (.fork (.fork (leaf 4276503) (leaf 84114854322197)) (.fork (leaf 84118612484121) (.fork (leaf 698225385127853240133640929290) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 18143888236565))) (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 18144022454287) (.fork (leaf 35736342749201) (leaf 35736342732817)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53330676293649)) (.fork (leaf 713101823203087120943374598160) (leaf 4292897))) (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (leaf 4358439))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 95111849811981))))) (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4292911) (leaf 4358447))) (.fork (.fork (leaf 4374831) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 35737416605713) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (leaf 4210995) (leaf 762625470141591779518863147028)) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533))) (.fork (.fork (leaf 4243765) (leaf 100613300412471)) (.fork (leaf 35738356228151) (.fork (leaf 35737953558581) (leaf 66524279136309)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 69823350956091))) (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4358465)))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4342085) (leaf 47834058006599))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 4211015) (leaf 48933703852101))) (.fork (.fork (leaf 57729796874309) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241))))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4309323)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 69826438225999)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523123217) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (leaf 4211027))) (.fork (.fork (leaf 4391251) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863303177095435342177665044) (leaf 66528305946709))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4391253)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)) (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 66526426882133)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526426882073)) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 51133398278171) (leaf 67626206978075)))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 861672762837928402911926779932) (leaf 861672761804897222335639683100))) (.fork (.fork (leaf 4243805) (leaf 4342109)) (.fork (leaf 69825364451415) (.fork (leaf 69825364418639) (leaf 69825364418591)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 866625126424957557949212508190) (leaf 4391263)) (.fork (leaf 4366867) (leaf 124801482793059))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 881482221023039860632889884708)) (.fork (leaf 4276581) (leaf 4309349))) (.fork (.fork (leaf 4391269) (leaf 57731273482279)) (.fork (leaf 56631493189671) (.fork (leaf 66527500755017) (leaf 66527500738633)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61030211084387) (leaf 67627146567755)) (.fork (leaf 68726792478765) (leaf 68726792429613))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 69826438094895) (.fork (leaf 4334095) (leaf 65428660183123))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 68727597867123)) (.fork (leaf 66528306159669) (leaf 68727597867109))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (.fork (leaf 66528440148023) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4260217) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 137997233119347) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291)))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728959)) (.fork (leaf 69827243663423) (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4473221) (leaf 4505989)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 965653078595662189055595044870) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4571527) (leaf 84122371432583)) (.fork (leaf 92918464454791) (leaf 92919001325703))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110512261243017)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101716168220809) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 980510172086854270676569718796)) (.fork (leaf 4424077) (leaf 4489613))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198828687)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423)) (.fork (leaf 131405532487823) (leaf 4407695)))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 79724190703633) (leaf 88520417943569))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 134704470073493) (leaf 100615985504407))) (.fork (.fork (leaf 100615582834823) (leaf 118209782161559)) (.fork (leaf 118209782210711) (.fork (leaf 101717107744919) (leaf 119311441272983))))) (.fork (.fork (.fork (leaf 135804115935383) (leaf 88520954929301)) (.fork (leaf 84122774184073) (leaf 88520954929289))) (.fork (.fork (leaf 88520954929177) (leaf 84122774085657)) (.fork (leaf 88520954912905) (.fork (leaf 88520954912793) (leaf 119307280490633)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119307280490521) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 123709622067353) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (leaf 120407194820635))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (leaf 105014032031887))) (.fork (.fork (leaf 122606218076303) (leaf 1025081454921766890906921844766)) (.fork (leaf 4456863) (leaf 4522399)))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863938201) (leaf 123705863938193))) (.fork (.fork (leaf 123705863905425) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 101717107876007)) (.fork (leaf 105015642808487) (leaf 128104984289447))) (.fork (.fork (leaf 128104447402121) (leaf 128104447385737)) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 129205167038635))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 97318390292525) (leaf 95119232770093)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4571565)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96218744217647) (leaf 131403384938639)) (.fork (leaf 105015105675311) (leaf 131403384741935))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 101717107974323) (leaf 103915996995733)) (.fork (leaf 134702322573461) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836))))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 4571573) (leaf 105015642841255))) (.fork (.fork (leaf 105015642841239) (leaf 100617327796375)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (leaf 4522423))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 101717107875993) (.fork (leaf 101716973658265) (leaf 105015911276699)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 103916399665325) (leaf 139100906021037))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 105015911309487) (leaf 105015642808479))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4473285))) (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630)) (.fork (leaf 122609976598727) (leaf 4456903))) (.fork (.fork (leaf 4587975) (leaf 128106595131529)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4489675))) (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 112713566560397) (leaf 121510062301381))))) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 123709890896077) (.fork (leaf 4424141) (leaf 4440525)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (leaf 131406606491851))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 4456911))) (.fork (.fork (leaf 4506063) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132506252353743)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 132506252353681) (.fork (leaf 141303419248849) (leaf 120410953392339))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563))) (.fork (.fork (leaf 4473299) (leaf 4538835)) (.fork (leaf 117112149942421) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522453) (leaf 4538837)) (.fork (leaf 4587989) (leaf 1163737994057486516208356474966))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1163737994057491022557568614550)) (.fork (leaf 123710025179351) (leaf 4407767))) (.fork (.fork (leaf 4522455) (leaf 4587991)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509721)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 122610379350171)) (.fork (leaf 121510733373595) (leaf 138003542139035))) (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 139103322218715))))) (.fork (.fork (.fork (leaf 121510733455565) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 139103053652125)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224555229) (leaf 123710025195735)) (.fork (leaf 123710025195727) (leaf 123710025162959))) (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 122610245099727) (.fork (leaf 141302345490641) (leaf 141302345490593))))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 4588001) (leaf 129207851573347)) (.fork (leaf 129207851311203) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 134705544192197)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526567) (leaf 132506789404841)))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 132506789159081)) (.fork (leaf 1208304440598833875863278780520) (leaf 4424169))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 130307900154029)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 1223161534459014884902751813742) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4588015) (leaf 141303419363561)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192074449) (leaf 141303419314385)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 135805995344051)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 133605898215603)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483601589) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 1238015001726190974494014079092))))) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4473333)) (.fork (leaf 4522485) (leaf 135805995245751))) (.fork (.fork (leaf 135805189939383) (leaf 1242968575382764907675556429942)) (.fork (leaf 4407799) (.fork (leaf 4497955) (leaf 139105067229371)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (.fork (leaf 139105066770555) (leaf 141304224768245)) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (leaf 4522493))) (.fork (.fork (leaf 4555261) (leaf 4588029)) (.fork (leaf 4432411) (.fork (leaf 141304224686305) (leaf 1089541)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 2007157)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 84122370514961) (leaf 137998441078801))) (.fork (.fork (leaf 117108256710681) (leaf 137998977949721)) (.fork (leaf 138000454344751) (.fork (leaf 138000991215671) (leaf 138003004481621))))) (.fork (.fork (.fork (leaf 138003138699351) (leaf 9664815120)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 1138755)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825564750)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 41 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩,⟨(jointC h 4 0 37 0 (by decide)),⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 9866182672) (leaf 10939924496)) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 11678146606)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 13691412556)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 1335363)) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (.fork (leaf 13825761358) (leaf 14362632278)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16644333688)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 117659421818926) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (leaf 16643981379)) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 131955086458956) (leaf 136353133035596)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138552156323916) (leaf 117661569302606)) (.fork (leaf 131955220676686) (leaf 136353267253326))) (.fork (.fork (leaf 138552290541646) (leaf 131955623329876)) (.fork (leaf 138552693194836) (leaf 131955757547606)))) (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2629643) (leaf 2629771)))))) :=
  ⟨⟨⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3285131) (leaf 3350667))) (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3776523) (leaf 3776651))))) (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 4169867) (leaf 21543125008))) (.fork (.fork (leaf 23019520016) (leaf 25301221392)) (.fork (leaf 25703874576) (.fork (leaf 27448705040) (leaf 28522446864)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 62 0 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 29461970960) (leaf 30938365968))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 34159591440) (.fork (leaf 2629779) (leaf 3088531))))) (.fork (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3842195) (leaf 4071571)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2629667)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩,⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 3088547))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481763) (.fork (leaf 3514531) (leaf 3530915))))) (.fork (.fork (.fork (leaf 3580067) (leaf 3776547)) (.fork (leaf 3776675) (leaf 3940515))) (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 21543370798) (leaf 22080241710)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 28522692654) (leaf 30938611758))) (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 34159837230) (leaf 18322194484)))) (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 22482944052) (leaf 25301516340))) (.fork (.fork (leaf 25569951796) (leaf 25704169524)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 28522741812)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938660916) (leaf 32280838196)) (.fork (leaf 33354580020) (leaf 34159886388))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235))))) (.fork (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 2793539) (leaf 2809923))) (.fork (.fork (leaf 3088451) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350595) (leaf 3350723)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 0 11 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (leaf 3530947))) (.fork (.fork (leaf 3579971) (leaf 3580099)) (.fork (leaf 3596355) (.fork (leaf 3776579) (leaf 3776707))))) (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 4169795) (leaf 4169923)) (.fork (leaf 18322391116) (.fork (leaf 20335657036) (leaf 20738310220)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 25 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 0 26 1 (by decide)),⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 22483140684)) (.fork (leaf 25301712972) (leaf 25704366156))) (.fork (.fork (leaf 26912325708) (leaf 27449196620)) (.fork (leaf 28522938444) (.fork (leaf 28791373900) (leaf 28925591628))))) (.fork (.fork (.fork (leaf 29328244812) (leaf 29462462540)) (.fork (leaf 31609946188) (leaf 32281034828))) (.fork (.fork (leaf 33354776652) (leaf 34160083020)) (.fork (leaf 18322407502) (.fork (leaf 20335673422) (leaf 21543632974)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 38 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩,⟨(endpointC h 37 0 19 1 (by decide)),⟨(endpointC h 37 0 21 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩,⟨(endpointC h 37 0 42 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080503886) (leaf 25301729358)) (.fork (leaf 26912342094) (leaf 27449213006))) (.fork (.fork (leaf 28522954830) (leaf 28925608014)) (.fork (leaf 29328261198) (.fork (leaf 29462478926) (leaf 30938873934))))) (.fork (.fork (.fork (leaf 33354793038) (leaf 34160099406)) (.fork (leaf 18322456660) (leaf 21543682132))) (.fork (.fork (leaf 22080553044) (leaf 26912391252)) (.fork (leaf 30938923092) (.fork (leaf 18322473046) (leaf 21543698518)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩,⟨(endpointC h 38 0 25 1 (by decide)),⟨(endpointC h 38 0 26 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080569430) (leaf 30938939478)) (.fork (leaf 18322686064) (leaf 20335951984))) (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22483435632) (.fork (leaf 25302007920) (leaf 26912620656))))) (.fork (.fork (.fork (leaf 27449491568) (leaf 27852144752)) (.fork (leaf 28523233392) (leaf 28925886576))) (.fork (.fork (leaf 29328539760) (leaf 29462757488)) (.fork (leaf 30939152496) (.fork (leaf 31073370224) (leaf 31476023408)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩,⟨(endpointC h 55 0 38 0 (by decide)),⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 14 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31610241136) (leaf 32281329776)) (.fork (leaf 33355071600) (leaf 34160377968))) (.fork (.fork (leaf 18322751608) (leaf 20336017528)) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 22483501176))))) (.fork (.fork (.fork (leaf 26912686200) (leaf 28523298936)) (.fork (leaf 30939218040) (leaf 32281395320))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 17517478012) (.fork (leaf 18322784380) (leaf 20336050300)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 1 0 (by decide)),⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 22080880764) (leaf 22483533948))) (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 27852243068))))) (.fork (.fork (.fork (leaf 28523331708) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 29462855804))) (.fork (.fork (leaf 30939250812) (leaf 31073468540)) (.fork (leaf 31610339452) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩,⟨(endpointC h 61 0 42 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4342021)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39035280089091)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 40133315338245) (leaf 40133852209157))) (.fork (.fork (leaf 40133852274697) (leaf 44535120011273)) (.fork (leaf 48933166587913) (.fork (leaf 14844413698051) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 25839664226311) (leaf 25840603766799))) (.fork (.fork (leaf 43433863553039) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 18143082831885) (leaf 18143082831881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44532435656719) (leaf 79716807745551)) (.fork (leaf 44532435656713) (leaf 79716807745545))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 29139004465157)))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387633859443150674689409028)) (.fork (leaf 4243733) (leaf 688339998553290462583100424198))) (.fork (.fork (leaf 4276503) (leaf 84114854322197)) (.fork (leaf 84118612484121) (.fork (leaf 698225385127853240133640929290) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 18143888236565))) (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 18144022454287) (.fork (leaf 35736342749201) (leaf 35736342732817)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53330676293649)) (.fork (leaf 713101823203087120943374598160) (leaf 4292897))) (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (leaf 4358439))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))))) (.fork (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 95111849811981))))) (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4292911) (leaf 4358447))) (.fork (.fork (leaf 4374831) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 35737416605713) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (leaf 4210995) (leaf 762625470141591779518863147028)) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533))) (.fork (.fork (leaf 4243765) (leaf 100613300412471)) (.fork (leaf 35738356228151) (.fork (leaf 35737953558581) (leaf 66524279136309)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 69823350956091))) (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4358465)))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))))) (.fork (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4342085) (leaf 47834058006599))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 4211015) (leaf 48933703852101))) (.fork (.fork (leaf 57729796874309) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241))))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4309323)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 69826438225999)))))) (.fork (.fork (.fork (.fork (leaf 44535523123217) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (leaf 4211027))) (.fork (.fork (leaf 4391251) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863303177095435342177665044) (leaf 66528305946709))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4391253)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)) (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 66526426882133)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526426882073)) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 51133398278171) (leaf 67626206978075)))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 861672762837928402911926779932) (leaf 861672761804897222335639683100))) (.fork (.fork (leaf 4243805) (leaf 4342109)) (.fork (leaf 69825364451415) (.fork (leaf 69825364418639) (leaf 69825364418591)))))) (.fork (.fork (.fork (.fork (leaf 866625126424957557949212508190) (leaf 4391263)) (.fork (leaf 4366867) (leaf 124801482793059))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 881482221023039860632889884708)) (.fork (leaf 4276581) (leaf 4309349))) (.fork (.fork (leaf 4391269) (leaf 57731273482279)) (.fork (leaf 56631493189671) (.fork (leaf 66527500755017) (leaf 66527500738633))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61030211084387) (leaf 67627146567755)) (.fork (leaf 68726792478765) (leaf 68726792429613))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 69826438094895) (.fork (leaf 4334095) (leaf 65428660183123))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 68727597867123)) (.fork (leaf 66528306159669) (leaf 68727597867109))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (.fork (leaf 66528440148023) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4260217) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 137997233119347) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291)))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728959)) (.fork (leaf 69827243663423) (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4473221) (leaf 4505989))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 965653078595662189055595044870) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4571527) (leaf 84122371432583)) (.fork (leaf 92918464454791) (leaf 92919001325703))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110512261243017)))))) (.fork (.fork (.fork (.fork (leaf 101716168220809) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 980510172086854270676569718796)) (.fork (leaf 4424077) (leaf 4489613))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198828687)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423)) (.fork (leaf 131405532487823) (leaf 4407695)))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 79724190703633) (leaf 88520417943569))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))))) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 134704470073493) (leaf 100615985504407))) (.fork (.fork (leaf 100615582834823) (leaf 118209782161559)) (.fork (leaf 118209782210711) (.fork (leaf 101717107744919) (leaf 119311441272983))))) (.fork (.fork (.fork (leaf 135804115935383) (leaf 88520954929301)) (.fork (leaf 84122774184073) (leaf 88520954929289))) (.fork (.fork (leaf 88520954929177) (leaf 84122774085657)) (.fork (leaf 88520954912905) (.fork (leaf 88520954912793) (leaf 119307280490633)))))) (.fork (.fork (.fork (.fork (leaf 119307280490521) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 123709622067353) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (leaf 120407194820635))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (leaf 105014032031887))) (.fork (.fork (leaf 122606218076303) (leaf 1025081454921766890906921844766)) (.fork (leaf 4456863) (leaf 4522399)))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863938201) (leaf 123705863938193))) (.fork (.fork (leaf 123705863905425) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 101717107876007)) (.fork (leaf 105015642808487) (leaf 128104984289447))) (.fork (.fork (leaf 128104447402121) (leaf 128104447385737)) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 129205167038635))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 97318390292525) (leaf 95119232770093)))))) (.fork (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4571565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96218744217647) (leaf 131403384938639)) (.fork (leaf 105015105675311) (leaf 131403384741935))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241)))))) (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 101717107974323) (leaf 103915996995733)) (.fork (leaf 134702322573461) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836))))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 4571573) (leaf 105015642841255))) (.fork (.fork (leaf 105015642841239) (leaf 100617327796375)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (leaf 4522423))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 101717107875993) (.fork (leaf 101716973658265) (leaf 105015911276699)))))) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 103916399665325) (leaf 139100906021037))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 105015911309487) (leaf 105015642808479))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4473285))) (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630)) (.fork (leaf 122609976598727) (leaf 4456903))) (.fork (.fork (leaf 4587975) (leaf 128106595131529)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))))) (.fork (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4489675))) (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 112713566560397) (leaf 121510062301381))))) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 123709890896077) (.fork (leaf 4424141) (leaf 4440525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (leaf 131406606491851))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 4456911))) (.fork (.fork (leaf 4506063) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132506252353743)))))) (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 132506252353681) (.fork (leaf 141303419248849) (leaf 120410953392339))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563))) (.fork (.fork (leaf 4473299) (leaf 4538835)) (.fork (leaf 117112149942421) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522453) (leaf 4538837)) (.fork (leaf 4587989) (leaf 1163737994057486516208356474966))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1163737994057491022557568614550)) (.fork (leaf 123710025179351) (leaf 4407767))) (.fork (.fork (leaf 4522455) (leaf 4587991)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509721)))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 122610379350171)) (.fork (leaf 121510733373595) (leaf 138003542139035))) (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 139103322218715))))) (.fork (.fork (.fork (leaf 121510733455565) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 139103053652125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224555229) (leaf 123710025195735)) (.fork (leaf 123710025195727) (leaf 123710025162959))) (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 122610245099727) (.fork (leaf 141302345490641) (leaf 141302345490593))))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))))) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 4588001) (leaf 129207851573347)) (.fork (leaf 129207851311203) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 134705544192197))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526567) (leaf 132506789404841)))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 132506789159081)) (.fork (leaf 1208304440598833875863278780520) (leaf 4424169))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 130307900154029)))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 1223161534459014884902751813742) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4588015) (leaf 141303419363561))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192074449) (leaf 141303419314385)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 135805995344051)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 133605898215603)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483601589) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 1238015001726190974494014079092))))) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4473333)) (.fork (leaf 4522485) (leaf 135805995245751))) (.fork (.fork (leaf 135805189939383) (leaf 1242968575382764907675556429942)) (.fork (leaf 4407799) (.fork (leaf 4497955) (leaf 139105067229371)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (.fork (leaf 139105066770555) (leaf 141304224768245)) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (leaf 4522493))) (.fork (.fork (leaf 4555261) (leaf 4588029)) (.fork (leaf 4432411) (.fork (leaf 141304224686305) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 84122370514961) (leaf 137998441078801))) (.fork (.fork (leaf 117108256710681) (leaf 137998977949721)) (.fork (leaf 138000454344751) (.fork (leaf 138000991215671) (leaf 138003004481621))))) (.fork (.fork (.fork (leaf 138003138699351) (leaf 9664815120)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 1138755)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825564750)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 9866182672) (leaf 10939924496)) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 11678146606)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 13691412556)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 1335363)) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (.fork (leaf 13825761358) (leaf 14362632278)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16644333688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 117659421818926) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196)))))) (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (leaf 16643981379)) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 131955086458956) (leaf 136353133035596)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138552156323916) (leaf 117661569302606)) (.fork (leaf 131955220676686) (leaf 136353267253326))) (.fork (.fork (leaf 138552290541646) (leaf 131955623329876)) (.fork (leaf 138552693194836) (leaf 131955757547606)))) (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2629643) (leaf 2629771)))))) (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3285131) (leaf 3350667))) (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3776523) (leaf 3776651))))) (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 4169867) (leaf 21543125008))) (.fork (.fork (leaf 23019520016) (leaf 25301221392)) (.fork (leaf 25703874576) (.fork (leaf 27448705040) (leaf 28522446864))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 29461970960) (leaf 30938365968))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 34159591440) (.fork (leaf 2629779) (leaf 3088531))))) (.fork (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3842195) (leaf 4071571)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2629667)))))) (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 3088547))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481763) (.fork (leaf 3514531) (leaf 3530915))))) (.fork (.fork (.fork (leaf 3580067) (leaf 3776547)) (.fork (leaf 3776675) (leaf 3940515))) (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 21543370798) (leaf 22080241710))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 28522692654) (leaf 30938611758))) (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 34159837230) (leaf 18322194484)))) (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 22482944052) (leaf 25301516340))) (.fork (.fork (leaf 25569951796) (leaf 25704169524)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 28522741812)))))) (.fork (.fork (.fork (.fork (leaf 30938660916) (leaf 32280838196)) (.fork (leaf 33354580020) (leaf 34159886388))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235))))) (.fork (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 2793539) (leaf 2809923))) (.fork (.fork (leaf 3088451) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350595) (leaf 3350723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (leaf 3530947))) (.fork (.fork (leaf 3579971) (leaf 3580099)) (.fork (leaf 3596355) (.fork (leaf 3776579) (leaf 3776707))))) (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 4169795) (leaf 4169923)) (.fork (leaf 18322391116) (.fork (leaf 20335657036) (leaf 20738310220)))))) (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 22483140684)) (.fork (leaf 25301712972) (leaf 25704366156))) (.fork (.fork (leaf 26912325708) (leaf 27449196620)) (.fork (leaf 28522938444) (.fork (leaf 28791373900) (leaf 28925591628))))) (.fork (.fork (.fork (leaf 29328244812) (leaf 29462462540)) (.fork (leaf 31609946188) (leaf 32281034828))) (.fork (.fork (leaf 33354776652) (leaf 34160083020)) (.fork (leaf 18322407502) (.fork (leaf 20335673422) (leaf 21543632974)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22080503886) (leaf 25301729358)) (.fork (leaf 26912342094) (leaf 27449213006))) (.fork (.fork (leaf 28522954830) (leaf 28925608014)) (.fork (leaf 29328261198) (.fork (leaf 29462478926) (leaf 30938873934))))) (.fork (.fork (.fork (leaf 33354793038) (leaf 34160099406)) (.fork (leaf 18322456660) (leaf 21543682132))) (.fork (.fork (leaf 22080553044) (leaf 26912391252)) (.fork (leaf 30938923092) (.fork (leaf 18322473046) (leaf 21543698518)))))) (.fork (.fork (.fork (.fork (leaf 22080569430) (leaf 30938939478)) (.fork (leaf 18322686064) (leaf 20335951984))) (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22483435632) (.fork (leaf 25302007920) (leaf 26912620656))))) (.fork (.fork (.fork (leaf 27449491568) (leaf 27852144752)) (.fork (leaf 28523233392) (leaf 28925886576))) (.fork (.fork (leaf 29328539760) (leaf 29462757488)) (.fork (leaf 30939152496) (.fork (leaf 31073370224) (leaf 31476023408))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31610241136) (leaf 32281329776)) (.fork (leaf 33355071600) (leaf 34160377968))) (.fork (.fork (leaf 18322751608) (leaf 20336017528)) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 22483501176))))) (.fork (.fork (.fork (leaf 26912686200) (leaf 28523298936)) (.fork (leaf 30939218040) (leaf 32281395320))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 17517478012) (.fork (leaf 18322784380) (leaf 20336050300)))))) (.fork (.fork (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 22080880764) (leaf 22483533948))) (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 27852243068))))) (.fork (.fork (.fork (leaf 28523331708) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 29462855804))) (.fork (.fork (leaf 30939250812) (leaf 31073468540)) (.fork (leaf 31610339452) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290167876593017188353740800,43893531317140859200334999466348546,513829190448619188720340997,249914984625695158228834904699001540624,200727545178449032575217684647669960727,43567507215594198805125342282715165,42512821916204311943080085215842334,180786690887057399296261342489443831840,24502874215652749248897149037776929,180786690887057399296261375476134842404,4536095224758256227553485590565,4496476306026850073976747790378,40161567950068951842328705229721647,38944762046103104174287087970193469,4753999269073820604872522731586,271180037251692689122361962511932854339,140940972100,145237708869,281815159004971260743622292214492958793,337644682622678749505226878858565652556,42269670743487100654289191162679374,146314006609,139865002066,133428187225,3347527697054309484932488564826,304676315621011081083162715,146311647326,281811264772426257750606996552715341920,1287211731688800043706501192404475069912759643485245540,249914984625695158228834869514629451878,26854801702185222375792807223038056,304675872088281061843701865,8028965252845045479524341615520331845220307052,212692057929625910616795628322530791556,329668097554835392535778668967513034885,2206991148294064896001969964121238533673771585601999573130,39674790119581311752153971198857493,3169281252668872079474821173602,25962752021863400093065534578921829,25962752094399687139706233443357030,34401264525765547754731697400451433,43162096766047774152942870219264364,24990355211791360284353322327609709,751328401830199965595201289394025873053751355124289902,43242750948432238402841872903016816,271180037251692689122488069898568995186,30830530399284353119650688324735347,41216362200273177273388948142854518,13684689664278273763333473606303125306581943506515855203384992813228392584941233118025351722963319,12883694525807932304575976416547020595711572497460109428217038036933632629168208631850798587056504,127415732803257157060050288166304662380908839002369525346046013562470636249705346760031848049847570809,127415732803257157060050286357053268047843285509072884585297453355127125849071533643507097926204920186,30507200271690417996945696361288060,4753999269073712500876392763773,2532120712082067180091994534204692019084604606370929413779716951359444162119586720228368508391847166750936881398434500991,265862395022569459364472591800288678273,265862475835286759219624245176182509955,32454242362093741088905258800255366,4575694797429831507103958143369,38944454997077333360948870497735052,25962752089563983969351706162401679,271180767438245461506337321580575330705,289791500535351403257753963260164870548,37731538893015193642556585881183744708583384575019824698264446012594067317195142697043833436547676485167151845782,271179956122054274810828167504234025368,40242836246231324739646833957540249,148459852186,37321971159045143031472553543995804,4605900739127826821584534627069706846826012808615036692762631303074473633992220011081411726727160832950800798,2504627776457083889428273678758212391047586,289791500822561956476607493682885169571,149533594020,34887794776707811614253449079099814,25962752089563983807211123655053736,1481023850744702943302068360190755915174313,7405832655303098032860190200639126858159774909499028279722,4952060006904763897976056320427,41657524977320113908159717963498964063937754141104,3961659608259324773984574607795,42594189297145527381072347183255989,281815565128544398711162796566763540919,35374632025900666463176820036080057,4575714140242945341170752360890,329669314529129430118844100839923421628,18590784887409113930975175037718792651915673643131791047919289832833625958988357601443400413090237,44542568424457712653901311507501503,200727545010123037155373195676716569024,212692057483963869696491781488079016385,41945152189828673927506035142103490,27099339509208760423651869536489924,38133366589275718217158620500136390,2552298234094689201127682877982278579521004411179437407549433198078443558457098398632986738119586535587021430559048208839,2693952182760441666778899550666,3268289863133308068728265839051,329668097554835392831448998308226798029,34400779250852148744550678072136143,200727545010068633427437175704557556177,18323786507919000170675797324447598637590335577837209451675909631855848493265777532690530152223187,305741993383089884747231710163694391765,305741587804222453912633502745214980567,2911758290802529200292499755481,2373977959347879584934389398718513078211036,3941850149484205748954369036765,4476666848432088471460024291806,289791501119667565905134825842042081759,249914984625695158819220811252664898017,1644360053834689409746400777396955475513826,24502874109260193320881697697501668,5031294213457524220588436394469,17956663736120093928123517018642229535787352551229160743279076028872832036502514218071275896836582,4605900739948279540300476471674170838814490721584253181021294766436977039067468096964295249943674328022520298,265862475865002157194043504385235358190,249914984625692740376979467476850610671,2373971972710146969380657711216042335408624,24503517952928574582014416839184881,38944454997077333451023074685096434,380176407275923842260080016913644009504578146004177395,180786690877146625427060612515202601460,25962752089563983933327306921513462,37731538854931876446321106455301345131260630410072394891248748468508434650793832130126416639474717511960362422778,289791419692923541869961864077247123964,281815158995077412869076046160164295165,32453915510862602248077773164024319]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5282387795865472555422320737552348039677339021601183454604640453036984006637875297088663143322867767521083531467135933011274640294572724563255847573926352717199641388144167165765153376797800980384160729745897817795949205131968957020698990508368364628388152791465186282277425006900865203998123558267268674037945129956660343030901499081972400807188542994904148439726792312822540435231498886328506625570577479691521764821680569854294457836171534602292866433371314089190503281895993905243312120998770104655650207644336739958531971240997136438570869513608138943626294280566041772478708718978705781531296055815837380681205337704753610887325499073943328434047348722446305626986981304318044702198446965897565011800524141121514493434524603476983005677380837399081994113703523058318442619806007085303837576617782608338079764150307227298408390766218453528979752164763754735194993880756923162861007926053269218475695819738735412953231841611805478805926904175164582216247399559003530981619035537624038133016423112460986333334689594953443305646870199652799550349065369323477177975945414886297364645873076608704469025966505552483423370456632915667940006877916312459038533491561046286024137634306213798278902542544856923072595288447076092326722618822144029614304834952405038565964362396122283173716378167252729463870914927445395140177523346721140274996000064396583624898346501263655837272742978254357520447478360961242850769460178119749614108510863426941196931166458221071055896582917873715118130345483158939044536080849090824543812903548250405048025576462207139577395240441072765707079165422056756163114262185021513402381620325989797232676128067067028332234185494320194138586358047843266893188236216590690084230240715475114930031628005627354301591936518270112018347495064624290129224645923846134593010188693473458531349769424306957379314412152004662017218092096103352492664704806641344798436568467910075043775271768159746108545436504816712174763660641229105343438062598138133029578992452282957058545224672700775837586364007202075752768764900554728877656577892729456640779001978422428610588929889678749446441351363125833350620655271277947124965667742796503698658490747568451492203679820858260573960572198928602841262454806388752822722949634364553083840200961323703944133058305050147132883447393857099402361603255207979934849190263654523705885735062574338388594724228871584064694277829610252215008629950524858275559001566810925308329252425794499274316534723110776389682142030750209039515611628959534581091055986282825547006640968339599758829685752102050337385286398391913059238075958668198725217298717033176905225171404806715671758543396037918373922610803198290035656708649741846828340355913499894860360883456746731721654652113641985921735912549517537090698519930384324505864166341658691308933564938144834553727607339611936489162692652402708710987502716827437716183156155185161867777445936584781536004741200601116305338325793136897744723377308050165627948260096465170377892537215082700148095218927208167759441902772696850463942782788311801766974873542004864234105364944961901390182407564497819724695942316332509227880317245011383774177672212345285288073942328382734321306765457425615592753776336270896761253417753494712578769609272608505114313657530450862357264161390107435715040261272993627049476541140755188953619525615053768901403722224352733075803203353272110170436699647568956217441680677258461262775539587746685778384331279710215263837453870283808058646094)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25962752096817538833002882751959554,44461062357962256359289765327409678,18290411710482736128497739160231222053694025132847387738583301280095053868655739304012363722920463,18423910900227793008647428016866819060856694165494678536704991380583942601517029338388798853354000,44461359499843887198057040104985107,45110475893359959425771834543510037,45434994447018386152554990564086294,138791064087,138792374808,138791195161,138790801946,138791850523,138792243740,138793685533,41944676733798531495709248820711966,139867361823,139863953953,139866051106,139866313251,42269195287456958222492404841288228,145239020069,145236660775,145237971496,145238626857,145238757930,145239806507,145240068652,18056788128428886410376419611176404623264997512542627855432529430878071027543197463937659891356205,18056788128428886588235783661118927291159354325714628841870343604239498586148481743853602244661806,146312172079,146312368688,146312434225,18190287318173943290526108467812001630427666545189918653554219531366959760404487498314095021789746,44217970584600067152969673089552947,140937761332,140939399733,142013141560,42918232394773811676058716882440762,143086883387,143085048380,143086752318,143087538751,43242988661935772078342186262139456,144159773249,144158790210,144160363075,147384472132,147385389637,147384996422,147385913927,147387486792,147386372682,148457951819,148461097548,148458738253,148459983438,148459917903,18457285697664057050825486181083195644753004610484500249797599732344737226127067567066965282656849,44867086978116139380684467528077906,149531955795,149531693652,149534315093,149533921878,149533397592,149533856345,150606615130,150605435483,150606221916,18724284077154170811124863894354389659078342675779081846040979933322514691849647635819835543523936,18724284077154170988984227944296912326972699488951082832478794106683942250454931915735777896829537,42269848960903835281478738002481762,43243404621879115461828206064210531,167493437809288859307717168816780907108,43487744333112172858460556668047973,42595318310551499359806877611463270,42919836864209926086590033632039527,44542112777886345611356556604084840,44866631331544772338139712624661097,45191149885203199064922868645237354,45515668438861625791706024665813611,43893095480028267547037878207058540,45515688248320401180953658309939821,44461220852975272587126889360790126,44785759216092179555256897719177839,44136722108775326101690585678025328,159525372155780258743670604733745140337,167500740130489753981093447098648433266,43812342201985809133755960339599987,44461379309302662587322272380752500,45110416416619516040888584421905014,45516064608692549449367529447625335,156865455810931268328535888691189912184,45435014256477161523720047385776761,37191878787283050467962,25963197756440607443559670334100091,37159692081219635016118158491751036,127415732803257157181518972405225348619248692808951753666429363259624963248292695748912301747966579325,37322020676646271670718814619046527,32291636424574613711617968346075776,3169281252668908119266956415617,3169281252668872081673844429442,2852329912262680086762054226563,2733434475017242671953838477956,4952064843050818288247934423685,3763492480381300689683561190022,3466348180898894755140371157639,4753961791930654664802058637961,4753999269073784576075503768202,3941850147122770305940413682316,3307908780684068547398021354125,3248480404358026903089242706575,3248480404358026903088705835664,2753243933792595895187973280401,3347527697054273456135469601427,4971874301531059630702225724052,5031297842006212819711761978005,3446541139975180761164048896662,4575714142308998702820923478679,4753999269073820613670764810905,4753999269073820613670763238042,4575714142308998702820921643675,4575714142308998702819847901852,4753999269073820613668615754398,4892646137688395506226247963295,4833217762395335503453115126432,4892646137836059539611008307873,3169281252668908119269104423587,3307908780684086572792722690725,3248480404358026903089244672678,3248461060364195340917863092903,3248480403177309174984658391720,3248480404357900795702069695145,4496476307207441694694159094442,305740695368295163999969028906449015467,25962752094399687139712835882324652,3307929330356966659838521578157,41216391921713714539212265485669038,34401264525766285732600836907078319,4605900739948346342864252445795242093223926113930307946783567696993417571460532897920346871923563365741630128,4605900739127426324013806940344402481843338673104540391986164888576269779935235696447364923856599460803449521,265862475865004575045682733644121641651,3169357424292756897250105365174,249914984625695158228618696735200088760,249914984625695158819220811252663849658,26611551472501989533895802172478139,26611551472501989515868194491077308,12163153798247474408329677292126417546444008922723361493694,35374939035030261663501614721929920,38944771949623418457329287430148802,2341300877963929563555027906908830953804483,353584789282056866021444330250694628037,285803330275256584802972368094839116487,30994037638148929828591904504091336,81323718495510382807979658201813563272342577689732668798356363571859351537949326980252955455533980171269800465100,265862395022569459364706811967606887119,249914984625687902164655577960015368912,305740289611161948329642283204863234770,309096766464787595370644199426448207732142046451693491076725952020988632979390221333447546267238694224493270107689685,305740289611161949215212099532488086231,38944762012251852933385782236811995,38944762046103104066194100110496478,38944762012252443301271329315492576,2308601204166914234778217746422488242590433,26611719851690145441419647567270626,37731538854931329633639910204754130104104928904029726736473232805072544617962946456378268380333170843294374433507,18290419860120007520812587381567501348652462547128662802900868832466115646706914321396861905408740,329669314529127012119054462652943700710,329669314529127012119036443856387707623,25962752094399687247816819930993384,25962752094399687247816819124769513,2341268975356205881830385713793776831861482,25962752094407951443202838046872299,3961659608259324773984574411500,249914984625687902164637563561505886957,253903155390880393487528392235268412142,212686865177201814554580206593533055727,25962752094399687139712835882324721,281815159004980933183323050757386932979,18724284077154170811124863894354389659078342696732631043461587056914975553860180015110555471975157,1227449298895692608395314149589068243084825550432283466799832733045528725439681522729260731891017340687094,265862475865002155865607695309296112375,305742967057593103798700479629672977146,37159860451945310204367207345001212,18423910900227793030896697370096323668451142736629188377777513644233140623914117413663678561260286,281815159004974888111430989679873495807,32453905642403350847595833979310848,4728248039213607473803321072649480717419746049,3114405128404368115794575498863585692045426701708126655236,1644360053834124851057981014944960557257477,269408099156990343750078204944663368059641247310123782,7405832655303098032860191661111268814701209764465127920391,4575714142308980684023291908873,353595011675925481313622101479824364298,168821191800840131848027118312841203506587338117902,285803329839493228493781202322612228879,249914984625692740377231704246262076177,212690516020829156466243086382749717266,5467043063247482092334091997971,249914984625687904230690914215485149972,41216391921713714629284258033079061,41216391921714895220887385137386263,212690516020836418285482280756957942552,329669314529129426429441249515931177754,180786690877146625427060645501893612315,40242836246231619401088478442165022,3248480403915305045320213467936,329669314529122175530854708355058373410,348928272010818129802198241841128772388,38944762012251852897356984680977189,200727545010089187232423986059018801959,341258444614200919313745958197302217302307576102359849,329669314529127008725411999445253886762,329669314647975300667699457731209990955,11330096293040006539402480719477573655202960173,38944762012252443247225932884710190,3248480404358008888690196353840,88431287059663199562113333663126607758584455467825,53010561911938953012105625353004450666181681818992388967382761151598596918,319035490404372015524014714357975716663,37731538854935157756325468404588073660355909270566232670360287924783713451044643836742886358088030690948513272633,19148842992262549350840910433325883,2236790345204956075521947915581982255565226510966590030918711327323294006251348090113202852669,311059148814575586827084950650304992063,26611551472501694385977413647635265,18057399240715152988429452360954129264764139134813054499502981727246048067065951465141755486409538,4605900741588784386454495692787958938006404647875824732647210913284467608960406642487216309626865566520447811,18056788128428886410376419611176404623264997533496177052853136554470531889553729843228379819807557,19148843016445345784024781799428936,271177440806128794813758718816857887561,26449272401930184010181749831209802,289791500574969112473386983034631885644,159521477319078196647846131822777865039,289791500535351403996074101564446774097,18290411710482736128502262288744021248472678109924236873817767375915811107022562839139569982772051,180791640716103037802978328794078909269,615378959296248039395660632,2047303554053694736208844093418990237160282,337644682622696886934710375181049500507,2308629782487614741473922008970908514128733,312388539099351519781270118753117082462,285803329829580036330057194135986017120,18323786507919000170675797324447603575510127414938052005771790946068643840593981590085323480896353,25962752096817538851017280993006435,212686865177196978851373818865549480804,200727545634048443732645679314963469158,25962752096817538850997489246409576,157129178440825475785569305188822543174088672088938,249914984625692740377231662456496755564,4277160457348053923124410137406153481087394974465241621978933185360424977459418806314318339226366107365059800690920264560,281811264772427466086040704641112740722,4277160457348053947763242739405587056162539435578773723833693789869685231556306900615187466091398111517937359127368176503,10794834846150292915268020629002363708123714424,904032306555553959085484315401121974477038676600951674,1041742300027648121659454734575142978405582151581569917,372203474579310141894088338353777873791,291120891097433160043116065561255809922,1377018814961397298710094143134070100016189727008232324,265862475865004573717246933364547752837,271175493397689143943090824959410082695,30507200271690417996945697166496649,22068856289649154070303106226590605,86379590011949863611299119581863648680656524986784803683832721,252563705030939839788697532302248219538,25962752089563983933305310782460819,289792230989307687936742755783931466644,99640555960142467707419937048280584291007287312212905751221143,249914984556359633187161369094332781465,271180037271499730046202059476307809178,305741506674584039602324779197553578908,5427436234807343818367428924317,15553678320710102195009640186157774992205980806610576352397033501604800752096678391279711457383326,289786957275600183955413381805773591456,34401264526974473574346300805321633,350936555684355638941192705867319153571,116932263533857540553524040141639520911905914098599,27098557110553226165562959485932456,180789044280397931634582743388680098730,24502874167286566609022247913329580,372202663164052316589805480618274984878,329669314529122172874523561740882940847,25962752096817538760938691644265393,37321971167507476194809173950993331,2504641069548526305335372002714241869419445,27098557110553226147535359857693623,2285679208636983741592390612103807331430461752414572500933978698107799157445668171061604389817,11280538133259982205459231384879482356524236259778277807034,3307908780684068547398826660796,2308629782568744379888528690664498496017344,38032207401017683761234326332543293283811834348935056435976116654585017427365156575198273657765740606041676321729,227315350279731086245170045999448265667,354245183993957793293813470082250150853,2703702151933648721566110946247,40242836246227044608562604036068296,2693930422095688636439908979659,217345493958255759551492807519472807708515993404027405175130034232875161454766441968702414,26167181950658818322578187747703340183405596898491705340865588558796846540572509606866,5134548112181634475553437062875973002052651249868700613797513408852608059870489511548879155333164072794371467561133151190,1731605423074003526127373384856456471624462347875713195978060271448307254011031083708727956440,25962752021862366931282220647486426,337644682622688420911333418336500749275,271180037271499730046202059476307809244,38944762012252738467188707616101342,6686856692378442323429352191944153161920872025878687403469005672879075,329669314529127012267511177946068423652,22068687851210498055109441380160485,249914984625695158819220787050254603238,281815159004980933183323050765439996903,246647875991243309973902312,246647580843333732037694441,154206999769849879935613096073354286058,271179956122054274515806374113321948140,981873342138933371907235151074264588857644951395210222,180786690877146625427060645504041391087,204715715923878001794837172006498735088,904040344814216246511890287541567807235314452946686961,11062394779229893960963505719237427508257919990,249914984625695158228834904707592131575,2901971893439053865579837921443282954589176,112497825749077833014131803464053098886557636612058702289572858,329669314529118546244116246288116749308,921582188536445608051678525539583245632735960246406186662435918847]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1369913629773616130501922275164796495260386521589169023509742271891421243677557018423462595764942937732108476493701748947645597833147355614414623464560975615220927493887692598102708227012062250413255222381302850525948784553299617355279912344241564863084471361422164681923736384027042146412150335300034475807982694692048153180995925820879995974338290444730863102079954294494070180629182335652950712624683652343841463213345452729698655581247653018973453683468939255552495437463230570546140452110666019082706284089143913114045263721895003136890859526081792232622801282378659490550817876841333064898393693875256064450511072034153177028247642305903538559674963190723838976675762731015739114702483397224775662767133710410450121601108133237527384957802763806530906512368891421073048973652412013403993775482207543501691296324339474145255629180223827308757220169982484128992214097058921651431763283577455684197127445520542176495181067154343026207191035226151757567180435202161063956316319106870574334433053074611766468256141762947048215201865437158413946917236909387043177148782754011352971526648623323076441679002321069878700048546004377785104071906987660046033279364624048089167148660614399218247718455802468097428288771584348421342365974588192554653000647413554755534582968803727684754909171568256477812976535704220015899217417341727719409456019740607932755551197352473512710397499665084712852896314094990333989549286386238864323900895309610655005448376639981541038416321780057696215196909057820732166402931214652455476175188620265794370884292791548402963984475667312224696940745886495657877415417168885930152896002242235533902293887578731689961147075278359735871946305117335133027905641633495822127992883163246381172910163086076795132478126171724246038603970787527105748335881069424652694838977438637829785206446630522324807199827418634615408252821035580103101797836815300209098118952051456248272420760903943707292337531283478992859182270824602474453654213427921151800799353780361855502382031519271735149506832310860405440703606029003475096216585237322292163531493249483079800253024575843607153316977531462354330829268923538404928557461019716825969882318729959486260768303728840010882552444693590480122528025492367067691098741549835602232387229048437636588507377978164410144003752380605819900955131176646527910665989106062792087532532204044945315402961644309076543795585531974121651687013803087139517171146056190348907473522440467376822813499372482433311490056112724541765679121026783003566913871124341581672978040253083794087814370574957713849571023396453728727696281228933149399180368786954622925507788099793402927666080206471362474189598687534629456210846152158580176595828801657840793372768729751029195663732058755028218063311515910297308041938908965041115578484279512050484637810389939156435641993363728786071649534674554493730693567251803868530580061782049561571215722901032289906028258308352238641966643520078835231522789777813394137387123735798490650037074461529532860454017055446139328289781789742399868436921373522824597106652995159241948751176165677170445559461368280541668485991460504355266274301308035648157473041193825841309003284807228244537376282487941293123286568373671811318817256301574261862483919985370581983089113648857453447412504378032144130868081445468932275159544961961217200729350694324377078239274818322006828347634691696326827743184465848461257501365816357811260287851679138010384694839662901777818304694522557585845165437882268457825181869513117635213807343294504005385188895500512924644634266880299746307705983918375034063226159819166629941656918882450686139222048530401447007361719969269141557252256750412224185954499797845553520624725831669378922917102423964032615158255748363326228644560305925128860405148491375011803146751930394628468299827846839043669748196052470426066922876435938227955742248088520185799564238473217715423746463179749249992421522878618260959340128845603145156580084997912082480262827623854976865500147559716589630779881442899700819477644640536473791328811061825444590596690013432453816281386412391185048514239700683484687336219676566348359630293805745463408448783669632172690230688025480262040770258229066099390578487179015639471109546676526930885214833765358452872051718907242072763459567379089823759562583776576901243262610389597596350376495374524003887614994)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [38944762031595994230822947792098305,13732644739645177303488068764407072150534892097492540199938,904040344814216246511890287541567807235314452946588677,281811264752620426047860531181550572550,281815158975264327168581900466495165449,180786690877146625574670626888589120672,4277160457348053947763242739405587056162539438293092567542698127938784678273512530407205417005760314917919015929531077793,40242836246230291289558373325345954,289792230989302851790598324310127547555,15239647180810819376545400738979564925466841956393259810445596549509242972836692497586,10544838505994917615988695301111162089145938901406823224499,1287211729547928504647561370817046115738516938911126709,281811021314183953288591506789509633206,2221512846854096914723077707801737365820600,34401264523347253393620483181909178,329669314529127012267511116365095769312,119857585710319015125355296985217002404918193132778,271180767418438420582623331999615292651,69453588596499881215529054588505519167451899974731877682365090724865708952044593744456979371044443444,3050580465614582504431130121526,281815889647099267244372945263656178999,568963797782527026917614015195370034800420810724634781508528210439762496662530315861604872179788418684367,1350376023583705440479231386526328447079891,38182514126314935748224175018901604587588506397148918694996434383754384306737561041884013599903311241441784141283,112497825749077833014115467914976168707881252091501938323396078,19808706645099407520814061572794342185755265164179190311284520146918767527696000055219466549405645193498365251925490712676779391650928127]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3984803603979704482528672621458527344342382086625761677377027119596635952523159012729542516922914609226822534152463030206457818210236979671184830828453175957073506257508709679054687053794519711910642872753641566729412622555075344445315640553054579626771317108707158037155967383859957319828867530829294421135173475751561202750099047048444168680258312731988392234751516242574028622474340794965112620607295185250906635933886761610596551350921324099980597669697917468964509461664684968472729990437597707525051816986468561837353935471980056036869729561448481640526556819080513854376030700983479761887485252972355118046500356550706977514590178888695240936912696824178019448170165143361164388905025805603196956843327723386049182804804461782852655253625725618738965874654041793231740056884139208225351887024376193380799967503635736043522156434890626483890225817390891934956193804242653381257520170202283381411676145428194728071229773226541031185250940230488711323305166460842537475741808191063355012855565290497226629009600333895282898769756861888629292609012399480111195966634107178454378832715805128548262867548577567131832329357268971029788784123280159436604568627991394732961249735949444990706711760657243427211708459840445300333087308676470964360213371941878691620804157188533478089051417598013266462962157472102673266591810042022108101558298747721523335910917605738046107285456590682481784625045061367725291831381160013881582289832060531652901066751075741104611604393833111605006443741304293640484804005803736052415637600050708958139226990750498819571091061142066752868057944377924164747568415620996880919191720943919934734794745857711492470201097506447586203375173092559131935748135194116537786234723335764022354308025156924543977315216571994119401685078549798219482347765662801703542889852607467793330019694303532850466879012104836518143286844508070605331959075721178494109059386894582860687796598711905412719987265353407183453956228563383687583893494147632880324809745996067518630197264421958685873550113298298857521905832269276089265518504871646516824499296636705792173230262419101703262356224194094877366049159758335488109269525426483775378894656919212678710092605908985915993396114536948253547379057820326361801760322594911925641531027279990722118558591683005957792111261295770391716530483159485540660127104093207701763319423244715010072600894363043198275891824906858880412477191732850054329682439583153436080394664753814141544430276348075679338466145204850359700759801811843112144498153604926270366724622560362891440311375497901088593413357412498115560449872866660111185382550942840952805438927177414168184298617064739153441469046224778112017077244737040825276363712842851975345232202746832689669603177202381850302095944514649543374149472185571957331978776306204909743796303947822652222501179662513439570379395886616798246849942737972388188144)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [249914984625687902164655577962431288916,10691910169163352806344408622477431478374183553507003209302,19447578419715329912064558401884220386822231736,34888101777375073651259213396514489,10544766670267242479504170262067411754391035626378985215676,5387783460543863049522776577729,37731538893015193642556585881183744708583384575024762618056283113436621413076456909839180764751733879960480519874,281811183622980802515359192178484319939,265862475835275876673440246468148991689,11062503686205093260427672151650747025093367504,33103002145452433817909320525551368,2308597215752661091839489078034325315000126,271180036974392908297564157524103141183,33103021987555305858152680596969281,717521946815716441880821705164445294881978920020289562225969371050,8478221264221176906192511546448427632745593258634262412398082363875208612310130892166424913581995,212690516020836410021178788556307437484,249914984625695158228618696741105702834,45615444407965083265413158675286921971397809521222329849150351609812132703640553322260961158283427143238110076116266248312760,343615741572949244039632369337932781498,136649414587,2989201167175623515244817310355978806433724,200727545178482882498184913062997465021,4536115777825355249546074101700,211377615121338321060470383893610237488351671541626757410808368542408374215505220027553733,27422946905149826026989546490664902,37159692092101738334143883918809031,15553678320710102195009640186184734938873131446405243367484053132278437896519218963760815067633608,32291636405231357677767748917237705,23853123972658047144816119916894154,203386325559850936588295129537867519947,36835133924361464071286379633547212,36835133924360283479665662222243789,36672854840491326993900825301063630,40242687689799242252896064964663247,36672854840491326993900826643240912,5159836853209985630387390552017,32453915507237153225034192329906130,5239102497590665219607001962451,5199488416333533050810229987284,5308427139790646515001352918997,32453905642403350847595833983244246,5546266388730122256313482352599,5427412048320787011481572284376,5427395123654208079483262867417,5556111869978225804651614345178,5516497788721093635854842370011,5467011623058127387116320528348,5397701487377937884883993303005,5358043881839388128300522248158,5556114288125048972284382123999,5437269626206829298261298419680,5476883707463961467058070394849,5278658539781617894542712936418,562243742869724656549621056248530143799609942367654386308012397592287153587330429411317003149119436625891,34400779244806634040597222914267108,25962752096825803082427698349774821,2693952182761000181303219722214,45434895405768105052466489333290983,265862475855098636879760462186579236840,20445896999212123640973902074779625,20446867691710175046520196179040234,19473312030734894866170728116918251,249914984625695158228618663747165919212,265862475855098635551324661907005347821,204715715923878000761675388690687989742,180786690877146625427060645501893744623,1377018814961397311337922372282001047773227418799970288,88431287059663199561875624992787363496953995433969,12163153803728328577565910284213934884717501319787528329202,1377018815095212671564847581162046185396555404418619379,1676260544721728072397509576487847205041532556463740916,4728248039213607473803321072649480717419517941,9927211730408982276364704370338569735282926157562454278716566873251562163603566107422910226327157725518370806,37731538875096142013018090750298853482927495904747739806433833459372469639469254224917320548300936434269958707191,41657524977319448158416254658033963592196535982072,32886730854124797821054468377034102546341315057657,1287211731688832716795413882423629771671471279035389946,84326678792650835707217520026653849511104831952902104611389004122316621564634973015596370532303102234318434998267,904032306555553959089378864881746533872071292051986428,904032306555553959089378686600246694100966922827077629,13731926382360396385415947527518626607452636124319827105790,626775892600297177191581672714352173102130279524987867895204273538583880695106871439339668891405750861935613719091199]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8113666979801646446985294718809497002057720109308365094816222199456363257644856649665377278784025250489307471479808300756584561647712825361513594166253606428205596594718141202365962159570407371020009633470007751723863160657548628184955480444155258941264606489061386304117757622901930474684269040851102736842087945450448644881669474921952549593232371702662020741279547672452310997145326449616322519926700257121799739891948884035708997357031744578334322304871826030970932748531138691252038663921937914144382821986223586931176923735809615625685980607782845483109585381411391667617311579699968011999996710217035238936268693129435103705403920430044872660007384952252554925628019493619029279474884379047034439361396798980684092634298144022987067304450694507704411495468252769247725714320612495193615648407953057531616727297640361109416323351044164071415502888153497564429086333207049137586500300830288019166898057996270949160442393863250462864399702674844157569437463596181861664598803971733550124307136968736009468785774117025683900466225177771540542248146411400935756094669274236603541901714948874523684427488106215153965697714738548555033180152497663316575732048186024354410921071387723090339886707393964147746518947469340724968620197219916649559262264964121753437264817862072761263686262050263142638002599776976416246133257809118104017675638365554798984610978055988627358073179961153474608692423570899121885462798886738903001513338179254472365967178046752424750199723193274581353333210045601096107152035226892101644997913319489151279080351199151828868905261640466949533603746866753469865850959826010570052632513850313567132931426760595804515190114768072044578120024627836860610219363088527700917969555268476732418397322822401211796861869029830343858082167473696711516907746071306110596604148464973839595429601224994686574353189418457765626829113759583525926533207726162446699466871988090968901936918468503244894310133057162562727398492871228886253369337061223314276476236391815907188781417963496177674660358066417436640992735710122825409265188025765612814350042075078153040831798149701816499146409316156700070160722386578545063031558790073833866845418959983921746997311776837109525317044255305149447035571887558848528742810602406044855799210711679271944279442731816493160950858368385933826569165878859606832478540963051646635871348786154494982037643634342644509132675621351875797587126619454132447967170806481504578163394375468063166704934656746385318492688820825090587550175994350465293616664763915809357001010468750132911267385147200330763041305583814119567041943192909504220544003531848852728621572034492424475384614310925229006236127203006602933722708401582128331837091641758857533871630920034808512802284109402955886523702938315037636026507539889957383109064629698763614188481430559689526651267391358041022331827176081613326692503238874470031029821429124268229501550087985821857761090530594224220743502657523904433562042273074921676040344222221852194426990388037775036472811767763846960069729560509612745404260571776278177378274480841645699045774410404068903487046304758826443696419107441496296275908291544483548)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [87588128273402520507124119655136813270384987553759181552392192,26531432367951142523375586855232749978401048180813981501100303385622891094048486201345,25802931533366494121780788640173930388410145616169429180630873731970801987096533014530,330041766593454182076880899,27422946905149825990960749471700996,44461359499843887198057044671305733,44217970584600067152969677655873542,5546251880586926886283386460167,10794834846150292915268020629002363706244438024,4728297049179121278206568344148675895746467849,4605900740495192407012050980622653209330450347266403423974483411056559670296509274106754025571537583932184586,76510729077184714012619800736444010301942423901096852172619308060080900990350262185585688158674958056921154983947,566442021587296952245060840487389297533225182364006639571993262850036243264382107160190209120049629244139751214749708,37159692092102476203906832300873741,1211817838184690215799656129574625835255656128371229000728256926752638252958920741697672321894845263386638,2373971973440353332822661843203198518171664,266525142820899725212213215359491381266,329669314529129429675545782333893777428,388070205934956382462777367,33103021952493062383989320865028121,271180036964489387983281088936362645530,568964344695418171486315447765127927907769760489611715664406155741615968132203201792604349827842019235871,1547629763457461005898489811712678171299861849355524137,168449483001661724842231993148558125880670995093556,26611551490636024402067829469485109,168449483001661724842231972592244381887296546805821,329669314529127011234061102679575763007,229281251632092452852738162329751880435329418357073571228883737731057149111958245794388063,249914984625687902164601508378623776929,69453588596506843862411245454911174106311090043395731997652225148824366324262842601965694807425226914,41948588736767976602444545603508395,271180036964461581656322210144965105837,249914984625695158228618694538324351216,30507200271690417996972081419131353,249914984625692740377231636070634527195,8458991859569166261847623800938714594575359467480850563037042948319679430531671715800380388680085540442315231,26045070158887050503677301078366689,1379961914418213116491757695223576279833474951328471525,1287211731688832716796062939342823399691438275190594022,2308595886605814757216916190020372488526311,38944762046105465411571717782903273,2902234421972507958992662865102700430858734,2703749302401941072917420939760,153389401921875495987839179576483645687764783765306592936857112741882259179627091890104736997059074553,1878272013370138427238076444686500963487828276078883512133855910935830682397345052021688113658,24578585865362607817083500796896790514255261422811082894953381769473852136782245475290569772788605947488311063220123034321784778521319935]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 19829063290856746401515395684815828246980060071153688353288181082179701468595028102957678603958913440012008412666864692505417479461343290104050397858131727018967892535748423509832340553512977741525028084300895731979002786099141952062875301872295819082790373754109650766771760778799078287826313552815571622844608263124479539060478346947565846968400636771650438438591531589349852561638599075528801134293044743256252057693242252204681735307465720756821022462558817094537700900802636595758025472672134544438911392014744876605385110937162378343624716496301071159732511370919785394888879670348297687886576736466511255068960994783418503505568056215301172081691299466710334417331093894414694600127777518464341997982758860182119629694496237398494148309234422776704635010806794951443389594146426963346064042322273397048043568818944006610045047849678318336040121357388558012612826381732555426540006349267935347646059020472467883505821438204756487279622726854831137805297095630223452228831687537247752276861599294875830575569345962189715831982348704042758805417939552784060678957700875372895954817501707893017760071359589941483833781966512623509397855437198506716392169050246972520144934070815061451862782670694340925238601306615602785033500606690076669678351319230913674457698130795441835914957019939369704976453534291630384463013914152854843837114428355991301674356228697565151437997391575383133526516363489765547129874826433214664194035985011699217031524252432519265293899127948462214266041473831319723596825723088283665265292559380562602431317643472720428769291642394671805511349329528875972224860953582144478950354828241477907942064603788275474325641804912040033728399189886320766318829724139337215986977634400064781497489344127367606584640889081305562684933882980295684363987571124725093969216844130152105278021829795395611068132331426412834726252503808983641603882809608338698287379599996137084526195547237554311635678982278668861631312345887719589202331432437201701634230292261712141193481747630951341581602287453503280904787363382632161962532942211834986524899854607834730445127823635527064469130998132311469938872098319341009456808525754811264378130831647429534489738198765268065830168910672548527063848915001069076181429770293399263496902413429121652521439436557262765040535218439549019700198276405635519551284005519786109868076774076493015211888364302967177119387414528616342483936482910548142446279212101242449182648481924869210029976409357245114518536351929970513391948843555633978077746789814694903632259159866959527454106435678724996702120944259690878990633784125397530365495584437794598711324264764682799812312441608934753290318562456728987368886630836581431168115213661607789610156057868219155543396159135539253232474737342749807981230804701755615174075756695999960032873964398767369351644619575868257887010901782214445737210872548577724027840823664578591633498298104695837437241493430882834390021988010)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1379937066036182584788770670095837821712632484738112014,289786876145961771415217476801295686159,69453588596499881215373420973871694046360971160044205581746529332696275812899105364881075674305600029,568963797782527026918160494573734354828427607235820457783667268813190835531342369066140381438154371570208,271179956122054274810954279288916679202,591068576128549266412657003568148212396637272968976422821327964682611504125674253711762839168018147189753203109992995,69453588596499881215566129769182525705191375193218856768000326168380353412137845077777148346448288292,568963797782584064920872922788344459344255653568001120723722150608217630567840807221685239125680356661797,69453588596499881215655068949225150541669998669485373645722998760664627769123027201443726371867662886,69453588596499881215655036381595719191364156595022217174394786726139709788085453786424299703088257575,568964344695418171486315447737988052659418651308017142430217073210203473745424065658538904651544167782952,69453655358327413511513116178953619709401289049881413762593846175774599116396691861190491737575463465,69453588596499881215655063521470967542473338189595451363477318138634096567221587851869476000939711018,69453588596499881215655059902968178876342231203002169841980197723947075765953961618819975753654409771,69453588596499881215566108057061460349987443033222638798450877652410292059047472576692009355117664812,69453588596506844469510110136885039906181580958199628461598062569403251912721776148324297803787999789,69453655358327414118611970005419119510878459004905465662048322352292422301052746708400593992082332206,568963797782584064920872922766632338278900449635841124505752601159701660506487716849184153986689026038319,568963797782527026918646250737781185448685434180030576340653159142586148762171285142172884886571606153776,69145754588293084690470825822180218241972388019795137403700309221200721908339760819492694442425007310186083850801,566442021587296952245060840487389297629573247308325868607661088105286072473016962925391971804951147853750365814594098,568963797782527026918524819116057409188279150254247915219218049177209383371302751255343024606236614662707,568963797782527026917553410544913814493765275390134267554572350449856910350426417263600172456667244993076,568963797782559620489156894130303312830855595705995828709424457034237272659655089969284276572078276680245,69453588596499881215373420973871694046360167494862646855774984481781685756358268760185576638386870838,69453588596499881215373420973871721009600254363370671323347096679533991622611521839714499297448368695,566442021587296952245060840487388933379155954984125071208553558695491077021734640649231737090124321809196889838000696,566442021587296952245060840487389297674037409575455287650312346348622229088672637036997948396102860112789007596329529,69453588596504854690897247933884150647323516968959499976393163415498609743861101075610176368983743034,568963797782535176057440806172237361323540539257165163448145136717533367294537170031310517916997809412667,74556796699003996914828322129299094921592789858329803664908473714471705545537374231098483880412380678412019767868,492563259969057305089069343270599389736490111892760188254820024822665129183361479104861352829059102678370325444958781,8440643870641245689754739419530783334780787107830654330193060821753131941984422592012231802796617897637124670,610769278558240742726273614883218185775553830618165349811932345218375930475724706068753763391652801768227302523083327,69145754588293085157726140560704360761810702574857363254784639997951376767222560340766552736598170818452669405760,566442021587296952245060840483908035019168903080367611913284600467919036033091203014914700557850743633701273967598145,492563259969057301261313751972160967049493945480821275791129096970034679176614692304120268164038883594650025814727234,69145754588293084690470825822180173771477741010210365315215527642381486291939946927113884944804911646111552838211,69145754592773395094727124664836838794665722054657215648139313346585148513140547502712645325165232818218961803844,76360514105272758267016752064940417265517097335188266646425280166819167401068582794924227922591796818330717329989,82973973315665414736284088072063345381553410482164235404990836656015991738627234686112316702735571534493017250374,492563259969057301261313751972160967049493945480821275791128974361411578291869763454514051298307443510959358635153991,74556833401701907435163521417224351922217307264465281972209143621114559817719968333805865756836193991878041475656,74556833401701907435163518433284933463497785669939369838380346854561646732810837103362605929687821851472341572169,610769579226742025708859567449901891124669877209227188105339433093594192673444516958132635723316680432140952353184330,4660951431434761785844609601584599493289055513451624960644622314779973512167384744028046829198761228509977163,38674336559377224041564109347357907677189815363673575277955764655301129111875200124975609139546749473606731664644616925813324,2743953286623063117104721869118554530004342586219024007255324036835296585510282347933830996347083308918742807517010860621,38015338324652965022394566977332230360097515324913654761421514346683220475500691193833014810693276298384842271315370741144142,84176427118045617515853788593058530516349856500967174518823369156771189221778434154144837294400414157297171372623,566442021587296954705784663613781491091058590999999564388213813048555842300068195075529084086102494266478194361702992,566442021587296951971654499889512807164528099741693799516708882689750805048497706328758803988807296592382061953227345,566442021587296952245060840487389236921170365254292402374476499870320239897803242546031932685813343512991453151828562,610769579226742025708859543005470175110836841987878927192801500475973468682209509324447243470741083272100478152415827,568904646974571607742640961690395840364754366444789071640026402732558978830221190750921363087318397093110018877233748,74556833401701907435163515946547201216313555009896986132304347456052098919201917145291155006959995554667212380757,38015338324652965022401286758371444968482168744880916873661220621467282147408500267578557788795066581064965709673479818254934,591068576128549266412657060606150378360254195810801514503756437789131156427181885304852404115407153609296444106807895,348295136550352509404691742079052192348,27988434037120660748623616442940541942901204236284224345302922977563689011037164804701,348942470311671390760168530698477804142,1032591779732564240948196264763026683908124932383873131294294675832660368581876052937442997360007256840966,24989711416489013764852949767592712,281815159004974887521045105129060309770,281811021304280432974074240026029595403,249914984625695158228834904701685963533,5538028350021788427005854161984604269746392711551401047442840062895202835801444098413192716901495254367821035912592694030,610769278558240742726073345727245097708534002833016130065099221134591776084722172905326252512602130200229705855605519,229281251632096975981210503501770137108591691859170088074726447754192628074429182314289937,15386804333527748970445043999854010519062757081450602093751737795838783342579966322185941635832604,1742360707242691938594670699845811350313757,150108459072872449398176138919322111508929108140067424954013904645040535578108986757184504072234081054,99752125782009489842670684273282452564096319593251,4660466868015690610629902075654330285034695304820808743396076216672305064883452187400158207177452066572504705325779721021,15386804333527748725855964956602580073851439356025239651695832768462087007938322289404195528350564,2700641055169211539279876315016958179711845,1644360053834293268934271925358578165554022,2923790512704858663867487533323059397466985,229288840182465374367072692163373547153573964995195900309584458838243380284448587112356744,4650379954429413630670246055240891000860532898900409377537131227656336392759487401180646042341631957255977694641950661621,610769579226742025708859543005470174932973860208143317716012144720549995607926910002324594286256517789385683722902519,107419643308935260357647739432970104317080928594465530411319050992686767105127606446426621653462820177561051736153944583543301908766093526262641714109439]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1129410322787173888273815277210586394322433483994669435147903446001124522554450444640517291753303339392242405072435364022785915606786938267314060003184827068994146269612811443914858276653251427100416231024103030391821130714401976309141424963560224337832258870458392287541254385529225000777637266899995156836024868599230179936504121262287801151627500830165892562446979832126323352344525738254195376700908230539130804393062616515796269058945041108516856271716329306438656110836507901610807590402855372367299225261526619283251119132410655303998122418200542925505489762469514717563405875044106049242810525381137591995617273743244703006814105620474271432117400872552209185899794874172655802738701629616209512933119999125876844904157627686927862099242594626013511373756845151380881555887565539512216815976463911682255603317765344715606435711399459836362920092977725429693820847753929709332366600672588725835051856494029950907744624503636902620419869195839272009260750528790231932059809620548227521679772126982171136567781994169591201446880043978856198520903131551871192701173944776729921140964705864292908831153254353001499219262503466672609960211220161664927633741163062804438173696243500623195068450015434974178466728349666392649132266051918532759692472242949514722668351886867623407183859638364611188146360825915654072750411166684141352352988180822924173723339290154610081191075043884983844351911489309667286055345370017333864009753928985604086541612417359071874713919151596664038359938386046378714677792423183544147146824739969197322790540334837577177916007083120375081496444887230984427303613647831317669490886652252805389545202344144222022073283880063760908018946336336173070469469354468204410078146263065942274724527132119390057950762911962371546727981799179091739430661766416502076138320899121768816201765311247084790291626009994790864609488173694976472162524693021160416865946984747393709619035746239173853910486383136550758840066884108768636564742590046004248202273166940645881123361068013228261385536337317925368041510008680807206228290991769983753675183775985638997812091938439907548834634147367383923245556723119301295470741173992990227779375941996837508049208674331939537366190365728743803135166301814059637526301359216402214760655264231248681062902965456246571280745020183212900714042906492016644136506572624689162235644408795816719487015125492447561454308538348239797592378420065835942246480900199507517993067249248887202117477664775335362459508532222971165231043752891201252681085572121875757005684117147346670482286152421941930975072803986113080944233327251277121379824248488767425808987589035017274504678380936244171266366126208866322925895645516022086397863567513290941443370358189088016731710946845391530362829337187829672145785602721291073859360515984957523996405744898735455615418205132164345295784295303515183300482927887441665123540724110560601125534380402397164431438135912816792396200189250978710871440272193224368212080197141868958625577712738977342619604749176458557979538680068549995684694476366252135853109521660540339464224286068747807118284095775942639768)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [40242806535668758018520627474340881,249914984625695158228618694533759933460,271177440786321753299694849295800605722,38944762046103104012139896580643993,329669071140206931710863664183571389665,271180036954583449817358817478283369699,904032306555553959085484315401121974477038674990308581,180789044270563322453489268440902966508,32454083870705731396463146419363054,25962752096826393378224862378597616,11062487351322253089309488979098320861083540722,4642603442506640969042173080279188311506312440319150758759558984205714321617152680870964301465643257158704371,38182514126311107825803695735899390216550645220969759356215454044063407846918094204075458374997548449121490279668,312791155722760753558643079781164495273945459794516016368602474527309887443438684667038850912137356534484614569368821,312791155722760753558643079778180555855486739941583722879721549486707150538654598362396067050778399552409414316170486,312791155722760753558643079781164859524362752118716813767710003937104882894721006943199085626964182579038090545962231,4660951431434461404516555318094992584113747487783279318908049893423169362317298192904416062303200183104675064,38182514126314935581342033725674912732023480290723931439053177185428011814811772479522604241553008168990356380921,312791155722760753558643051262661190841557544360477176036415749216547371571613498037232794665625985892324203978398970,312791155722760753558643079781163705990597435931391756177777983520709010306700256134198936198896906604329812648631547,38182514126311107825803695735535087924402342702516810488884760356885238299642687836868053871173868350563434994940,38182550829013939493403814778934957880343058811114737800537249193286154374962603141913089782924910254457681452285,37848016598389413146105982549160509147103678197634273724077001972838231349565922382931643675831661759263374348514415761005822,312791155722780911808202131186013331761880981985431850656525209793264310647132458590262658103967169600856072485182719,312791155722758513813900901976954605624096593944606023288135710462399145781688645048128101061707823405339382252674304,312791155722760753558643079780667172037535673152360634120455653687209431292641336949598386935244197037472081193835777,37848016598389413201154428822406581034184494569445497191750805003871447618337854506419720285697657474834581378143975452548354,305989424101758785100829553456602422753829929939063882060669199710473871710683502366017092139210112810012778034265816370824453381,38944762012252443229207136328719622,1486422505706690099261426303436771876248839,3049090863753708684814371241263970011651336,1959753452423465989500787452586056174770424662598299140358670056021315080214995210654153186570,377066161866086314460139487376285964956180001451383398758154638178377982384411698269141436045688300236825785151196327855698058509,312791155722740595308983920286263891319915270947609064743220868998223066808668153058485186223788710698031341583310094,11330096293705026225103510946061609143865777423,72151925796941502209747649812844042127345682240060794342009205200978386767987665158015894110447834204022136970513,329669314529127012709926804134576004370,38182514126311107825803695735899293872104645590895970284676036893441828245668821859924276106938079615026701901076,5538028350021788460603392827155903383556996731704759392116747924335021531069308484834999866294395458277332985382437461273,5546274849882225553863759469850,2373971310124390039708249346681830655827228,249914984625695158819220787058845588765,249914985784408244811304244172953001246,1256612733028246300010804975185994720818089038315921991426256708771914090382523960605289871760277405703455,291120647708510662520489239448689253667,24989711411647997950219589423766824,11539956796275692686078039296909278605853759986050240569903860997780893796165637334186585226534755809041690099435304767347426321295285545,2562385147680856106591966421689369528911371947537449206228830882983722300714006402128464281718862190099406385498158112042,12357666999157674951455672337960956130700931118040796966310360437113089059482071404329898182850246200587498250030596333597269231191301419,40288013329350044785964,13069553010992042246355860416995210182237063697913593568560,591068576128549266412657003568147848138809286933587388915111892232260482571782652417001608354666035768693286836444465,285803330275256584802972368094842264882,315254232103636858709972034666821728194036689724774499794434394874919912205308455041824179868259205208564850137570614,312791155722760753558643079780666382754187649289236378865743026570381354143681555899309398712460516165211182585716025,4282260367137837201408899332386917520091979067,249914984625695158228834836529280621885,591068576128544786102252747268807868237371788077568368735458051328681811049528889224510826523509932351366054638329150,1666420271831299993078131273455105719579013213910404320267065831314284173049074724963743964481,190364379786527528689797573576860951731489330011458,26611551462829402259233055093005635,37484250264677715929505307776458052,72151925796941502209747649813269023157889072973686971952313251936104349148624584677215737163815378849394789522758,180786691451559270858616935713276829002,37159741618167118958475365855632716,2662072957473250527901833351055593065749296355484096636863158386729698903470248668062241052606234969968057529126974865601804695084366,38182514126311107825775177231441401825811240227041960191191041051981240107343580051972796711289624149043852713297,82525878730067738457833115165013537239727470961656681739393620357042893517816914548263915210593149684203047886165,904032306555553959090758058844574930838964656335494486,4842033775645038887749654505601625147032531766120098116283621089264543900180602288558463882635103083362359178674890677591,11330145295695090796410666288185233365271649624,315254232085282148633813662819953552616927383501110680640879274574207180293854142647309995879999965570810470138977626,18824324433768419273541641257098587,324943386133169426992867966646528779781856263466490640777743329346338370467384644451431180456391703032257329813145701731996376412,4660951431434461404511083305374231995626544324103111384079027015841725640041441547749157762587660245996248414,5578376004366896373719227899047151330282794364564357664830819115341150454895457242079280925546497407984007022974666874208,271180037251692689122488069902327094625,4753999269073784573876480515426,150108459072872449398183551422505603893012742446127679219249945661532814116865959706885464599257423206,2341290908753961176685538406484944941948263,249914984625687903935831213023198748008,2836678226773098446245709926353118872804713,98213157701627214679077589022164020529993333273908247205034894287727717195366793274807320553600447785500223029061359751923562844157802349418019268173164,2232717268081055605567611376970538118841043183931346790517587590246266314107889059239841504621,22068687843956943137421666868927858,204715715834702797636837746145348459891,44461082167422359932136099688848756,5486560503535783591158812091441884316251037045,3179183572912907672899575455098,20743132854905250954000881283214560964528091272198894709206971032005904311776787063795241433971752175657165763952852073717117,167500740298877406979119723767048052096,47371563053654512606593,26044713632156326664020482336890244,23078538183871967228175581252297128789370706963317737240598571894715224091618048116585916063223359416715029317193343449322786114954141064,39665920512562596793208070886042487490356801107720908171288410667236812516140194144310451363678189596521576201265744382631308,82372746414475313429944381039588817118765199171353838259935156332271139565244060811160352489999978338823977901454,291120647708510662520543282644217699727,4660951431434461404511084033949177137435635114768336101419523359602212766249421896100581749290336464826113425,212686865177201822818883698794183564692,74556833401701907435163518433284933463497675241997821189359747898467850300403597885619051203502939251084760784277,1742413215967276551113775245447960034975128,33103031854804450847416890883317145,1432927226039420780990712020468869503460569438304805634548690787433128412823636257066977666062146064139884324443045294843312799299272725006392734,2417939255108429860675723302164317580990994361718251443218984114862586015059677514402272778770993675998321985197040785380440446082464,312791155722740595308983920286263891223570824947978990954149329581072445229066903786141035041520651229197246794931617,348932491296809660466281005539713424803,11062111605143722628633552657011030023463771558,309096766703320410959426412003091347422785764726976198824616492753792640402911976771496068167813650856411583147679143,116206072838735765905994630307150299169366695824047751996631818454221228558069248775529652351880928685,167497332071614554076065851949775330735,5716035305518515987819431777325271730608842919933688762628276814618033,33103031852386599208192030580415923,281815158995067740428888890052562918836,9101175952356189872456484183750602229430841593282689586296486210619150670544581556749938249999759496144559550,310730538034714313382960582,2308643074767632011754536439023543803715015,253903155390880393487114028084201233879,44541984052677983956524303715147224,422944492000218956052447288969095232639747517996508087019677195737,774433391207141171037829527051256526710774510558054103585384476826153289417283139348448578465420828946643691200002824064569510300468519939677661,4620119213971251180873622857761202299300177000675865362882052902431176719765837778584758987655528601262292548612540964318,685879352870117714896557747648699457172389811136649792091326601298352635981787410549771723971732679671421527904558560,76360514105272758267016743610323892560532189026203735297003602340996757842035567163516506174686070934070176062950,136647974375,330047521977629370054974952,239227716360286373021171789789832204533977215986278229587474351248425306048207089057406441,203420443338781734785984267923261104046744373128869193931760944912117822263304686019026410,44461359549411616743750903688961515,44217970634167796698663536673529324,34400759436557670040780546606636526,40242836246231619833434049112186351,74556833401701907435163518433284933463497454332171793091284103018377655033633663691022004397879211916677788278256,74556796699003996914803875210845348841373669187794084167996100531422158196097993999975381913896004275927243103729,72151889098723901626482697831743219682564538840964158198496448813215603307769160283905880974263041323690072022514,2069001871613459173593639282677774916886003,72151889098723901626482697831743212271870827652727651089953408257189500698490141682909782448977664817249775066612,34888131550802225155689387042217461,82372746414475313429944380541779898662725009144352981678785736258604371808012273948465913130896883920217464970742,30507200271690417744702327195737591,568904646974571608563126990013152211504668829028404156514430608719595398497547695035246109727860549838247707747622392,10794834846150292915297037800674564365531323897,35537188440981190927180290747735546,9339688608054774659743628019585450476311331042612955717601467372316193844465091036678383302156113555039198715,10293784032306010218166201175128643739148539056750745191819946061301135766683913940710534949230586400076209660,167499441897775266683442361944012004861,1229688496724999639391215756208511160586031677936926971100968729809856321596629202625849945199646556298750,5568291553706675203297504721104359597443749632229846748936814701110381535769473365079784382704939411790390732591585304063]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10205196858954812839741322179790148587273641855197747788973761868652410112659030571343992966344654863702275061298171513494221693674658719843102034289947846728512726972437324388967034620513715577595912420688237041164211593303186853297246747769306244054994148523108939637278131921912052269670130800813607355430002404024511455311111986195495755732965540380606112005276726160462281956560770164799597885322169759757605172633738676875283104724123257115186677811720835739089434945879351764951879330325591751435110489005118431306080294430427991484353739666803841080997416972314153469004899903404840256000040565787049885852424703859063392956778153439089066442675903043450306826000642069794245497420109682542858935170899947552445331457215490705014031347277245562759601213933598097643708618222359646177339594678569272833697738331264750640621099183629298755857177956156435656257650813633392445380579591423319564509234881787073589557882498057291143691822917438719235048979441545623237611382886649071840455166169052875808222425030180709617500235827260382205276829330103043382498752438342017390157364169512545578591586874621517121790443650466680326667789956281898550046399295165358641286854872638283495021321031557451534395196812313684290321993974190362966195987975637686500080459676371750935926849068851806847391495678681375184650292150252431889271481555081037680020422607848511516940892827537557519283571042051852911636901666032708567236749343800911384887354190649145878571925130974947784147938983873555636681767286290005786731120908841240044053223273901558328744334047846562514248322251336745466486196529043539639246893791778338486871730321324735833318682949121269386895617874080424860386314789613489099398444338122555007065642307773805976509441400226535530789325509594736289262953249963036806589452913241500770983877554263458013887416181670130869464077158560652907387387749810323630235564369127418660581633610240421751231429453843637336754462239723058513014282595179334278397392961114020316695822277028513793595072841964762491034013849413365076114568745987086662831674914018974120821984545342463027003571764185533392657033786968566181917052968289021763040998973571826714358160603483143235311212338193407803397299162702603681186205191958917651376413628565749097267528232531986538706138272484155333776404557841524250402895614270952800873044135610340925304701013681540314539717701433870851853523100375350753535966599258615042055018469255501772387128289453721318223112801179098415902199877903203439510153185051839330406114660718801065492320353355731341719394099752872057461727112849371185800615753319315471048908926084810084398453813765951695881950226926860957515100643635242357993729584955776327403390484971475834319845887063841739680073154002749186734085241527872174892632821920880591743249243401132054132760912946491606271075088692330215197513583116956954245762185472614231209689979445702789832555356718620075682976604756715179443357180364274452401901130541524305992493238808357949444994698093147456148689853992950526204042110279980202253421852368417738874716183599794388974564360034865757199844122632445101197642520034952544414854400956689577068974056241031706765615023184863255882153346963324754073582286162801869193256447954825483844149843464950952984255385998762129828516581347050819892229642322004414997339703131426814175357038073934928757096218415216285717282423686260064564071477530450884125163619845667357995761515475764595835064901167419091717243482258381063804449511846516741075439310206242422009760624)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [11988910852249415854379588503682131412352701815662627832645861119107261362110259002398496861246667599516954168174258259896704851630303728570789371392,174917874272390232054530275936141296809151542761817094061119480887833058206010285286496297124534517396379753209231654753057485244854544113154,29202602094761519995889846977115088475034357584510673342821545449013884486205647887875,24831597087253629586321057686762170935088942196643359420004967527101349844493928766980,181448059778648693757498328056246410757,1140098707037936359831985842234551176619137515805607256187724015581976437952438994229193188690494993210886,1229688496724999640387744263625270630549818350783151215058774472036104555139128959711010720994236250201607,36030102597302643368776489826505148127540254898388386383541513252427489318676923803288345135319075275049037214156640025320968,4277164151737165103412195802998552241800843632772776691273317222516514564301591695106086059455218484887745236178210758154,1000036316531148361287620187535916158444343436256326716214184632399334777269982815111947920706928291762104323265926774550439930113219455929654796,11419359161535729140109969975728502133705285134,26611719850481367213785215750381071,506638540447063102422979484075830631548379963723935820232824453954210031377936,271179956122050645967460099145922780691,38944732321035051327637748905188885,33184409132009621439287648768106008,329669071140206931710287196826682007065,50624237565416534988738691675636173826878084651078039886896667,40323936174083364916466161992637980,167497575985475619003102206428257197597,10750222463390606581666017180932808565182438946,2024938603666221427263293996494835655659251683386893570055941363614343290328100228027903122985,16771510714807867318659908744849205853431701040,271180037271498519054347108591663324721,271180767438244252285369801768826576435,271180767438244250514482370692709621300,116206072838735765905994630308033776636459767691378248739565781635090388115897679205003763188631346743,1257866775377427699580484558394,304680889656842064850820668,4753995642296361760984998616637,159526183382859106899611815577998597695,2911754666534079754208972742208,151202084435263955360362385509752436362234224356755397900188682255211142565760183379577184885310496322,4605900739948346342864252445795242093223926113930307946816493867470048464098866206082754885163985316026261059,271177440786321753299694869087009906244,538814371838505351063757265406472882506863563642576453,341258444614200919314232775647920908999312860864683590,312791155722760753558643051262660037307792228173152123382997400763769625448500294900284160185766306818355516126895688,2024938603666169522550029563987405520696000315309109668047719375571190016159168527297810800201,591068275460043499292011384830017323635535633375794104130759673623964691405159506601822504735045760495445381703343690,4660955911744865660815894630159526076035093972446378521587726707757076500600797158183889123553053382711287372,45284896247279709719162969796486336863087522217538981477974400299328915979011712451103940873277957995315585368360472667561549,1306833841974327220991909158584722452651599,11539956796274701081949795138021328892896904569151219412832537134867355765217222389264676869229507755970313321095319349540577074383232593,150928678094666080326861962396190023926442842588495564392174392892598928393864443238806337647264669266,348932491227475346269392866984326143572,2073827467098197178668485258330471695939586440005895774533042460907493937223196457439709109846,38944762046103104174284890556079703,303475802705556403893313113,34400709911701510600104263862722138,492563259969057301261313654190952718892836616964079498258398912039171459044975585379318166257439295420662995055287900,353595012795028115630153512276848647774,1644403253825741499600943934173685129616991,11196291815866810011968004041531986138970037856,37731538854935157322408284454814861055208201918806049693416445610414232342591583899658574358569116348458063896163,329669314647975300667681436734557003365,291121297022968533017237208294028418663,249914984625687904230690914217901071976,370988909081005359874267259885868507613285141367182184312056288600701997914947759855011045992297583457788115653994286296302100075,568963797782527026916339072032270677703729639169482988976103341429690180840818912299483334786434256674440,63734657426889865898332959281537210783112914845439293055147641230409393001748903511864438977619075256323455327885,45434875596309772331040014178819726,354246563187936337726579457820912328335,41216391921714895130745019278204562,1383003664255448561511498460008475483812771481052618389,24896888241989648374902940541695617202793292619569744325055761604965618003898472051064519943129679210465004472872788692808317123854179994,2177945404801116462586411520497713007828637,272548373199755650854306086415440112681925492835960260456770976767298682153613058796428963,8378084645717940347893575787329040232126030928326482353632411860232016430745766254660198083600063,45367528243378490794031957295345041692270478757520389749241727055467307564284989851683512771511439788008914802440413297319617,38133366592903086007874649097707203,4660955911744865660815893840876178052171969725418184344799266972460748906029547468248208393977577555324149444,27423036036831769076487460338376390,26611719850481367339888204340010696,26611719848063515574542745813032650,200728275761249002707384825279825780428,281815158975264327168581900465689861843,4605900743776268755194398292566230578712935367123081913359591577183162866219228440029169841660273538484149972,1383003664255448561511985237838963123902946215083482839,2562386379444690082239590119405547815229097896778503747507125847458914845614742093681038426831234085830985191629846552285,6344161390468165997230696906623668555771128089331081437917383611776550677447986314616273691940478608004933420983682715925191801245429339786188496629,2341300876746955265890076960502016124559099,20991069220410901153706715421943698494774685217100442658047466241380373020408662894787328225583546068469819353783776607051708,167494411364963138232635986352388972481,15706505788100157506871251976863193177775617346705038548903425961503398182220046890418476604804085387404455167201132118151009473986730825415266863123011056149765048610317235518449625145290,94535371519150822404452829882471453587559744012429118387470880962895537521107346411647807793579694546164842897906776308394724656943941099486,167492788385950294826323029882086531043,3307929331389984325761059299302,85175122133508940499292995526119079468504206339053162094403562,167497575985478037445631721211962859500,50624629884275727585598170738110971527377819973128887741980653,4660951431434461404516555318146867440092065143333039120191942076141434315447505165594093059938745265183367150,281811183622982010850828977440264822767,2562386379444690113596563889955707076411461526292867892312307820045067072820345288810469766787833334972402991238771646453,304683695435537670540369910,48373154565252948332036545693209638411228795257203054690059348799159541755,4035074531277259452212689203938540548639054001051601337671796541761392236402602507920172600973440662686003841976026800127]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7969033044678257815941949955242806015483721300474967171792184777639145158506727866329965119794703455242336737681306149031387622929367827832424311878511468729867051244845904752268871499325024362565823385860523861597864320905583337444645274305757290194912662451874392543790337058984189588440044609867996186934435032106464668495273227854569564495273774435107200965090841163129856300490715789391893379970059388543758548369429754881446928299457399991452230150778239925123826458236412980301084149132549706495332479982924818347029475900387193421065724632702092876170705961751995192956230288592999485119282003351251913228300264039547993652860416759222625000146406695684483854155175413653775128054401146473008131266379230623042899596911388517317074953026691459266550255790900192844156878888932618335568788361435771700612874943980835449139913141719156592367809346526885873031174205324017588061786500813570294829401345162065375310279515136890545206599488860012322623053646928915734724026434047299145551384780012490233608656172232991099932706419615185166615142814908922689173290906084558352099411769301522075734389157778346783252784386344129288235874911826716000997429435277510240467068363188290401655423224570769734481473367773716750263464563940923102042733054191677122152860694726618613248161796293270866623476902576227009294792039357163664533765145365889644705672901531056133794328346455190614645684693265908856580087896040954207124551399795309168700317173313397702179625384296363643302908509507904813832679640135788086765013882969518602448362580307379092826450827733541127001615515257406210803519687962329603136935319626216862990302130960187226625457814794943979693204837982507007113561258877749233707070913500207008798007265826880787275295067440100031772508208563799212340318300537935842550798777223590203092154442602044773774061014662551185192912516519160010332964678428892868865403667380619509284413668297638356911522289941547031187002780379629347811301551891865437637080748623747602475980053405670032000579130042182011894711113902857817222840999993177016785818583602462263208053271546524964979075163315101356832653611065256999898247351807526998617167218648506744562845704521117804383389116848181810844744459636967181065849750473761159556907950684594177443497110149239662258928646718893519580451370319683474458363642028637708689423991490730520619385887159897679032779561001831937852616476151661339103497856639067850199516758884374251238613561291549886251215795771976954641716802972537802995237925437273323268727813572955941218237180960955796667506498010777170226903938207957187766262156418277703997962973234267355109107799082617058325954459157179147678722392331837323059656133694723747245151243134265141569887504228216098446388305206645193128526299761274782442099035260933718947643068572813465112869434573054093264083843967022546410882875582854341552532656261921384304948328077076620821589060121323518942663860999679500075948687952544480836562821495411156326634442389711295499610677007885434664457059404878629070298951781098214553348841871692566699544331480680013322389103905629928408571537703304637007348857169131896200066624485606465604864478710048672095827378)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [265863855385767855564563582384811286603,281811183622982011441178835392545431628,12163081962518817783158759987986129997195563074266295967831,591068275460043499292011413349515942340585518399700074031379054240108304008539591858070915344384583256485338632757337,4660953672000123483011683283433897483727691580735020681357342241034768349387145368697598775706289737723650143,289786876145964189709578563828674338918,26611719851690145459447255248674919,568964071289077573609824619559801938931602978976158094500699760539275447186250547287416380817686317834346,18724284077154170811124863894354389659078342696732631043461587056914975553860180015110555471978608,289786876145964189709578539635391996018,4605900740495159024061000073376018562697020871539417773790783238026029811312734535320592789561175786164330612,271180767418438420582623332003373391989,10889969991806076764140751321109144437145938663923763077776279895748750890699629904192445678848394412675025959013623725960366082525981376816239354028,4624255453578553482211436832889435206736263707767971105978056209312179342734475812593503737133331396735279464,4660953672000123483011683283433897483727691580735020681357342241034833698887959608576701870830369901549560204,38182532481025011572831709457890488186697249496786092804168729058861636236380524852661087071671769217660004442572,2562386379444690082239589284925606992426233247123028897084397759016466580515279763891396739487009882086103181294131323380,1459539107893531380432374195663483001608624678684962288600826771133199438436075182249262750600133360731688034118327187351540527184190240146796176511365098623139366857327943978524551402664483644129499366197172311955346098114033948402175]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 10231766775669538067552560034166947522211597057471042769013988376914305749444956555125856311787668313261903716494820120194572598225612424749266693790659044271412038863766356493616248290272334077907163995166663023560629559480311515932267282356914920369322721696907285836449537357349652426019987288559492582024002323207245930179116791619204983525203363866045272727389287145195822301457572060871140842320333188098445213351620216002484022016725931653332835890615249133965412845053114075001473900290682485359998968035541502034919914663326809483473367589059044389842854656680093739303337246356849104721415917012672280586549310982680079730650979867458699098506239792113395336404508783223817295983065168850430017934254380258266098818675339830095550304650561710749060118331099258565372625185135356491563913505837009525481330553281501268607513976101654093469658386918864508035459567516893693707725000187662563391811825661793009761812380786083459528822367580504077202799299328758814843510739974465617030061450829949141738788927022580681946769379312959358667505000156511347743113640959842217812415983723086818715560748398939291603755577924135518990966779577797350399104403890327529103515672612806518179100285479102191868894297755743360374429511040214231481306214398482855762001240325834554660776428280168111961076455551472510765117701257108317912138444370950578702073815044844016054341055892023650438056606250387024166153309857260170133545566719382858432682439279324527190775186876366113273186293916433859871213539810688208188198393397503816754444994418549958913690820825126116501237563710867506727911859536863338975086004744150394856220245691154219515124590389438961496564247993547132265516232627913614465170242528336731319305050365714750122801177803063479070012668188232511369143042847637398328896839065914815080997442039606461600887395992816068240498549290488646571386882334138604132705071772292901092556118171158524800751876283809973023652961367977450573187277127666142287720668732755605120854123726402107684969964004023266544850753561736313047531238916826289076791157925673677901112922404559012843814601770455931404006430037479395756765458561237953272939620733709159876900629515847121643645163430219875421014713001123408277669049576080692662237315281648005657943536033268891119623354516989117972031937852185933386699044531113522960291821504078266107493278983243662876214546287488108221729282122552056597187337998875689372877061886811095188499121605740409253068684359974949457594014750183529062400605224341079330305699782359698701542397039288591414756270711963099927573990601560985226883762223173824229097004804593023584238062015774548441440756428079510666037883892510742683948802992861225200223696469878614943588200278437619349795433484199904401137376116047388747908934543145471562559644605802151726458396863618016465778272384)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11330150728913225265137788506245425946888708696,37484279975238658778631905355440729,38182532481025011572831709457890488186697249429381289421679347641845780946775093740664915670890680430629079851897,38182532481025011973337447725149509475408229645367637094624541628079651435310115119194591908405018376101064451010,38182532481025011572831709457890488186697249429381289421679347641845780946775093740664916880554495908996202996735]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 7160859771496829679420144529808032450208731183446748403151565324409550845009774048701442482510187770357666559001113027334075210166109401328992439531561247090334461957131922095996698611326204223198746050958964150979992892228987534300564419379470785433170083959339937263216333751249010833841929295574982888894390337026412144647853877205135292872488537913157685153021713291782114573518501713465152907105629855672614651138432978784405788029037637797963271031875851830827285996261543190713617024348531075102497331123084125092915053786074482616943605714536953065169925347142666019975837292385520741548437887061513837547954606908412960522070808726865091517771904087248890211321777898453123109375461754793476363825988388134184915045025997556791035743912932911617912061611494410477895669654159589386404591224822637596417299174483670096595388054618029806496035549643840446955629292474780125066724699201849279489559686450408852721020110324345423089396909063823466697615000378502611478846734700436356565840776989565959869553314440254089907214906540802874282487101107199836908812077350074395593957946395049359279066214947049802239158358782839917531113887755776640762646835989823085282533769055185099760985786432863006800853757843938372724963858986493679963913062528690954022927094272754694185784909815052281439295304674494776892078718607557380076706765166531523399388780048992273902079147741860503625216308715387960138452652111257968347053958477049657287330775389183178458699719595705102299567101514518770761337743253413491240724727081949961100077710004335707836921706347090982818886654937556169350921880110137495258404161612665449493417009016153237485980346525955527227610171212347851873398728109571468480698901259865165255005775795536663508019750379768101667360198459557829780911360389077976702967880913578796801182915734543497510662085022295432284087004538019786956475415763501114751107356528511910708379480054137715145257287989950786475357724444453171250789488281039934018988305956547378371794895057302304301382252898597585460197793435326847237878993755135695861409269895918594514554972121103204502437468458207699442236756395263422019536088111687507629194800630140103963405643758750513329840480932414053219149828815418194727846233722233078778496092278792797912660004071436435140246623058348105039577985987978693168536074643889574885938433702580679665694165176646656379977495853602042326461740753253018507795108650984844550464444527869635037232526798482250442026756726298935863031801228776396244495670228891874054095678514937959706429130174836242549843071175500985572809430393242396768108498486770646944094033324262441894520949599081376542601705777874451572962056586496679281311100456501982557323789360)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [568964071289077573609824619559801938931602976163942954267253691532564495774798018639843600550082316969003,2562254140634358771464986839370789701974034201217987975027913135740757071473748812715928302015983743177732346770621038070374477669420,5578600103277138405395407719009617018711637823879885463124739957314927648214730455592614937657911720153475263153988445231,4575714141275981034693186757682,2177973983284185192088931761632634967270451,2177973983284185192088931905767614252426292,1113221770131753821438757265035711528087492784926949439243975038785987377837760590551205091344112680182837,3248500954916242623680628401207,168166895938199380744525814365227361339,204715715884220399208252957143729349693,591068275460043503119766943536873374927982370186424824873604101927041275241356786928819109801986419606788153815442494,35374374528327423139978554136732737,5659251084710383312473243803942965182690835314845754004116469269504477619325657933105649364980862334904411145509892793413,44709034354333846604638067328042722944454849194736051131194101214445880568828874634657231968951469304763216368832229494858907,4660951431434461404517550328773756240756257476191567360570214275916425253404628631944673300885159826637825182,36030112684216229333836153569048402784310449172220794545969497303179770388385958506584843310600231983935323226032550688433311,4660951431434928700573506127801239526698512475828808551279913969499669914880673780305851619396740450202264736,32291161032627871301385623163085985,529528192921477708656367379304306918843558491832512911454793520028837531588606213815154487371069499983146121864422571,38944762031595994302880543442183344,2417939932029741888345698673837223467731236740096299953745981094219585722475897431977628462636967503815451737810059775008664421770694,69453621983529977247293044379858635123486691426262567659532205253423264610176158340741383510344967623,568963797782527026916339064617956917627787428229778692815308660653403052266973789879697673284267486062024,4660951431434461404498649617350303069206848092031680626865903056642922264213206687471274731998054478193468873,1604408734238964923575778960157139717014373053010912719,38182514126311107825754800903434895519659365015579267633291761822304005908664157479909709820233717645047188530640,281811183622982011441178769421579331025,568963797782567768633062054190859000947089545326219185825570389122457124074120772683290878421072806520274,41979616403328466981279719103559683723123105234805078780683687217908071310205150388746945336702750401385082273653795401606613,212690516347653798469094831807008253398,591068275460043503119766943537370698164392156828580207121750922767141731392154134646259573778879579103800687190975959,4536101270715826118770638824920,4842031312568676377557130801445930977192717556625740795978177846778462144130372061094439583987776048022461846933290984921,568963797782527026918646058038032131588691928731003536393454467947867448944049254719759254626231736444378,61845524951979966968276738483150140588204439302136635774489666975029437915,271180767418438420582497224612979156444,34400779243598298606864944455755229,2559070961079120782859506240529009671349726,271179793575574144163236001569347216863,24345929864197197318591192210056291208428340486880324539692014424666623773192626644448,253152766979760397786680329386043908195748836261436440830843440569182645239668845007087073,4035078225666517411932682289530739083444301306932851421411909947635107503574728732969962429370767795534614100443572315618,492563259969057305089069343270599389736490111892760173444274599091368301958181700114578243912479146382206020243006947,492563259969057301261313756046232798272009436881451574717275612798379381707282224546089257949968846869682142606108132,40242806535669791468534312994350565,22478465324016133055321881551819198709795574488538325801000324031080378750168311302101780577878294762238197208687678689748454,33055360824660110638552533315835826795781413671630800531900022596239493725248741713615331712704945877493438208406372801947111,33055360824660110638552533315835826795781413634575521509857149960004058637310818691252249644794385649065861092519784285840872,22478465324016133055321881551819198709795574488538325801000324031080378750168311302101780577878294756192239872983631690573289,492563259969057301261313756046232798272009436881451586235807514046821676792066502447542792829119906304741186046371306,4035078225666517411932682289530740078333674438801102050163725303062729750768146940816330725408090433907951861414423012843,22478465324016133055321881551819198709795574488538325801000324031080378747175155948848091401397148224835249584432328841733612,2743953286623063117104721869118554530004342588932901098754922367075241546286029778912120451267474405807777481998144218605,2743953286623063117104721869118554530004342588932901098754922367075241545189769702875310512722762355799929794870011602414,492563259969057301261313654190952718892836616964079483447853486307874631819795806389035057340859339124498689853335023,669741501052793603087434263608826733372912,4035078225666517411932682289628521783783621049235124686265360629359921037313318259628604990688915881572568123578230351345,1366734840804053956537292051786639048025586,60127351070441565095375214361112402132813099796378737306048049103916681641235462856488496739788113204393948587507,43486635129164976250902080594814452,329669314529125802308349581039601460725,38182514126313568549639044343586430335423855978167982405281212334165283677561903907388915675122547352541440615926,379773847114251171368630918269849561199620279440486320031398717358940210468378869220814544518187625615513590161105422173121652215,13720589425351938173725502374511372970322620125161726398284253002101975860153337921999527043386580088874648925669338747109028541440828920,204452714701770814861737227060070231114664973693515753720466092260211346449719785031350316655296149771571806782049834197066032633,2955837852689179963715432829407833251998466829499364317206012150438537232484529152641733729131539872422945968522871271625032269407738,1484751216127785373253618042256712306184869832057955835,65773238749817547737275056810247152632967624992252,1408686132357751596917699601809244249621204171038967213480533876482384977138850279666712369013941781815792045730615637045384577623549,37731538859416561452188032267952123007957708852503164256491956297008143645936303272411052000688817847989381113342,45286732065552412094026765122753300110195378463410152156214506292445654037483231567984283433031368470234036582884197778335231]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 12521767852623709503769401604670473777425216438766565237714782518329021671289524500399123429970344458433582019729881636383478798873594707631603599861118806803429205586274937971617879490742765202621361061975522950530070198890649675741080552412796810249898724258708394901887236927483961184902667279199751147266403719353617507938860656359456249162111493482694991377158116084383607677995346236996226439775832739232401443247341306286715977215843787511979101420835811690990103738616022683913264519096835926366500556158860660935037274857338575912298450276121922451604894788060017300894611210434156080248136895371677466763591301877064282717109491896480127117855974006511738331896168403105273587469628613428752591668110572089512636069111104541555410485265649086022626580125833758648179085660985405670629771511413903583264786312185155664518369906853678285392162897935981941638824247459656321102730136056528690177474255207371937394937074388756784511992040116806787148294090426016272435360014053491252407331924581221989985031258304520793618673510267419825954587081450538693418931053194258014252108602245450628012599444413365825220335707604846687810118345934894600145271296602221653432946434821293022289535945435366335292098550819920558034338679894366453417113838790506294832960532059412201282628210768456604156377046525190082737947668512751031182967646407979479281896169234190474968356762000651621416846850583989717595746921878348062813853791960445997495157397763191345548270831753815871640663754169892073903080204962532567716991893799351395280971522016381850442431234646215673188350025976208503677975801222586221082340328359495050761848964255165622121533648393438035304520063171282659531341939978169959740878159254743575819763447153101661895508516019181324890060156318490031102784817570493364597541640835510520691078983658158635077341650601182845261392277783426702859278355425434773189883824524796985905288640269275968055575432338626031407800372720991374429520011070209007669089352080620575589465561517492913402033813787261582707070810888799955829889335208140216982165316500534215800434414860605361399258193487278186183642480198428197708013098128102158066689387390535419694163785749591090298032160191058744054827164767959774121030027095726507240966998543328353571935669145651628295892374097095445728637285870980036706656476580734556183102859701818226600475446270270792405737563711953612704286276540500104763658431598053512406518537539155731710408022275497617683229543737845000199704740813362434026038183635502533876451799909244226529169513822423863230987849955223636753147953944381105960596800911929178240900862466324624563839041966004615821146526401917140197616814734990691226389618854717982523757161159317087861320346351511776749557498120845300646316863659675334457103574030283836057351553435921129865057412982036506388480246486848707177727085944546362112917210905965762416480921325186191280838090654317553320434265292451770057611521605118628194380033338599529973143359174531030273439106922944892022281863944715031816075722384323618823392033422217989598)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [30902437375459032932944376145585667518346463568681295423916881307535425735760205325824,181244044937473800445988390233830422494896011617793,171958756391327099233117627173980010940088399785030177426822982969041134904623856345984347634954280408289351819494598840674756098,16054300282253033311880799049615516674162214277938067972560795263595571443099847350697613451339271,14317775400160234294262381622154342858139018768,690804152669395646113959841243790017460287216792944730955278811514152677977379277666780546405179966144268401065338385,24989711411647998040291584386442771,492563259969057301261313756046232919718466118017712652607073081324114553733300421398782578007275399075681593997764132,11285489353472046237727025467569829245357663855,395289857840214197826645592330777655028621534072258478136713113804498889614359884950275774003916972148412579760907899,1408686132357812117167603791498292981932706776472323522011552103509356722398232534875850378378013655201134031057429237550487317882501,26043871829302539998677888865183394,5890273409660286168843504398200377221435373362111828973976372963999727255282649052118525035773273815134611232,13986412194955513687214855033166425224461668657114642589705346807278726536402002099250678683765119270161458094587758917700661684859293686160817727274,26527433132856405980778698777292355626003310955228047682493400383259222288951418974478347384687932271124051180419701100619625,12357666999157674951455672337960956127146314925990789489439200653025842974749951291121537823704850779765247190653595219705894703896569707,217312732224359677794539100387133593480269130822099326399073182009581324570348540590804496406320999145306925060717766030544447414,41980292230233136668942322584834170701990880096161337645902469923764116680508001958898715933040941722029195716220712757864377,25078353973484443298868901994764005489368791598109806133023992543280978753502158878876666236214874677105342485733366573921543416061700033,119468937972227858128718153685801590916277195059373752432766274687813263271612644341255041720571100054755762513724803905274837054051414288347,217312732224359677794539100383578977288219123345228166614985935939659548991099007724115885502876009664793726082649261520088836092,62091354198715149507150009664706154165068978537899537846372877391587702854846073526432070088728178453977593669081538229989058370974276054673834347793037709449701375]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2087006137032123900560138949626616069829416845419885816915259939454581619116915360470334432193115887303816332373500866524755015579710146132939492039033615300485735860595109100552868340412368010401929218514849184602129950954346707080948318337648773099450423323805492203622709191801666557854385704214907437502295918266934035279355843461753494145040143109331735094231448381012883882018778391806649670704425802865328747335045698102354677425637922402114304293748865169796642851215849249600299589894370939361335067762100135179097561044185009662640101060805893207503335860889099693051441498253708366757385391381250869821200734462604366972887283731440680323736783948185035687206267219913873184108375897633353870852153262506791180871696397604670919707029503458913681446733434132423104200198241215774073042189980043650594972257668081968130135184202297736437780754471597842725641257552414336034899501430110553059315190143938847925252169333797714921271613764595880445313525912973875468310884875041579589388724291444266860853513938585930255311405059061549564809626040405840038028230342889774856855457964858037373070275034719154359736655308380668845601823143942539436786947316122071849028583003948908086505464206941615089693721002002728452745761448653374264852943011011419931929393217464890545744239961275378161944561302755084253921271426932646882156241869122002340212852066087398989459423859901454939337444438798563855323567813238969294389648004256815738303303469329111376477423398450990663716979990246755665624343395509349290763839034556579635170269434347786132723099508766974735333118808301545706679289522642410338143315045610492329100997754186966463295392610155832508267719363900144612454082411598762478635748218934408930226618438074044503224381926051473597015445992806343414580990370701349010101284057705651475677230272734340744409071938883102012536716138087180744664622359763016758255127896019414094220505081539582064131708463717531941655416732367929062269270232692665179276130761801484586359379038662669937918852190529584164285622508103695601105127239949928776435388322310236680104141726068262257304135159822730663922595239387015494463221599854140260988427265523893384056903986226729217781668799212375432438925846874812052658205628359479268102180154727842694620223189751617712765177921207223312678671864612406086648131690871373942962254789024832533912671891234002208015694171907818810744028245842420836160424666084954238859474695204395836834615709879818962557305710454219521817128735954971839493589838717847787799349966390826279793556514133278260542189870748155842847614896619161534587275919062481326989613538297630020374366263331597528564482742533377529343622000424859866372925442509381234766965862902700533111278988775619729145989036951375113720170366553774500243345562043164342097824192845511480080633119009400564400124868330690438)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4716002118273369611936768633471170299426250214550337498002055373496125895451122480999691834179533133830006881,610769278558240742726073345727243640632751561835621939731563725322627912559473468293537396252021893939512221909494250,87771913553182574642352825376397031856823066744509545459997094927156865422837362342755494585478261227,397747367876048603838523889,3487739608653652329625979606014015545045217865478074752145417270655737238530933344804503281440092534088082466458184236207326209704026884646059738191560305650175]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 9483859398932902122672770469828825268639074306225653546526484433403409946158171310989059886477283735907449742735554247689781190399063758285679789521970082919290156663572661871933378922851188584626149110153589718948573239672923210977329984916413661794335925833350154649291023639586070583627831382936394319666966588680519535512051132946732662235207459144060390096211734248268725896873667120143908741581382150762613885004937629369242917971056704215647015667564432587140736940842333326654605168648402231091629742300578143831550955384135078585255197315010192410751328788216049412545126380619659296277604815570885164655738130573263338849865086072276466501808915166039717272030854625579240048993124755156706049918225640831162429160509379560325605639932941470682466374636096067803416000374882624837395126119544929153612006149076468165577410140054288582219661333680462612582013144762961877857907769722356642400332983435816189694875657997233945059972538011393833873803052232615573776770179186626203195342750861035554561820015957387324967470377472316196405994660435630734748449081913359850492576456694606878377959172448118587715075385662408824606543434895742401949929337213813179362980274241064675162936878966240801747798993987515253023679904354514111865014674394474734603315321111626530527072088575966296131521635987599864570439114634275189980821889222326927813097272829467381931661768851167656410133274359167010695696733879836131518442901141107160557154679803576534309381582783025740991252034307609105623687209931098868727827197800989764007040422039827293927955870879775332533132112015574668307710848183326442472726465551371318277329878318636622009862638669834830051074515970989780207852486746803939232844778690479491957566966022330133679320956764407026569363680749395123282695982480373490515848921923285218887011432922915757713696767687478853868551629561990062580726858403564927724258989670019473248639964669592965124108243511267676671762244650004895144403832330652898365733213347590608704379499303298425401493816738335548469388605951970690277618442844436071666015079748603696544821823591329817010924337988355844274047530519458125536915465909290970173452779412880576881370168950766814931949276025892515185832586747122560479060341915776065242599078365257090802911364590337917250541988158781286779192758905717273048070413393007586388454070428801137050558758707462293561461328629257963836607765875954229102811376955068919334680659303231123615854909973761115066035463514012992305210576177915584836209813321892118133515597663977811280441855417034769080627609201077246173692477423080690701082406178889293369624131770219679457591823948400451983277823038693549800237500407316970775219992659137738021276270890699558863469143705002740068)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1408686809527141189641547740096392736153838907719478436350723746541884309531271357106480821194625947577613812838757936451244225833478,38182514126311107825652937665333682742940953538300280299950478434438450580068364955935204663409822430723605375582,42062248399427248111192675299991110149567426827479952262485764374514714521770873747038711022290963466906623409939935981546137,89959164277965586566725327603514653222176236175402757896422865533566818422036738265979007762501315526,24831597087253629586321057686762170936185157627622330731150297294511652702681902099399,38182514126311107825652937665333682742940953538300280299950493408619520367201298324416880209547259562363956865994,4660951431434461404501634163941735219163904784241114360556912649629279957028530618912907496004978498143890379,4842031312568676346200157498163306183472779307361709694366503490100179677315315231185992375245299610540425300747288161228,38182514126311107825652937665333682742940953538300280300171196711746499136314609938630639275458180576407539788750,697758215515132980922342499857127602577957129610942915601895795667,17200681789551288624370806341872600,38182514126311107825750720365673039540523463742111257553882201459860550372842481090403488711723793555414825118686,38182514126311107825652937665333682742940953538300280299950493408619163533498056022715214895066414096113312312291,315254232121984847638192979936633155552604862348059259397608555278821034473405845312303102207522510251684217397292031]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 15353689423166421575282174729748237643310074201061677337612069735450543224495091630271613162716304525864795586434200604367601492839150754133311635072604185136928874652992220335214918624934925726427782325115242277356775619415246615271781036366507024594982586686922466949964858917685883556598204827891032269596813141264340980262608233776221642309604891897718158723098341417424354510955564112059493031116931304039604213581367869661945908477020263169140521415143138795687883150586289430223503985407864053123385326719051066951253484343870606076639762799079748378483363856058238116306398730112654385564471999708867040679694702902333660791986732135883061199999219846453496835437300926781114303879964798042011391023664229649126227366735660211232461873758389744705679593578122779259369691261719083199357334553306876802014475325776467489680465137128109580823627157211111123101588542473240792333936112308755875121211799265236102575528275110509277363256501870342582155092259817475699407839371802560118909250589848009496241561922060867307778529647340601658154667552533678597856963468794734641213512528599114940113750518261055075048240504513189944152784704539812092026009377893942886699399508047146719503385547757612125102132159128025519068692627193558901421294601217534561149784510764290450877752688604944562889876464598092969168614559195648678773187384664456594799945783533097215645085753646447586407165275497869211321257397095244099407059716572553308696459102886527305975116000874687238296386918072905327023875476492507648151957310221463032899665755023294467292153790971635745617709001783784220911374830126440450382605770422249637203999453243004824413693697396678371390979726795942590656733652788856141656559063717962972085632389439601136822715956972190658701220636591445559522493124791202855182684629129979379398228992260371412457375213480314493179286580490460203170936854060949036272195042953512506652133604468010891183324902822168159058434871549307588175373709333700526150120992613850190323283291660555482779294697892155506888700329595644615441524801229084836117186471765068060503839217289294322141767037238109514712854869538637623083846226828175225470289548198329587923730203523601831263542288342772111849351190068367293128531504058367129878799969513232453660670252735321766076048052877959596303550905422979422549332762958429505226038645402063005100738934028023182218221286540323888244061099375945367249241428509604441604045658196426477155957000729889091357840363527181055824829746062331431885008492674306835242209738682642338814709769543194956622541361505985907010609320538810224139421586059142517067296973888891050382604251587930341232533529869042743046370009125254410356771400201943550040942538751284172531077133954195621475073777747599312924929268468164387596269834785166629102047682329390358445512148669102970067086246830408208200)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [32534797560062344927824392198827388,492563259969057301261313654190952718892832093614629927900003109309181874295182395029129020069184015757498191144136061,4660951431434461404498649617350303069206848092031680626862909170538849909585266399467702762543203470209559961,171958756391327099233117627167417457648371771411637575716088889367593256545651803312651846746281204770244880511927868261102890394,4660951431434461404498649678088361391748953204076404645692239304233527815285806315406878483904473127601679773,37731538854935157956574253022173393884889194250923335988002486349339692074258227108355793575042071495450989702558,38182514126311107825652937665333682742940953538300280299950478434438450580069694508449543237709453020939906297247,4716002118273369628233056444147058989573815721825362786413802522823615900540246075834742232286226783297187232,4842033775645038887749654505638296271972704105003139905014340973297792083797925370839997523614266214857634427268092767649,38182514126316029273462174214796239443619798054214279343119741498022938449567720580959179652265652060956414553506,38182514126316029740709338322495319967530796278803804412461355763540731875483072292069744666780772378479371070883,4660951431434461404517548507447559222195447159410049049334924390579611550280183773460945865256623145530535332,41979636580850028664814951956557301607915081759909789890524594422017480239495683800482636799323899260805140032274847630470565,38182514126311107825652937665333682742940953538300280299950478434438450580069694508528775027739190080557432286630,568963797782527026918524641232268023521759462361827066461789317520426690223971016444150573108406410915239,4660951431434995409426662176159463554420334024787518670157967191420289677357546823103633385204330796163378600,568963797782592213064778068023894222295350457864151803446294380357464757759513025258888038461547007290793,312791155722740595307748865354413529030172291385755896217194442003411110848113035873866501326595167725362006884199850,312791155722740595307748865354413529030172291385755896217194442003411110669690738738005028459119959498527117559311787,38182514126311107825652937665333682742940953538300280299950478434438450580068364955905488055919287726733315386796,38182514126311107825652937665333682742940953538300280300171196711746499136314609938640542795772463618606732783021,38182514126311107825652937665333682742940953538300280300171196711746499136314610668856809756319486813727726087598,625545030881888672430511103623504390593896737949917358337581733283889943975708462767714126869588581803424144443944367,36030112684216229627408459186137999053434525214202400532918107237468369865685784564968808648598146537852344614384947316239792,2562385147680690956761078704983355629815171411032112301826068016968511503973330839869250430565880521074268022516662513073,656327848222821855487348414605682401123602348177228396343313712492902241707080472640816626240039220539956507701259698,38182514126311107825652937665333682742940953538300280701954747633801776465272600372179015043704683669598614171059,4660951431434461404498649617350303069206659367468295935052548637016412424324670451896644556332187553150119348,2562385147680690956761078704983355629815171411032112301811256467181985607221277631328011448916261669679974059376537349557,625545331550389955413564287063976166741401242790046670038934751698773263530219516462968270446674083901919512177520054,20991059129800220317786756751223649319445884199175064197441992238569528123037055112465208160521782494406148779169186318495159,568963797782527026916581972340042294450840000455003547555146910681374550702719204034411668823201202417080,4660951431434461404498649617350303069206659367468295935079491786101867570350904553328869997342919689689476537,312791155722740595307748865354413529030172291385755896217194442003410014721885037696677818828230433167708160962702778,2562385147680690956761078704983355629815171411032112301811256868891943821894797458839478482218937864045609869224913776059,4660951431434461404498649617350303069206659367468295935052548637016412424324751492399748818993781525436280252,4660951431434461404498649617350303069206659367468295935079491786101867570350904533524247958429942686110821821,312791155722740595307748865354413529030172291385755896217194442003411110803511545476642966031954320471284601889861054,568963797782592213064778068023894222295350457864151803446294380357464757759513025258888038461547007290815,38182514126311107825652937665333682742940953538300280300171196711746499136314610506518295090528700785139478801856,4660951431434461404498649617350303069206659367468295935052548637016412424324345903632425186756277799550561729,4660951431434461404498649617350303069206659367468295935052548637016412424324913840808260860904552896183512514,38182514126311107825652937665333682742940953538300280701954747633801776465272600859045980841688884037933389163971,656327848222821855487348414605682401123602348177228396343313712492902241707080472640816626240039220666066094702833092,4660951431434461404498649617350303069206659367468295935052548637016412424324426973846090392266998369415704005,38182514126311107825652937665333682742940953538300280299950478434438450580069694508449543237709453020939906297286,568963797782559620489156716246513927164335907813574979951995725377454579512323355158091825074248072932807,38182514126311107825652937665333682742940953538300280300171196711746499136314609451832995701379744547021244181960,38182514126311107825652937665333682742940953538300280299950478434438450580063712008883133534248576642849125281225,5003421929949108164411992848197592337751546959185016998053358718457417997816545113165012037902711592031680183139597135306,4660951431434461404498649617350303069206659367468295984125335404516818416170971635985407254126744705716825547,74556796699003996914783503854978351626072415317299254497303175765520517514155748772238066136727055476401620757964,1329276535265306159096272670878221002308110654268318163388510283508466016453154900737880440615730433932663256444493382809195176801482387864268238,4842033775645038887749654505601625644355716297431265313870250528112116222454235905387676840420967484130982084247399017935,1419778842146248542591106998299922215794692943334299264035414545861594783639960903468045513985385194421330285422139085231777877437904,4660951431434461404498649617350303069206659367468295935052548637016412424324345903632425186756277799550561745,5124467356060794514745731388903322179102156012544736896885821418663764822051928306893399104070886269174737733096801676754,4660951431434461404505115426537314555920679746998376877925057794961972562776259009922855042424989025581510099,101234008057099673202324867792576134245593683953144454610918769332892179276639917162372069403519749972259391101215654241750403447427042487764,2562385147680690956761078704983355629815171411032112301826068016943991575684896645294187772362587243490157114407191162326,5124467356060794514747918639628108672289124095919408705701789194002917648711840224494338821948501881814903532361435164119,2562385147680690956761078704983355629815171411032112301826068016968511503973375457695195595246070982248986185448145661400,4842033775645038887749654505613851342933453862181276401371180288544334362617783338484646397758036746100977374260516466137,646477346673723235684278654580646497672332413359612034676326639141840811264206169987963059676317991755864437705256410,312791155722740595307748865354413529030172291385755896219002443462628782560174654154471904256867508499101087135018459,2562385147680947833097043478804175458946942895168904036183784861553283985186095620738848911553954763741328382660452658652,44709034354333545936127823452677004955950434746966607182154305602946393320981700298032244453211897549027076363474101591977437,20991059129802324740475407588494084447040159904792178028952685112073191238084908658064582899642169521782455425258663096462814,43053832352612620697700245514339197324454670179105335350540889220019371652360043783695732790881190268114177314443221987864031,5003424393025470674606977209418667396006220944515695496362698460036946283649134542763724449999926907608953353804183612898,898207095201895988314749727928920027288229364645938585591849343360092002976933976787252865202425449000445,60277657795739090421960128686043884249252927494539156409845418960397522709358433106285706296766815477795714608639]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 60540821106615077998818498557262368516176884563846423723779682026137878270009851790527298123513167256596979772500777708844179955920945546168381847141283238674948978484967254288848681151559889311518276706893628278706198754348792852163725284752969149610606515129696385240410558792994825018588476557040413650657063259292824551666017783699594513893123510868613886883664449362904376484293396345157795551825048295862676370304061557859321823310331614531103897994822157063091031071846625385287843338944179683375229935872732479447912052209961303337150129073013334985044141169814461865665511706808516650091160560979247622860109933643296919296153676199565661386576730607222669993747721730487616431335359725992839954505309575233973205702381353550788873781508828191481131770497218218256074639187169969730642347173759860724491293780722570998229578353294550837019349493751105291056824986891174419588964299730129614638373711106623145972027456702091010726792337700406524357605425820131996113952407013369161184813819189966540771275298691839661744122601286394090611012268903543572156328724002489388748709676039332543220050630956321530877370198032253124849562870351131031415854825853474158796885090722711978273383786229999492391744406899563717112136131085432937039851784120847408812491012392121144074513739398040979048780821194710104617921531580534394951920918880250888442320932123174916872758429601880629183506422471082169501137227486125752594604210313100632243765565470103324948565714225586811046944334183157290860699928920660302168898092791109914071767173664161184359936200671346991402723814974529445352185318204979777403407265346675917020448531336434128843280760086958272650275322557851901224304322907689259930223551220733364761701576979003207388556861049084644228929957769224403794134462158837436710714475415658541694032107880769283656620092237757532633237956677820003759642198872882411951717027002017525119113791721543806787040866059478371927140585480957939311873132502725713979919883798499839093893870878639393510756438478195103471672004664436698091545830429828235898299308644278051652254020105548264256758242175535470852491656261777664646471260451427442922500250456342613563800611996334080884697942189134803492901880268678645215686715223428190768576361842048299222686478930840533057298416723597578931376227262213000165885463841134919506669489896580326571585802841381158920733335548056643198308894416476058561606759847015314274456562338259649306335314506900940056979996811357285681933504678126647346639592008922659085046459341402649223817934496229479997569316579441314691609163204271017937844250342720874963812362329316487643188439964843697790666220772298415183070517817532310610779640649260445108704783298618811661371630875000466889551955822543647141122734262446408917455399348526635104637842971547999789688547898637223168831766499134270559085658323989298341182684183087448528174982439654560975255863192270023515808986250753414300538475238781852612482215255403321590931868926480592949470386215433493782351085820276595108294404180289850758056512770442165980975472547605357226946738773947215106117544755264526880564)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [109644420801012693886077847647573245510354761053441669824254800991256395414831121574990626355708800573,536890516940001090375127696529254612844458979153477257709788910331756618162997502838091081279779855871281326293364287,568963797782527026916339086853658099999319520769064464033079915906862118979727108088350445360312544767870,74648409204484503096117812013691303664704050159150270841442471288697147427641106803414415523339939834,312791155722740595308516526441638781251107070873307436453406429750103326205465353397962253962920488678810936175341565,11539956796275610033906881729881594952752162701641509115035915562163142814089831324872555196725605095741640027514029533561034602734268415]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 10967935079215861092479467304637930924137375374040715318111595585691358702165679333896374531898851129200823981960656649187589733309151409762578426393475131621399790814461425009506071832518785956767396334731036400508544991734329409296064783721812474513368189147351361307809217714210736685791431589825908100809092446789969016577431792377621569353241689907419405402340508830035383608234820944734274054574674799398867662634494492380372851882030810591168629037083685331013441137978170600236689764622583591773801579563805615557225378845754640546774066972567670229914198144753610576429058025524865525535034966785455377833152163378425168123988961562217724874009597511988301216750885502441273316965498586438863420007166533933290541940610258278964258807597919405201218995933450117926262328145510988370627824478831932528678069338055220682119308777970492094839535111713865938164230049307611474200091280884098463553555336545916310612458970986052190383428043888178652189249615069188950144409908949618359869780047633420397416192433258400576522224204980959672260480048769713751418659817166582893088599470337502501804428414031547800435373320357612445890100039148211130379491615805284813017600699761044603552012290692764486289337015143476475140657241657553065641548849522214147407416896806684620782604023110264145927668124808639503599619180036541634229500226638530704476334107200941708050944047769078585845211407948860336026584644159238991958833291331524784873574964589115533562011813553368359883675843372281669895792586070043172225366384624929732403183404157969360876309214058228889585528369423409294414707748687685772533098744484722352169857397081561200890722211536427774408690974433740571572491219019425684350626519045259845344001104826827951454117706606991419814144077204605963534918941001520862432326101296003307319036801984620312310544063918609600676131046175505441643669123821219058572305371509497702859310002020700126721988673338647546624644981297657173269355262901179851622583531923400547685632800717643229976345462404165643523880784467093328542665038869989234943113499939697154708382234222079951284963242788018758956375572463926101257393396318823765205436425279037705274409158688363140159704606590933610419129995040249660876131932682159010791016015278309471860598033358586486822461856284752585289136866572375125194263029080319254789257496034595059783243963297993631921550625199651898843873495801131424708424868471882273711246561605120729696397805832554163078809411284691629044543339238659891338852312955896713687205742314578984559650214365114216662376856848857162710215254185607394974498510169498284028371093882258242315617821824852963108962845532049269619988589665500400666632496912684863589021403894004075860072195465369843741570595920741556997217477452106562679548037898014815672068076554136254976777207512622534617216722839677194276)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4660951431434461404498649617350303069206659367468295935052548637016412424324183565117759395970249211303276588,568963797782527026917735431994801321086698430962180011905599973645541975926691490641665665903733948657924,2562385147680690956761078704983355629815267752764345322264991750581848133725544045347422927975077420095999836884507406597,2562385147680690956761078704983358613876169718919792495929911146775641984087990787337022935277536452970267132395346047240,312791155722740595307748865354413529030184051851116372346800750803447893136009618122263407327959907130361777100009737,2562385147680690956761078704983355629815245520683211757555470424952726465647236217510367124986781844239870328558732816650,24957425206979565301391563956975481209838813738831273699339052174183343190110125149048164774226295342098112780504525785116939,312791155722740595307748865354413529030184051851116372346800750803446796875933581312324862615909899282674648967393548,1408686132357751596917699601782366218422171433592593638453828576597971312640463683871559545122122515294264981288758311605204508848403,38178544582784537482262239298909988633265256785760832422889694628732134345634804915083533101635689004056214818087335226356005,20991059129800671293105179097585138873092257252397165004405382002880036199420386101902557400533339420814864260466434927341898,951960969014163296330775380463522356916117377928772867224777149385504604468012430189976108321863857451401,38182514126311107825652937665333682742940953538300280300171196711746499136314609451832995700641838739882411929994,2582562669242631361611209362869689490806826352217524171443846972529346089939721507560418159932142534208533973892386107787,38483182627597918534445897675876968068222418285166563138756778361786568555216113616525329285908748962181863813516,315254232085282148634180793760785579490660491368568849538132605218858723227668326084679865143197693036285980032741773,38483182627597918534409231028303132595059064840842313695089910093275766554810424293949380476687844024891327230350,315254232085282148634114064537268553619515245562629103109736681620785653143752245065307338670270710194313338390950287,38483182627597918534421453244160954236996890231727830036507018439942202699509402070140508379885912383626433114512,315254232085282148634080669368476786830548224726092151782760603444373255129077058509313198593551725510503653684916625,312791155722771953649452441756831237741985578396441943956215159913230158915298570074165922444543624617787442398867858,315254232085282148633813662831889492415970909074940253295956739441515991504728168786578019659859201890958106985345427,1408686132357741508772499889251682690270510806210217818923236372289012460439091209851560278757185331909841452909016497911392769749396,30830530399284352993549892046991766,2384782972323339127590481176483842562289096438763795187614190041523343591833938742002535572011907237915925824763740123177528191103383,2562385147680690956761078704983355629815267763620184985574588580266656368098633182253548424203372738364859975695815782808,1674864454005363498590205476335969419845652858547468424256000567226849532589811562634704915402134690730489441010708200787777551446425,4842031312568676346200157297881928492942870895661377026632645899678368155530515838885706736514998598464780735874701832603,4660951431434461404516555075216907846931612049363427836540354671996596834393530541822497910006206825412800924,36672904358092898409111822608216477,568963797782527026917917557203447483187097130515944716803097699286703114006808848055078688180471936954782,4660951431434928680203146364456378664014055591735026940765230032840307408519269286762038621763373388368294304,5124467356060794514747918639628108672289124094109715599602529044427225183575905934658038440573649163958848380687469359522,312791155722760753558643079775195827153679996225527174136127997329276336484910732336935719280876711779136539522609571,4660951431434461404498649799505167155194425499330635073468136291714291835665769924615144057689461599991083429,11539956796275196863837010860630399235361890259806181831059070187204606179605779545328262906049408532463756706558691575770631601809109414,1408686132357862551735535029580572184137428085169959323979526999404851826545728462549288595576656315862401221642632284640084926509482,4660951431434461404498650042338778683410559379072914442298854001409869360199364625944781284595988345754071468,312791155722740595307748893874907340591098283988097038144474550808200572477518311703254388070573096808311624940237271,171958756391323404843309126985331423087244856910907916162341250650943916406575807405447374805769406085924620649478327763069940223]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 64470182902573075608794112399645515832333578744045183204357268209341122820106983725325160452898813527313515611603497911325992793949979133420830230544489216954048356852135615745754988945135598859007698355030153315651640900046396006095274243314491155798416495961916755705756383274093426832473875353536112406117614859019398004465956341727009586455176986710530976817695575578182297495285134859981221987630068612928350910264779147841804326002915414830659335267486594118308054870045795751229987451767483403337283884088959364708806620185478097248012512367387146048581595064453098768897485109708064731107073600452179820296894579353486589413681099593813410465726847285705058933941171009498685954408748222610887836891430711352455180827122338391255401656663801364282779894716596167980513102810617056068393662445767194196078368494773826720977729776860352521401080570220126107762422684799049293807926044311586762444535869097362109867683860580213609630419838641244488837814494780817899371479189500208642216773867173125195188578806082398801680186428895191933950396740451902651678124644017823619027840488211980698355413108593680959234636454881175169140190498588911273142342106197607235806588124878469872910479524131118814098349615333368684243776712109430915292009450397056655948563887448985194850381839614816584718070708096056072457319963279623453604216722138998374728437782681766177156296919871450581508299204936825231093922655995806318838825398219614792716299972051501215744377796631630185175181652436812018234789537179336354621895931113474973710197738732675210136750799096874534317693245728413111458696377160617735812886009907182257563037681591318282597535921122361072864365331083855067567305136396823761716677949156212807011043073287812429687152264704704467920126097287779596769227840397710869207334372135559009699942246724473017674996353709916904806075718171766229968961040581835085060051699518455403300028250778723350320326628227147698902857766679933701936470091514005669623912285846005644881288046947193636753424500744787341860047531493952912211018732156451606964009073338430766557698267945914403135408441247121965652491407379293880833075916178273758636992513743911411599652182997360286018710627542197897251080528574896684423940455602635622581974056687278434095278289206306908913386723212191034156056274439209376332244836009052877375766109830010121409995066803460995765504722985938047790631252327716654468201883147345345274060199185381287323482157956781304018677066999880462811281370721877374422564963040044732836704527231414809943996667451761492330142067337285924271043752032861080897571176043869533427724632536882819917307137396231472720648449617584608755356482219846300874289697526992362072139958410140003258775681746699755673401393195742772246780295147184992302413155302205081262433298017108144421497206944116254885576779375522996199159178398810921088111647798321105168285927931577017628836156896863115942576657805356499749952883462322695768146226587202971566613749520)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [568963797782527026916339116496432944752265546391021486023372435902134865371339510858066830707221703275177,674797538627381767618104214656603548923379344521641956545391113801223312875481602750184302544064987743664899816010415,19807763923187645660281550058992168698103746844176401295016949528353655888760665726102593041199074895501281183350323146846856867569840820,38133128897534620452414878149980854,568963797782584064920872730079549148512596820351507597572353850515941101109480686684417639553714316489605,4476672895275012006217856955271,65538393181152476852432580142731216692819883165959936878619661644986983188158044134193914436685349151849446486921,69453588596499881215373420973871694046360970914835939211590675735178907424008639235298255232437433226,36030112684216229645756448114192074411132748398560530737128393447207352427379443613440218987539135097434024260459095778243467,36030112684216229645756448114192074411133051970222239974412945417479321642464334729171052887905170722394511465938637966914445,4398207114772488970429253920189461710459877990090008929981730584175416917664455871106149484874171006370731886858601608078,4398207114772488970429253920189462208390228075995164658780320326424192411820316105553733448140576873521950691638670111631,4398207114772488932353045222226995512151228784135391192893575768184429624843625066009041418523837858261575353163818578832,162272197898112587724536992516696147633134983844016429669492212043703361704796934967840895128700025922806497302747765730597597996724867150739,162265202058753193249056722519314087195814288851080462489043625320433280125502246559368046482101053783035116431293314326735151656133917258645,1670785512832101470767152154848453172411278723149406711480750943948130741558830172079840645885882581313183999968691497025055421622784887168807830,24957425206979565301391563956975481209839178004078096512794503081244968363490873018424286177786211531318271576218781217829783,291097155236852063310825150870688460262244276430172560567682475613368697488660027573778772104613669298004514470217625971365884825,4660951431434461404518543153920378795700613807003640732213037124607974540410883417547173525538510179596874650,4660951431434461404518545096663381578148635173154230178720346487502350869815612867159724200083363910868120475,38182514126311107825652937665333712387527479302506210213487929384683202071346672126504315982076131711245644575644,38178544582784537482262239298909988631275963840121685854268165636144850985232980311894142231873833096483576830037201724224413,38182514126314388768660842945986892107215176472671304987276949618901098117515725215043645173789260718290600309662,4660951431434728411047173033733610289571598290504146743852125565161369303443712900567104646110381720660456351,37159692092101738279995128829948832,4892646137836059539611004154785,36672854840491326939714692990677924,4842031312568676346200157431409637238991670260344744485191181152443560416516718201319887233131247406267404100309509845925,562243742669475871931671418892367515674610913241772705056416762411433624081962527030815081904563870249894,312791155722758513813900901976953148548316867487113639468392612760946910305377941154350106842649244865793668421890984,11062487351322253089309488979098307658351162282,20743132854905250953994158494471947678447078941525370212064008075951111833395270182381319068513364476334856407470415711318955,11988910852249415854379588503682131412352701815662627832645861117710893985266407642766831485970447547187019508017889335367135381848215607040727430060,4277164151737165103412195802998546770455959777095849857806751680099893936533301858752290165348934435041449472579562746797,1366734840804053956536848591323131523085230,4660951431434461404516554650258087672553377785731135718895593843970100791738010267988533279620894436773442480,562243742669475871931671418892367515674610913241772737982587239042326262415270689438828322326514154877873,38182514126314935581342018804338619450051596036459156589587103800520701695108845915910256674002067376969816847284,4842031312568676346200157297881916556578083380139881499422659362336813000772247780962223112698844988909900830560416281525,72302195819541116548754269341241039412124097944152355040337338942935940264218551056849609906629559659817548755897,312791155722740595307748865354413529030184051851116372346800750803448258511418950848074087887581954977020734687261628,34401264517302033945717974477583294,6344158340768627864252834664661924328810825315273441308628405285836681505591946177392228829101882176690712201230883893567286383401183507051408634817,291111202706453293947034501141006907055496723328137246426013866385311522591264547078405763549545599240781929057297979404491797444,4660951431434461404498649738796764273140392033097450485233170459139078115286409885504469472189975012302762951,116206172975361729659195354328926109606414269346121307133532112810486254412429249344661165886777963464,20991059129802174342005674449712218637119266961865525519518926407230656280767390906685132850123744231075312758655488152941519,291121297052634362819298826292182234065,195416880732117629594675019385845953491,6453643965989900291481896373861725363270005714683782233647626753780516393179692976191136916975575796301444392231918829773186779838751184728789189368652801094642,12310315279096094721188851323352295196032304830208832025589,8378084645717940347893575787436886602419947942148370018283627087594401652430012073927857991857142,3291129292574934541486481939609825459856829660866622847349493658052832669199393317889383069752750847741548232854726412983077101905673521954612613275396535596190429545083903]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 5890222327672226923387147933426510729168482186563797025433842573286607124390075094720209821825396191417375035744467662865683126932735980544178331691533658501061690574581834185169108014212549659387197479919641790969465790604336731325334920528481710840333909755104109895176763796662007835675776472445747424462769088240598055381840854535643596689462767617514875757279244237122481058351019590100016014978060193663029922978873481550856661897317681343531459199300468011054802639518242994159871521020107533822265229060120501239038060853149680576271621638721842419826548532626258345479688555675215142454694983428181930546020436032175245602827477940095123034167961788667460772041265046691182756335415350884217461790584572454077501628896771299447029942751192429987049397641463391658279722981954368031100638319940499281539052171270846919457536736100299545801490615178076674799076205041447977455796396138187271882562186642812000820440846221924200879928004731042153643453465031789059737344073268956281346605923448282078443647596413188086554372665135675396660156527351444323431886987204521167019807077155937066116718082800740406944509844601137018821627091185195436425382318883201660453972000487173837190451272466264113204193237766317353985514755965854125219900898713803367544503934031514800180350104560075031898309168995257380531233481641530022473894792465138613765006932455523017402963433971714390995608073387967816267575757378584272522133019751853261243064754689647669230105575192386688376313271340887139694225668164314491657953157573835013911407209347982507368829348085350559428081738034658137588122115068955739167474526043151182353206992803251491679564784823827787032341120143752160523603957860440760945319888316523820607114007938889898332031962707387424323886170582547336877689806387965966320510378485703954558866533548128395012702286383527981151255403797481405758898450673243521537700125111435868273952850721220070349862148509842261449372858600281312285876932634052400712835617775029964357206228685853031842238913137903262672108659344601453901453856239573618877394182557391106434711063804947361837029132285030833750420588379630644609943581229292758049716081796058122751425513915818954618180336037291088196168892729684142344071873273824175232973680007982540128512004119617528030686445286357622539910728429175857369692066600400552249550338983672173355593859280718517110451898206719832354654608839563866984644261975442180810661253047236540714492219946018294136554894914712971892317686682864286372534164223258226832157369982535041024771678334435824105678522792771348861672834015381214022074036943307181071006197789506467990892858776329752478433188351886883518337856048973930376647738718428278866140662723781476291729563219546978536257624924568204482941244989869203159864181627232591862177067579083800397459301834908358756344046591415382844861060206083482939937346086130675543140268024191031221104524454577515171494845200532767339112322461434625435338246436826598552442085019926099572122498575876771503455057005584083959699987851675744598773284311167992588875670849504944)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [69453588596506346539174812146896559035793457225974791825630678545341775980051509943676668897457714672,23078549275227665023476234281624052399111129572200116848019005949153973574035532799098748714275944493601552670985672565631776068345116149,34630423103064375487047275679555678697708053789297507189768596392112327947207122276096621628813401146144033318029295321044553833815872920519158055906197021023986931839751271935]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 25386269176512213007268240655088348886827001923085616134952424818759973710644000512656551123134922387190237315300838740702285120093208422225753623150603940945450022257813066743237969230445640060576787507421466586601362933034981294127294210775820886609636066354080125428049099848626456191643595069402902200198684059724259224567889034061070210596226611104593064010012843846356127869767323949320848413450152078662868677672910923200107545308013946084298037780382140574065915525624586469921008398021355612238877831966361560079439775615885380934281187650386107191887799185413413565073732834286560917150115935716189005013887840782111836726046379188992222092379187344561293053971293924227650546750708306966587552567208995908551585268168367355128216918361460394892734341133619337758515956474139733767114680122157829418105339177238689609461780481742668850054460306358027804743241001856595666107130751723279982550961059600910343521409594990056386854985374367979093999861145294583304824486870290728361194820613442607010770739959616240904680239266731919490451589854173123888123934283470535772612730988047875433153109897035997342816300753740327358601873950242397722241792057298512570217980627473267414183824676686984022539695047521295687069321755989689252737432883341616813928981498035715814026893063916841370359396204963046055594683868820629108968611882906512567544318905131615033692280840506785793783239215300342397990015225453684080262568786156718296614829529256416712656266409561576765840644946466580136015961977379852668202501764395932784205352010723545391495278098954575079211912049284281235443406220303799581622291654863446161922023802895561536817814130516979223725685103391146256763090579409521191203280551780704414153546146109301644087921103566793160196035685533949383220562043900670959865506629468426496855493747455058836956085433186940971358621414129005658288899328978212650066550410101516268414213458373077193823055209245987025367649519482252160984481329277122464154297305090624197935525066360066841538749107676787704891001480433198857178344122063024076516284880636616789876860327502422792978507782911643663949324454529360203036099094074773239732022675940960645089088466192838225890806818885327788257661456222521878917804434695350243557299200435682403444641673581560681499001004617077128591305486606942614862720651417674659161831953278551634057180832280763242184577787851732748340081008899100608060306029421324042509686220458726027049160158959812284141825265072238754463951875866489574686817105814208641425433406094068940740446215681269174334811250643456360824263815381062983373939263158523949610584212511182419101793871364459257270396414787840164950868771274910576127666912195313938067908118407885967654738831590653318621281698987560237119271180305112)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8478221264221176906173513302474572027143329919396448413049344957501329962403423412028357428229779]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 148 s19 13824 (Replay.Compact.unpack 148 13824 13182524364499683538192773044536641960227943356372540644955758783965830169968139408281330503244334036496501508556548471606539081489067827468496881661764648285172623082548860133141756699431827944123497918911058336429855988307517592840172341944055444656776422880546042089110638539410049268174234687825219694034162642661449540429533309904854887700930127311941927678587610792932560869167436041116355265253664470197081904842075798725470319148954709428448763509498973204114529072418041054235561510312341461988251067061603105103179638934959750167662978507964652541228804664489061618906597129367884830836711288193269935045435229069073123317342817935048147418991119100664873183778972927329932438924071870043868803589850355475228844683451143153217268894479889562635324904388014937213173399937638291999876)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33018838216177913022771334325848080443977752520161207839423156978875986345992 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 13971
  rw [show get s20 13971 = 33018838216177913022771334325848080443977752520161207839423156978875986345992 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33018838216177913022771334325848080443977752520161207839423156978875986345992)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33018838216177913022771334325848080443977752520161207839423156978875986345992 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33018838216177913022771334325848080443977752520161207839423156978875986345992 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=127 ∨ z.val=128 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b38,b49,b56,b61,b63,b64,b65,b76,b77,b84,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b64 : total t p u 64 = false := by
    have eq : total t p u 64 = true ↔ (∃ i, q i = (fun h : Fin 6 => (63 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 63 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 63 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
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
    exact eq.mpr (j9.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b38 b49 b56 b61 b63 b64 b65 b76 b77 b84 b86 b91 b112 b113 b124 b125 b127
