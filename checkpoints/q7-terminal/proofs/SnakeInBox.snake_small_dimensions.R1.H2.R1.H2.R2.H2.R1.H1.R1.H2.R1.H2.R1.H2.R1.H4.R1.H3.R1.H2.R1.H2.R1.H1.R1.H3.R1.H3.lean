import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (.fork (leaf 37934023614467) (leaf 37934560485379)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (.fork (leaf 653673445696395303623195672580) (leaf 44535120011273))))) (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 9346855575561) (leaf 18143082831885)) (.fork (leaf 44531361898509) (.fork (leaf 79715733987341) (leaf 18143082831881)))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 683387633859443150674689409028))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227349) (leaf 30238247673863)) (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 688339998553290462583100424198)))) (.fork (.fork (leaf 4210967) (.fork (leaf 84114854322197) (leaf 693273020434023940974270644232))) (.fork (leaf 4374809) (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (leaf 703197093815532109814848192524)) (.fork (leaf 52229017165851) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 55528357404677)))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696616160911966214)) (.fork (leaf 34638307647527) (.fork (leaf 4358439) (leaf 32438747504683))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 95111849811981))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4309295) (leaf 4358447)) (.fork (leaf 4374831) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 35737416605713) (leaf 757673105447744465411428859922)) (.fork (leaf 4210995) (.fork (leaf 100613300412471) (leaf 767577832769376733023948816406)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 4210999) (.fork (leaf 66524816023607) (leaf 66524279136281)))) (.fork (.fork (leaf 66524816023577) (leaf 772530197463219540782976663576)) (.fork (leaf 70926620696633) (.fork (leaf 4276537) (leaf 4358457))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 12, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67624193450011) (leaf 35738222026797)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 35738356244535)))) (.fork (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 4211007) (leaf 4358463)))) (.fork (.fork (leaf 35738356228129) (leaf 35737953509409)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 48933972287557) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4391239) (.fork (leaf 44535120453701) (leaf 57729796874309)))) (.fork (.fork (leaf 44535120437257) (leaf 57729796874249)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091)))) (.fork (.fork (leaf 4391243) (leaf 61029271330887)) (.fork (leaf 52232104501263) (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (.fork (leaf 4211023) (leaf 4342095)))) (.fork (.fork (leaf 4391247) (.fork (leaf 53331750412361) (leaf 44535523123217))) (.fork (leaf 53331750412305) (.fork (leaf 53331750363153) (leaf 836910939368709853920291733522))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4391251) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 65427317907539))))) (.fork (.fork (.fork (leaf 65427317907527) (leaf 65426780905495)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391)) (.fork (leaf 4211031) (.fork (leaf 53332287348821) (leaf 66526426882133)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882121) (leaf 66526426882073)))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526963769417))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 52233044189211) (.fork (leaf 67626206978075) (leaf 52232909905947)))) (.fork (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 53332555817045) (.fork (leaf 68725987057755) (leaf 68725987057749))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057693)) (.fork (leaf 70926889394269) (.fork (leaf 53332690034775) (leaf 53332690034767)))) (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 70927023611999) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4391263) (.fork (leaf 53332690051153) (leaf 53332690018385)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801482793059) (leaf 124801751244899)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 64328745918563)) (.fork (leaf 64328209031237) (.fork (leaf 881482221023039860632889884708) (leaf 4391269)))) (.fork (.fork (leaf 65427989127267) (leaf 65428391780451)) (.fork (leaf 65427854876743) (.fork (leaf 66527500755017) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 61030211084387) (leaf 59930565173323)) (.fork (leaf 67627415068771) (.fork (leaf 68726792478765) (leaf 68726792429613)))) (.fork (.fork (leaf 61030076637231) (leaf 61029808201775)) (.fork (leaf 906244044492249402425136169038) (.fork (leaf 4211055) (leaf 4260207)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 65428660183123)))) (.fork (.fork (leaf 67627683438675) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 70926889590901)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 926053502972486242928262037558) (leaf 4211063)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276599) (leaf 4358519)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289)))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068443)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727329366109) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243532351) (leaf 69826975096895))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [58, 54, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841377)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 74225961426947))))) (.fork (.fork (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 108311895646339)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757)))) (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 109411004637315))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 88520954880137))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198828687) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)) (.fork (leaf 114912857825423) (.fork (leaf 131405532487823) (leaf 4407695)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4538767) (.fork (leaf 4571535) (leaf 88520417992721)))) (.fork (.fork (leaf 97317584773137) (leaf 114909770817553)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 88, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557347465475424276) (leaf 119311307055253))))) (.fork (.fork (.fork (leaf 134704470073493) (leaf 4522389)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 101717107744919) (leaf 119311441272983)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520954929301) (leaf 88520954929289)) (.fork (leaf 119307817394327) (.fork (leaf 84122774085657) (leaf 88520954912905)))) (.fork (.fork (leaf 101715631349897) (leaf 119307817394313)) (.fork (leaf 88520954814489) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)))) (.fork (.fork (leaf 106115288539289) (leaf 4424089)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 87421711769627)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525))))) (.fork (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 121506572230805) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)))) (.fork (.fork (leaf 88521357615255) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 105014032031895) (leaf 105014032031887)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122606218076303) (leaf 1025081454921766890906921844766)) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 88521357598865)))) (.fork (.fork (leaf 106113677910169) (leaf 88521223381137)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 4424097)) (.fork (leaf 4489633) (.fork (leaf 4571553) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 128104447402149) (leaf 128105521160359)))) (.fork (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4555179) (leaf 97318390292525)))) (.fork (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 105015105904807))))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 105015105871919)) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 4555183) (.fork (leaf 97318524526761) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827)))) (.fork (.fork (leaf 133603213615283) (.fork (leaf 1074605100974805312646807699506) (leaf 101717107974323))) (.fork (leaf 4555187) (.fork (leaf 103915996995733) (leaf 1079557465668652625654730358836))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))))) (.fork (.fork (.fork (leaf 105015642841255) (leaf 100617327796375)) (.fork (leaf 135801968418983) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522423) (leaf 106115288719541)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (leaf 101717107875993)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 101716973658265))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (leaf 103915996946589) (leaf 140200686117051)) (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 140200686117039)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551866551)) (.fork (leaf 140200551866543) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (leaf 140200551768223) (leaf 141304358510783)) (.fork (leaf 106115557171361) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))))) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393151111)))) (.fork (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 1124119076506712518494186946630) (leaf 4407751))) (.fork (leaf 4587975) (.fork (leaf 120410416455883) (leaf 129206509478091))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129207314784459) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829)))) (.fork (.fork (leaf 4587981) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 4538831)))) (.fork (.fork (leaf 4587983) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 132505178595529) (leaf 132505178595473))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 1148876064014398190837610709072) (.fork (leaf 4489681) (leaf 120410953392339)))) (.fork (.fork (leaf 133605092925651) (.fork (leaf 1153833264669805403740172337234) (leaf 119311441764563))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 134705007239381))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134704738771141) (leaf 134704738771029)) (.fork (leaf 119311307022421) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 4538837) (leaf 1163737994057486516208356474966))))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4587991)))) (.fork (.fork (leaf 119311441764505) (leaf 119311307448473)) (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 4424153) (leaf 4473305)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 122, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538841) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 121510330736797) (.fork (leaf 1178595087991454503742496538716) (leaf 4424157))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440541) (leaf 140202699612375)) (.fork (leaf 140202699612367) (.fork (leaf 140202699579599) (leaf 140202699579551)))) (.fork (.fork (leaf 140202699514015) (.fork (leaf 4563499) (leaf 127008962797667))) (.fork (leaf 129207986053219) (.fork (leaf 129208120270947) (leaf 133606166782051))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 132506789404841) (leaf 132506789388457)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520)) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))) (.fork (.fork (leaf 4588009) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485231)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 1223157303181730225354450518126)) (.fork (leaf 141304358904047) (.fork (leaf 4407791) (leaf 4489711)))) (.fork (.fork (leaf 141303419363561) (leaf 132507192074449)) (.fork (leaf 141303419314385) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134706483716275) (leaf 138005287166179)) (.fork (leaf 135805995344051) (.fork (leaf 134706483601589) (leaf 134705544077493)))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4473333)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995245751))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 4497955) (.fork (leaf 140204578857147) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547))) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 141304359002363))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [125, 126, 127, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 141304358953183)) (.fork (leaf 141304358953151) (.fork (leaf 1262776220732490710621275799678) (leaf 4432411)))) (.fork (.fork (leaf 4522495) (leaf 141304359002353)) (.fork (leaf 141304358904001) (.fork (leaf 1267728283010415679234809266304) (leaf 4522497))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1597507) (leaf 1613893))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))))) (.fork (.fork (.fork (leaf 84122370514961) (leaf 137998441078801)) (.fork (leaf 98416558759961) (.fork (leaf 117108256710681) (leaf 137998977949721)))) (.fork (.fork (leaf 138000454344751) (leaf 138000722780211)) (.fork (leaf 138000991215671) (.fork (leaf 118211794886741) (leaf 138003004481621)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 41 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 41 42 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003138699351) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 16107044875) (leaf 16107266160))))) :=
  ⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 1 32 0 (by decide)),⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩,⟨(jointC h 4 1 41 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 1204259)))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 16107331696)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 12885426211) (leaf 12886237248))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (leaf 14362001443)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 98967723868206)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 42 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 105565196386356))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 131953610063926) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) :=
  ⟨⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 37 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131954281152576) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))))) :=
  ⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩,⟨(jointC h 37 0 38 0 (by decide)),⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955086458956) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 131955623329876)))) (.fork (.fork (leaf 131955757547606) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2482187) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 2891787) (leaf 3088395)))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3481611) (leaf 3481739)))))) :=
  ⟨⟨⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 1 35 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523)))) (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 19127205904))))) :=
  ⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 13 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335165456) (leaf 21543125008)) (.fork (leaf 22079995920) (.fork (leaf 22482649104) (leaf 22885302288)))) (.fork (.fork (leaf 23690608656) (.fork (leaf 25301221392) (leaf 25569656848))) (.fork (leaf 26106527760) (.fork (leaf 27448705040) (leaf 28522446864))))) :=
  ⟨⟨⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 35 0 (by decide)),⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 47 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩,⟨(endpointC h 7 0 1 1 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 29461970960) (.fork (leaf 30133059600) (leaf 30938365968)))) (.fork (.fork (leaf 31072583696) (leaf 31475236880)) (.fork (leaf 31609454608) (.fork (leaf 33354285072) (leaf 2236563))))) (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3088531) (.fork (leaf 3350675) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 4071571) (.fork (leaf 2236451) (leaf 2236579)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩,⟨(endpointC h 7 0 26 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 38 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩,⟨(endpointC h 7 0 42 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482211) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331)))) (.fork (.fork (leaf 2891811) (leaf 3088419)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350563))))) :=
  ⟨⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350691) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530787) (leaf 3530915)))) (.fork (.fork (leaf 3579939) (.fork (leaf 3580067) (leaf 3678243))) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675))))) :=
  ⟨⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 0 22 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 25 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3792931) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 18322145326) (leaf 21543370798)))) (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 28522692654))))) (.fork (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 33354530862) (leaf 18322194484)))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 22482944052) (leaf 23690903604)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 38 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301516340) (leaf 25569951796)) (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 28925394996)))) (.fork (.fork (leaf 29462265908) (leaf 30133354548)) (.fork (leaf 30938660916) (.fork (leaf 33354580020) (leaf 18322210870))))) :=
  ⟨⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 26 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22080307254) (.fork (leaf 23690919990) (leaf 25301532726)))) (.fork (.fork (leaf 25569968182) (.fork (leaf 26106839094) (leaf 26912145462))) (.fork (leaf 28522758198) (.fork (leaf 30133370934) (leaf 30938677302))))) :=
  ⟨⟨⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 35 0 (by decide)),⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 61 0 (by decide)),⟨(endpointC h 26 0 1 1 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩,⟨(endpointC h 26 0 19 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 17651204160)) (.fork (leaf 18322292800) (.fork (leaf 20335558720) (leaf 21543518272)))) (.fork (.fork (leaf 22080389184) (leaf 22483042368)) (.fork (leaf 22885695552) (.fork (leaf 23019913280) (leaf 23691001920))))) (.fork (.fork (.fork (leaf 23959437376) (leaf 25301614656)) (.fork (leaf 25570050112) (.fork (leaf 26106921024) (leaf 26912227392)))) (.fork (.fork (leaf 27449098304) (leaf 28522840128)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 29462364224)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 2 0 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩,⟨(endpointC h 31 0 41 0 (by decide)),⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 49 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 1 1 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31072976960) (.fork (leaf 31475630144) (leaf 31609847872)))) (.fork (.fork (leaf 33354678336) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2482243) (leaf 2629699))))) :=
  ⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),⟨(endpointC h 31 0 41 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2793539) (leaf 2891843)))) (.fork (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187))) (.fork (leaf 3350723) (.fork (leaf 3481667) (leaf 3481795))))) :=
  ⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530947) (leaf 3579971)) (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3793091) (.fork (leaf 4071491) (leaf 4071619))))) (.fork (.fork (.fork (leaf 18322391116) (leaf 20335657036)) (.fork (leaf 21543616588) (.fork (leaf 22080487500) (leaf 23691100236)))) (.fork (.fork (leaf 25301712972) (leaf 25570148428)) (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28522938444)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 1 38 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),⟨(endpointC h 37 0 35 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 29462462540) (.fork (leaf 30133551180) (leaf 31073075276)))) (.fork (.fork (leaf 31475728460) (leaf 33354776652)) (.fork (leaf 34294300748) (.fork (leaf 18322407502) (leaf 20335673422))))) :=
  ⟨⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩,⟨(endpointC h 37 0 26 1 (by decide)),⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 41 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 62 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 23691116622) (.fork (leaf 25301729358) (leaf 25570164814)))) (.fork (.fork (leaf 26107035726) (.fork (leaf 26912342094) (leaf 27449213006))) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 29328261198))))) :=
  ⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩,⟨(endpointC h 38 0 47 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 1 1 (by decide)),⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩⟩,⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 31475744846) (.fork (leaf 33354793038) (leaf 18322456660)))) (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 23691165780) (.fork (leaf 26912391252) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 28925657172) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 33354842196) (leaf 18322473046)))) (.fork (.fork (leaf 21543698518) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 30938939478) (leaf 33354858582)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 41 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 47 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 22 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322686064) (leaf 20335951984)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22483435632)))) (.fork (.fork (leaf 23020306544) (leaf 23691395184)) (.fork (leaf 25302007920) (.fork (leaf 25570443376) (leaf 26107314288))))) :=
  ⟨⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 42 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (leaf 29462757488) (.fork (leaf 30133846128) (leaf 30939152496))) (.fork (leaf 31073370224) (.fork (leaf 31476023408) (leaf 33355071600))))) :=
  ⟨⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 26 1 (by decide)),⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩,⟨(endpointC h 55 0 38 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (.fork (leaf 37934023614467) (leaf 37934560485379)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))) (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (.fork (leaf 653673445696395303623195672580) (leaf 44535120011273))))) (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 9346855575561) (leaf 18143082831885)) (.fork (leaf 44531361898509) (.fork (leaf 79715733987341) (leaf 18143082831881)))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))) (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 683387633859443150674689409028))))) (.fork (.fork (.fork (leaf 4227349) (leaf 30238247673863)) (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 688339998553290462583100424198)))) (.fork (.fork (leaf 4210967) (.fork (leaf 84114854322197) (leaf 693273020434023940974270644232))) (.fork (leaf 4374809) (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (leaf 703197093815532109814848192524)) (.fork (leaf 52229017165851) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 55528357404677)))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696616160911966214)) (.fork (leaf 34638307647527) (.fork (leaf 4358439) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 95111849811981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4309295) (leaf 4358447)) (.fork (leaf 4374831) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 35737416605713) (leaf 757673105447744465411428859922)) (.fork (leaf 4210995) (.fork (leaf 100613300412471) (leaf 767577832769376733023948816406)))))) (.fork (.fork (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 4210999) (.fork (leaf 66524816023607) (leaf 66524279136281)))) (.fork (.fork (leaf 66524816023577) (leaf 772530197463219540782976663576)) (.fork (leaf 70926620696633) (.fork (leaf 4276537) (leaf 4358457))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 35738222026797)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 35738356244535)))) (.fork (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 4211007) (leaf 4358463)))) (.fork (.fork (leaf 35738356228129) (leaf 35737953509409)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 48933972287557) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4391239) (.fork (leaf 44535120453701) (leaf 57729796874309)))) (.fork (.fork (leaf 44535120437257) (leaf 57729796874249)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))) (.fork (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091)))) (.fork (.fork (leaf 4391243) (leaf 61029271330887)) (.fork (leaf 52232104501263) (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438))))) (.fork (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (.fork (leaf 4211023) (leaf 4342095)))) (.fork (.fork (leaf 4391247) (.fork (leaf 53331750412361) (leaf 44535523123217))) (.fork (leaf 53331750412305) (.fork (leaf 53331750363153) (leaf 836910939368709853920291733522)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4391251) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 65427317907539))))) (.fork (.fork (.fork (leaf 65427317907527) (leaf 65426780905495)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391)) (.fork (leaf 4211031) (.fork (leaf 53332287348821) (leaf 66526426882133)))))) (.fork (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882121) (leaf 66526426882073)))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 52233044189211) (.fork (leaf 67626206978075) (leaf 52232909905947)))) (.fork (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 53332555817045) (.fork (leaf 68725987057755) (leaf 68725987057749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057693)) (.fork (leaf 70926889394269) (.fork (leaf 53332690034775) (leaf 53332690034767)))) (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 70927023611999) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4391263) (.fork (leaf 53332690051153) (leaf 53332690018385)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801482793059) (leaf 124801751244899)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 64328745918563)) (.fork (leaf 64328209031237) (.fork (leaf 881482221023039860632889884708) (leaf 4391269)))) (.fork (.fork (leaf 65427989127267) (leaf 65428391780451)) (.fork (leaf 65427854876743) (.fork (leaf 66527500755017) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 61030211084387) (leaf 59930565173323)) (.fork (leaf 67627415068771) (.fork (leaf 68726792478765) (leaf 68726792429613)))) (.fork (.fork (leaf 61030076637231) (leaf 61029808201775)) (.fork (leaf 906244044492249402425136169038) (.fork (leaf 4211055) (leaf 4260207)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 65428660183123)))) (.fork (.fork (leaf 67627683438675) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 70926889590901)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 926053502972486242928262037558) (leaf 4211063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276599) (leaf 4358519)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289)))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068443)))))) (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727329366109) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243532351) (leaf 69826975096895)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841377)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 74225961426947))))) (.fork (.fork (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 108311895646339)))))) (.fork (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757)))) (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 88520954880137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198828687) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)) (.fork (leaf 114912857825423) (.fork (leaf 131405532487823) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4538767) (.fork (leaf 4571535) (leaf 88520417992721)))) (.fork (.fork (leaf 97317584773137) (leaf 114909770817553)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557347465475424276) (leaf 119311307055253))))) (.fork (.fork (.fork (leaf 134704470073493) (leaf 4522389)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 101717107744919) (leaf 119311441272983)))))) (.fork (.fork (.fork (.fork (leaf 88520954929301) (leaf 88520954929289)) (.fork (leaf 119307817394327) (.fork (leaf 84122774085657) (leaf 88520954912905)))) (.fork (.fork (leaf 101715631349897) (leaf 119307817394313)) (.fork (leaf 88520954814489) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)))) (.fork (.fork (leaf 106115288539289) (leaf 4424089)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 87421711769627)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525))))) (.fork (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 121506572230805) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)))) (.fork (.fork (leaf 88521357615255) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 105014032031895) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 1025081454921766890906921844766)) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 88521357598865)))) (.fork (.fork (leaf 106113677910169) (leaf 88521223381137)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 4424097)) (.fork (leaf 4489633) (.fork (leaf 4571553) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 128104447402149) (leaf 128105521160359)))) (.fork (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4555179) (leaf 97318390292525)))) (.fork (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 105015105904807))))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 105015105871919)) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 4555183) (.fork (leaf 97318524526761) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827)))) (.fork (.fork (leaf 133603213615283) (.fork (leaf 1074605100974805312646807699506) (leaf 101717107974323))) (.fork (leaf 4555187) (.fork (leaf 103915996995733) (leaf 1079557465668652625654730358836))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))))) (.fork (.fork (.fork (leaf 105015642841255) (leaf 100617327796375)) (.fork (leaf 135801968418983) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)))))) (.fork (.fork (.fork (.fork (leaf 4522423) (leaf 106115288719541)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (leaf 101717107875993)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 101716973658265))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (leaf 103915996946589) (leaf 140200686117051)) (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 140200686117039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551866551)) (.fork (leaf 140200551866543) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (leaf 140200551768223) (leaf 141304358510783)) (.fork (leaf 106115557171361) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))))) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393151111)))) (.fork (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 1124119076506712518494186946630) (leaf 4407751))) (.fork (leaf 4587975) (.fork (leaf 120410416455883) (leaf 129206509478091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129207314784459) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829)))) (.fork (.fork (leaf 4587981) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)))))) (.fork (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 4538831)))) (.fork (.fork (leaf 4587983) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 132505178595529) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 1148876064014398190837610709072) (.fork (leaf 4489681) (leaf 120410953392339)))) (.fork (.fork (leaf 133605092925651) (.fork (leaf 1153833264669805403740172337234) (leaf 119311441764563))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 134705007239381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134704738771141) (leaf 134704738771029)) (.fork (leaf 119311307022421) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 4538837) (leaf 1163737994057486516208356474966))))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4587991)))) (.fork (.fork (leaf 119311441764505) (leaf 119311307448473)) (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 4424153) (leaf 4473305)))))) (.fork (.fork (.fork (.fork (leaf 4538841) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 121510330736797) (.fork (leaf 1178595087991454503742496538716) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 140202699612375)) (.fork (leaf 140202699612367) (.fork (leaf 140202699579599) (leaf 140202699579551)))) (.fork (.fork (leaf 140202699514015) (.fork (leaf 4563499) (leaf 127008962797667))) (.fork (leaf 129207986053219) (.fork (leaf 129208120270947) (leaf 133606166782051))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 132506789404841) (leaf 132506789388457)))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520)) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))) (.fork (.fork (leaf 4588009) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485231))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 1223157303181730225354450518126)) (.fork (leaf 141304358904047) (.fork (leaf 4407791) (leaf 4489711)))) (.fork (.fork (leaf 141303419363561) (leaf 132507192074449)) (.fork (leaf 141303419314385) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 134706483716275) (leaf 138005287166179)) (.fork (leaf 135805995344051) (.fork (leaf 134706483601589) (leaf 134705544077493)))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4473333)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995245751))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 4497955) (.fork (leaf 140204578857147) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547))) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 141304359002363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 141304358953183)) (.fork (leaf 141304358953151) (.fork (leaf 1262776220732490710621275799678) (leaf 4432411)))) (.fork (.fork (leaf 4522495) (leaf 141304359002353)) (.fork (leaf 141304358904001) (.fork (leaf 1267728283010415679234809266304) (leaf 4522497))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1597507) (leaf 1613893))))) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))))) (.fork (.fork (.fork (leaf 84122370514961) (leaf 137998441078801)) (.fork (leaf 98416558759961) (.fork (leaf 117108256710681) (leaf 137998977949721)))) (.fork (.fork (leaf 138000454344751) (leaf 138000722780211)) (.fork (leaf 138000991215671) (.fork (leaf 118211794886741) (leaf 138003004481621)))))) (.fork (.fork (.fork (.fork (leaf 138003138699351) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 16107044875) (leaf 16107266160)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 1204259)))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291)))))) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 16107331696)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 12885426211) (leaf 12886237248))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (leaf 14362001443)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 98967723868206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 105565196386356))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 131953610063926) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955086458956) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 131955623329876)))) (.fork (.fork (leaf 131955757547606) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2482187) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 2891787) (leaf 3088395)))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3481611) (leaf 3481739)))))) (.fork (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523)))) (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 19127205904))))) (.fork (.fork (.fork (leaf 20335165456) (leaf 21543125008)) (.fork (leaf 22079995920) (.fork (leaf 22482649104) (leaf 22885302288)))) (.fork (.fork (leaf 23690608656) (.fork (leaf 25301221392) (leaf 25569656848))) (.fork (leaf 26106527760) (.fork (leaf 27448705040) (leaf 28522446864))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 29461970960) (.fork (leaf 30133059600) (leaf 30938365968)))) (.fork (.fork (leaf 31072583696) (leaf 31475236880)) (.fork (leaf 31609454608) (.fork (leaf 33354285072) (leaf 2236563))))) (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3088531) (.fork (leaf 3350675) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 4071571) (.fork (leaf 2236451) (leaf 2236579)))))) (.fork (.fork (.fork (.fork (leaf 2482211) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331)))) (.fork (.fork (leaf 2891811) (leaf 3088419)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350563))))) (.fork (.fork (.fork (leaf 3350691) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530787) (leaf 3530915)))) (.fork (.fork (leaf 3579939) (.fork (leaf 3580067) (leaf 3678243))) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3792931) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 18322145326) (leaf 21543370798)))) (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 28522692654))))) (.fork (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 33354530862) (leaf 18322194484)))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 22482944052) (leaf 23690903604)))))) (.fork (.fork (.fork (.fork (leaf 25301516340) (leaf 25569951796)) (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 28925394996)))) (.fork (.fork (leaf 29462265908) (leaf 30133354548)) (.fork (leaf 30938660916) (.fork (leaf 33354580020) (leaf 18322210870))))) (.fork (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22080307254) (.fork (leaf 23690919990) (leaf 25301532726)))) (.fork (.fork (leaf 25569968182) (.fork (leaf 26106839094) (leaf 26912145462))) (.fork (leaf 28522758198) (.fork (leaf 30133370934) (leaf 30938677302))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 17651204160)) (.fork (leaf 18322292800) (.fork (leaf 20335558720) (leaf 21543518272)))) (.fork (.fork (leaf 22080389184) (leaf 22483042368)) (.fork (leaf 22885695552) (.fork (leaf 23019913280) (leaf 23691001920))))) (.fork (.fork (.fork (leaf 23959437376) (leaf 25301614656)) (.fork (leaf 25570050112) (.fork (leaf 26106921024) (leaf 26912227392)))) (.fork (.fork (leaf 27449098304) (leaf 28522840128)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 29462364224)))))) (.fork (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31072976960) (.fork (leaf 31475630144) (leaf 31609847872)))) (.fork (.fork (leaf 33354678336) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2482243) (leaf 2629699))))) (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2793539) (leaf 2891843)))) (.fork (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187))) (.fork (leaf 3350723) (.fork (leaf 3481667) (leaf 3481795)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3530947) (leaf 3579971)) (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3793091) (.fork (leaf 4071491) (leaf 4071619))))) (.fork (.fork (.fork (leaf 18322391116) (leaf 20335657036)) (.fork (leaf 21543616588) (.fork (leaf 22080487500) (leaf 23691100236)))) (.fork (.fork (leaf 25301712972) (leaf 25570148428)) (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28522938444)))))) (.fork (.fork (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 29462462540) (.fork (leaf 30133551180) (leaf 31073075276)))) (.fork (.fork (leaf 31475728460) (leaf 33354776652)) (.fork (leaf 34294300748) (.fork (leaf 18322407502) (leaf 20335673422))))) (.fork (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 23691116622) (.fork (leaf 25301729358) (leaf 25570164814)))) (.fork (.fork (leaf 26107035726) (.fork (leaf 26912342094) (leaf 27449213006))) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 29328261198))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 31475744846) (.fork (leaf 33354793038) (leaf 18322456660)))) (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 23691165780) (.fork (leaf 26912391252) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 28925657172) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 33354842196) (leaf 18322473046)))) (.fork (.fork (leaf 21543698518) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 30938939478) (leaf 33354858582)))))) (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 20335951984)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22483435632)))) (.fork (.fork (leaf 23020306544) (leaf 23691395184)) (.fork (leaf 25302007920) (.fork (leaf 25570443376) (leaf 26107314288))))) (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (leaf 29462757488) (.fork (leaf 30133846128) (leaf 30939152496))) (.fork (leaf 31073370224) (.fork (leaf 31476023408) (leaf 33355071600))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨bLLRRRL h sub fit,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨bLRLRRL h sub fit,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨bLRRRRL h sub fit,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨bRLRRRL h sub fit,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨bRRLRRL h sub fit,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290167876593017188353740800,256322381096642822933975041,43893531317140859200334999466348547,62721974620447916003340,289787362923792259055307651535326547994,4476666847251496850742612987937,2795589178279578608743152335584827031729545696354209435685,43567507215594198805125342282715175,42512821916204311943080085215842344,180786690887057399296261342489443831850,180786690887057399296261375476134842415,4536095224758256227553485590576,32886730854116157514563312765433374896712696565812,4496476306026850073976747790389,2308629783299049774904388932634775343337530,233962301564917945434038904101108486204,36348613619248819020206102291976256,43567269502090665129625028923592771,252573765581478272060221599536183152709,3169205089899514502266808700998,281811994949073091083036218040371122247,34400878286054996355003299541553226,140940972108,145237708877,281815159004971260743622292214492958801,271179793743935201530920368754601496660,35569088025425112076374,3347527697054309484932488564831,146311647330,281811264772426257750606996552715341924,249914984625687904231177344765005566056,1484759985806680735895459857299617038740705919328587883,30507200271690417960916900147597421,2991094064391856910206391095407,26854801702185222375792807223038065,232140322929408911361871986,329668097554835392535778668967513034885,233962301564954213651349200758264303750,2206991148294064896001969964121238533673771585601999573150,39674790119581311752153971198857437,3169281252668872079474821173472,25962752021863400093065534578921699,249914984595977343288003923809345999077,34401264525765547754731697400451304,43162096766047774152942870219264235,2341300877964058310528334680080217579884780,43242750948432238402841872903016686,285803329997958015855437189731939979505,30830530399284353119650688324735218,252567355894381476621443718037472710900,8550734043133092017312324898813499070422215224353854186954066189588147088354021065913040295509058572534255865,285803329829594543882776625237187825914,25962722349988821341376621411569917,172635429746863461488964213786114848709173403506481690750536263140173486159581677649400328540049482480810449304232785122785595647,265862395022569459364472591800288678145,265862475835286759219624245176182509827,2700651025758472944734267859712008238141701,32454242362093741088905258800255240,2341300877963929563555027474510490168103177,289791500535351403257753963260164870411,25962752089568706389893164498194701,2572468366427175126805368271263153070635660991016584948641269740164596547903713560975213493390340351073746186553929077007,271179956122054270383555546618413191440,271179956122054274810828167504234025233,40242836246231324739646833957540114,2373932095302306527045963500417030018208019,37321971159045143031472553543995669,297767761025218770251015761027040022808,314022017055830129758883065968233815242908366595668420604646159470578702473830251328797106705652645856274365611610394,289791500822561956476607493682885169435,36348603640774365979220955191316765,34887794776707811614253449079099679,904032306555553959086944797447808493758212629883982114,42594189297145527381072347183255845,4575714140242945341170752360742,1247607548287751856587720812583477810250564579514255477495464523978110361549732275093291453565208350527783,44542568424457712653901311507501353,329669314667782341886975683652945973547,212692057454248473050364196373801210157,41945152189828673927506035142103342,38133366589275718217158620500136240,30830976061325863755319075577106739,30830976061325863755319076650914102,3268289863133308068728265838903,329668097554835392831448998308226797881,1137509385371621685994188157317080332076561649256304955,40242826342711010456606833787801917,34400779250852148744550678072135999,1229689590350329422903261274338930256025591415536378281216264611170400026580290987530244433619035493601602,305741993383089884747231710163694391620,2911758290802529200292499755333,3941850149484205748954369036614,291121621541477460303176515840265359688,4476666848432088471460024291657,3704068939758483449699226030410,2674044785497858175912212894027,24502874109260193320881697697501517,265862475864968302991017218532130722127,24502874146735860711267074377716048,2047303554053694738629205264566972849066321,2572468364623310862702395967382594982961769891443187467508264817766981902594938552543524986587474472951906737025447989589,297767842768886324675532517439380132183,200734117808355358642840545602935656793,329669314667782341886543331485206188379,314022017129235528860799896881088570304444049490599220894422299845041472456834684767816818021540579723624673158730080,934043284382859279046225806025349281435173498038037651793027753302148435773679047408243091895400613908833,29775706427637671673137684370493794,265862475865002157194043504385235358052,180786690877146625427060612515202601317,25962752089563983933327306921513319,2572468363721140247114354153459482257777390172960655937321212277006435345757582124821032185260053088937938500822038057323,1644360053834124834132871930343372253204844,289791419692923541869961864077247123822,1220730611381618217997578417938110149034744121684072792260226358225513795284739648416995411034166324728176,281815158995077412869076046160164295025,32453915510862602248077773164024179,34401264537855543892709526683783542,42837340469862738669863241236418941,43486615319706200879726026239840639,1227449845608151630629250744779815481869109058175776740864926325528405170898280131253138043513981146075524,1236408824576862847471480513902089258981595640164715339004526281932260338383000775034661553487067574538629,44461359499843887198057040104984968,45110396607160740651623352146137482,45110475893359959425771834543509899,45434994447018386152554990564086156,138791063949,138791326094,138792374671,138791195024,138790015378,138790277523,138791588244,138791850389,138791981462,138792112535,138792243608,138792636825,138793161114,138793423259,41944676733798531495709248820711836,41944914447302065171209562179834269,139867361694,139865526687,139866050976,42269195287456958222492404841288097,42269433000960491897992718200410530,145238495651,145237447076,145239019941,145236660646,145237971367,145238626728,145238757801,145239806378,1211771632412906989218801736094382701800618251558501084937064698362689691610849699967197413672862636675499,1211771632412907001155348648815836371922257539695134194120626401821658627800019004635471901061079896265132,43893452030941640426186517068976557,146312434096,146312958385,1220730611381618206061031505216656478913104833547439683076664654766544859095570343748720923645949065138610,140938875315,140939399604,140940906933,42593713841115384949275560861864374,142011306423,142012289464,142013141433,142013206970,42918232394773811676058716882440635,143087669692,143086883261,143085048254,143086752191,143086948800,143087079873,143087276482,43242988661935772078342186262139331,144159773124,144159052229,144158790086,144160362951,147384930760,147384472009,147385389514,147384996299,147386569164,147385913805,147387486670,147386372560,147387093457,148457951698,148461097427,148458738132,1238648569319040639745491043461204033138077997525316879355864567574255194065011631311767943592121922064853,149531955670,149531693527,149533921752,149534052825,149531627995,149533659612,149533725149,1247607548287751868524267725304931480372203867650888586679026227437079297738901579761565940953425610117598,150607008223,150605697504,150605435361,150606221794,150605959651,150605369829,1256566527256463073429950581705751587363051161503194075635064480381965529034452918874814963538294778991078,1256566527256463085366497494427205257484690449639827184818626183840934465223622223543089450926512038580711,41945350216704183943947613135671784,127616759660223279954587549687678734825,103691467250351550634766848806026088938,43487744333112172858460556668047851,151547569558994949788781544544769544684,43811946032154885476094455557788141,44217594224227918884573400583508462,44542112777886345611356556604084719,45191149885203199064922868645237232,45515668438861625791706024665813489,130277650313516863535089566612413616626,130279110805469487187167224528493482483,159523262527675440884594720916302336500,130279922101853633253984182421229277685,136926386599331871045230000882409673206,44461220852975272587126889360790007,44461240662433752828473741698601464,44785759216092179555256897719177721,45110416416619516040888584421904890,44217990394058842542234905365320187,45435014256477161523720047385776636,25963197756440607443559670334099965,904926602734547821324675387501947107817134856141185455518571865475137704686815000854408443406013784232446,7963598397439633722565152846991335666519047599844956692146682770909641600971088863841736239739775594382070271]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 975445485746927140328431680449249082608974827224012193073891482210929544972781126349586147559232953610982769884455097132049331835382330915171094778337225351175478789728275818859726415485394271070420847322117518327827033027974969990564215681776142150925132716606578382544485518585111646910564649344654432228661621475568094870613719664852349076188612071386885116254987219324663379695258716401557717626418481191749545290186505721265564175957058107221326000465011239511299354480397925439659096354014274078547520383943212855208040619528302921484922930113719123480559118704187408094709787416510199670728818922741097721043049140206963225186892828205538175559522901141208554433957210844345866687415543668699455375401046420216830901312568061132534465746750510924764360860034130936811030991946610928940758944445849980833324067675442978203670319082379833931612732097369417676434452337249668104963415579202879940239599181193077590064735566930774988281784853216766023708536942062664915894828638174028206386222615257257443355441273270724223694606365927428153767630574946928865295026198452486567135032395309132024751751996837724651836481997199054442094159273877556723843434274013553698682924860113093252383657216480855707376430695081956264060486390289949173163718513898350366604365889093319075283081850583509179492551611896761191322958540760291542788967097330514329229379785337097368231520681972389779316723586908568272999352464101721743472495206799024889402551147429320548359372611250441830794352593843934815003847127578139802740258740007931266671062680254983320233880718955086916478462886709780250599826914414614716308862605737579643857661089875588208644644585712928112322850255584354990365964337733911284309037315750060272719731433139068056641777212166587784789402834505179669528579638976546045882779696187539166629346399310444125276307671846054964359950496705397950242292855275620485753333122400280292461189886747034191429942916709115931648178518138067335653210040546904426572437581561836475187099423977478538865541880353008800874811209994281908666342703329939369263344777082915427407761454900683611380158852864277403441843574566518291259787227103519969356375586619105865935537529092805342227720668181710457973616322994378380303534602970365998742130078144839888046211227531406870593038406834651865773072800663911901530550706435465967000709352329190117991031874004797023073916308767894139160794134273311470375866952597103444363924537319363973317555550275999444472375929784285479719029892152709766895151637844022308102512053067198754256648647726543651956880566326256402481038023982699751741015416553132006192073569528856242636046332812094472962965791048106313740810912888001663055520045807795947083039513524660484322627440297802408938540272902553931066437976127131668265280360520322784249501467811744988865313712552769222548857757411773357244645782951767096356087726091874966238152139738847962106540104646494897267286382365920698300922647398927635581128928204181701872595213362175929269063341888301427281597823269652092352116856680404365968799861293002676607367034965379291713266460574192104085038626835184442982166255302432161404092054920583181860244596533969576550504999406776034000901801628845353331043496714861308768128216887511973588236136566111902320822930390470506669735826317181468300825822761143282518513215230717166954936378420043368494405062983883326470503319349871988312655584867436690946581840298945227190156631075312746931049247355742568058658194052901550801159359721841449638770248196961886533211084091156374871964743624717316068189421421594291141899710971953267727586800810827410130602211602510792767041274255630205797004552230919938616019942315151685500186881388251820667207438161414382882031156894916445462281547370925982557142450662263464318214662532464897161445824867268055699585148143380183437502350318996489034505579558882902488586846220686841060018193105542533618008700491988605705166340357902218560764287656002043610486779613588445143494473922119246)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [8550734043133092029537524939094733295872372053810272753386457163459993159468588096060225615024085032392299009,36672854840490146402280107889758722,30830976061325863755319075576123907,37322020676646271670718814619046404,32291636424574613711617968346075653,3089975717721452691906410320390,3169281252668908119266956415495,3169281252668872081673844429320,2733434475017242671953838477833,4437086614293784211702045217290,4952064843050818288247934423566,3763492480381300689683561189903,2614577723545570838075144278544,3624840776211147409582807519761,2674044787859293618926168248850,3941850147122770305940413682197,3307908778618033211142551573015,4674761435005335321266385850904,3466384448673483194015612342809,3248480404358026903089242706458,3248480404358026903088705835547,2753243933792595895187973280284,3347527697054273456135469601309,4714380351965818014969986159134,4575694797429831507103957062176,4575714142308998702820923478561,215350837716757361802056450171237143074,4575714142308998702820921643555,4575714142308998702819847901732,4892629212726920901417802076710,4120135278462438794664872514087,4833217762395335503453115126312,4595504256057592763350442840618,4437086614293820249297305211436,4437086614293820249295157203501,3169281252668908119269104423470,3149471793893482829642153792049,3248480404358026903089244672562,3248461060364195340917863092787,3248480403177309174984658391604,3248480404357900795702069695029,4496476307207441694694159094326,30507200271690417942902501370663479,3169272794910591342927906902584,329669314667782337311174340452933964345,36348603640773628055414814773613114,4437085405367964597072870511163,25962722379003041012127721604518460,34401264525766285732600836907078205,329669314667782341886975677055876207166,30507200268063640538086415674380863,314022017129242251376303027261181127546634039606912702082865586060518429905168103028990611558991754365561396132942400,36348613619248818930118715507741249,314022017055803252821576434748471955295091573847736313891360807199234163102035083474722783113356777988427444337611330,265862475865004575045682733644121641540,249914984625695158228618696735200088648,26611551472501989533895802172478025,5620457541502900817219817707998975871757128270,2341300877963929563555027906908830953804368,249914984625692740376979467482219418194,353584789282056866021444330250694627926,2572472061267022994137471708701520252988900472092198638274112102956801951680917614452185847588290640647338718504847250008,2373932095302306522208932002361829561602650,285803330275256584802972368094839116382,9318387089937058388434854444473991839484224814591615701601,36347989610424589072672802137444962,5457542365090717791638472897031096645963178627424241520360737930449916027087547507194785139661979442036865801217424593510,2308629782568823610469485178274284269998697,305740289611161948329642283204863234667,1227449845708373803648057639792750211944938667548490027464463261666363213431585695368601251748696863904365,305740289611161949215212099532488086127,372203474579307724337596985681841820273,3479275619725248328983523385117586881175982707,163707095806914341065460975316924850280854010991224,26611719851690145441419647567270521,249914984625687902164655582358061945466,5051104882929962842476510155389,157122042436485520159703673733862617460938336801406,25962752094399687247816819930993279,297767842768886324380384625457659941504,25962752094407951443202838046872193,3961659608259324773984574411394,36348613619248818930129712503493253,25962752094399687139712835882324614,314022017110887536378396587110164285953712904618168697661616330672948036282468165829581222243738150231766721724781193,314022017165931501794726070237133176631075426201560970154817482637571033031608710027285764964291317498987861187334794,233962301564917945138872997732151693965,3248595252310890292860302922383,281815159004980933183323050757386932880,10055269135221978178495626441784605002292187521165859853321242269739293155548791682402008850752132489941193361,1256566527256463073429950581705751587363062680838686945850123974045893144420741124021665394618509325079187,200727544564406592507241439458740343446,28559851265248772599960081387229848,22068687921332918247471179847045785,265862475865002155865607695309296112282,265862475865002153651944363268621472412,233962301564917945138945061923259388573,233962301564917944991317059540984763038,34238985495089327422093531833012896,37159860451945310204367207345001122,1238648569319040639745491043461204033138089516860809749570924061238182809451299836458618374672336468152997,233962301564951795799709984695933473448,233962301564951795799655930503409701545,281815159004974888111430989679873495722,233962301564917945138891016524679582383,4728248039213607473803321072649480717419745969,265862476172013705378482625205320028850,751327671079381300143742187551609514912241527158018740,36348613619248819002193903611187894,36348613619248819020188510105637560,269408099156990343750078204944663368059641247310123706,3666789717468756055520180534594975302442822852179804280407148453794494,5268825141150053860269454463679,7405832655303098032860191660972618321080153553078332101312,7405832655303098032860191661111268814701209764465127920321,4575714142308980684023291908803,47489730822237565450709589855320293242477733425583309436134607643176473290,168821191800840131848027118312841203506587338117837,46826839702944776074259020208796829101930893521090981702463574285910282962,249914984625692740377231704246262076116,249914984625692740376979487273428685525,212690516020829156466243086382749717206,233962301564917944548577176378059789015,21073660857771418638787336312859456115449343484269751027852321592600183168588406871641778817441090071821333982764220230505177,10544766676478624438165159962418319496776630366195948196570,25962752021863252519134941309997788,36348613619248819020208303999816416,180786690877146625427060645501893612257,3049099504547007381474554782094345973371618,27098388734991847698855393933857508,40242836246231619401088478442164970,5716005690453829319751669583890992020991286702870328944601574228398828,3248480403915305045320213467886,233962301564917945138872986736766784239,348928272010818129802198241841128772337,5716005690454001102929915392217054021620731186371920858858255186170611,3248480404358008888690196353781,4437086614293658086717048525562,5358087406120805716087221326587,397739251164516792961962750,150108592572061697131745761027701447268748952165399842520060801711711525525014066303013610136197501696,2814859607507293618933214021940750292456196,2991152096374000095274051375877,311059148814575586827084950650304992007,26611551472501694385977413647635209,11683460271360928952060639893885708,10073617124149898632427495188161290381944391784619754899194117573708738705484279868884417490760121511447728913,233962301535207383458027994200604152594,52093929536524157817622,1211811549972355653886832222147723247557341803991641366693368854249676407064128688182227353485002854732567,1229689590350329422903261274338930256025602934871871151431324104834327641966579192677094864699250039690009,314022017239330184944026733050533771273650501124381771475105941207117091288942030170299391559579134108527756237181722,1211771632412906989218801736094382701800629770893993955152124192026617306997137905114047844753077182763804,19148843016445345784024781799428895,233962301257902770029004739477327876897,38332765753885513819832810641171969412421586363913425153466966894062475230427174519084541686520822260207804584738,265862476172049973448723401007897776931,43244315818292582022928887360525092,35456068712135365089832117687948070,291120891097433160043116039172976743207,2814898825899734948486219871193763530478376,26449272401930184010181749831209769,236968727547448260767086522290024252662352056466834517009813836590,28559851264039846780347651235779376,289791500535351403996074101564446774066,180791640716103037802978328794078909237,26611551483382321910427464744833846,16588313337521010696206603582844712625732654186620942545352904996381764772857221471472906162770745,233962301564917944400877120798183134010,2015838965483185568033564449499937298326956250369031940229898281883492889244308284,36348603640774365979214356245156670,2308629782487614741473922008970908514128704,3307889435804919377075757355842,285803329829580036330057194135986017092,36347989618887069809970807240135494,5538237673780933685067135216825043688569698398465867631101339700987572818193532573998165625229801571952899765938281354058,37484418636611283793597867063972683,200727545634048443732645679314963469133,36348613544293647100473241506714447,2177932774376709174826369230320620253516629,281815159173355285635898075109173498711,281815159094115033863545688613008446297,2351396536044197859458432786012499777702646572379883864872907388151136598577653094752057629106517319481579382443058660604890019107677,281811264772427466086040704641112740703,287035709966332748169406037155137592637089285113467663196505257839532033977594210518636961818273026202426829231223778729743455076,314022017055830129759116742515212767413915184104918111506898446703492513141345608446848169688427399409251692820140901,19914371984280752450276400072592597764486571597561891083544396689228626163215282312043,36348613544293647100473243922862957,163707095801495743951940147488657074507309240292209,314022017055816691290229750358352885254178130376062852683292572817464412139504417978096738728433845614199158475953011,291120891097433160043116065561255809908,353584464743682867896637870471059149685,271175493397689143943090824959410082679,187094957726976970039162845890034186829895452005241,1236408824576862847471905569064901600226356897781982292278914437943373630816297120498620022690449773925243,27098388727737259745465289083917181,289791500624483086086589599843102626690,353584951580955029456525739244800512900,4437085412451604391172205089669,329669314667782341886993695853505942407,252563705030939839788697532302248219528,25962752089563983933305310782460809,1287211732447319390403899406894977692659990164380324749,329669314529129430709572300759698510734,305741506674584039602324779197553578896,314022017055776370416510098045696733687723499076323764523440636103509391325580798293113925312567856086260684022715283,35038538814248099778919937963356056062050715720151171704726138802114387807077059096815538551678928209492495614098700312351639,2700650360008570947728389912633887377757082,329669314667782337606862684192157209499,4437086614293820233901189403548,354245183993957794326849152608494523294,180789044280397931634582743388680098720,372202663164052316589805480618274984866,37321971167507476194809173950993316,153389468659236215018304514368377879316778706311739661174699457621326455023813130187848879901732082598,348267877318712142683245419468543038376,212690516010925636152086164764332397481,2308629782568744379888528690664498496017324,2572472061267022994137471708701520252988900472092198638274112102956801951680917614452185847588290640647338718504847250349,265862476172014913714006429475520648111,212686865157322237048653658938628543408,354245183993957793293813470082250150834,233962301564917944991317048532981879733,455767690506018993347859384,2703702151933648721566110946233,40242826357218857711308395393848251,40242836246227044608562604036068284,35374384433056663080494796507845565,14585825491345157338333083522573533895153421648761473446606562192151238956994632205907057782657984,1756051844082955568616766292065131388209323134208327303361072098311507174714731635149369349060,116206206337925012303971976507378316105774022394933276991052477662643321284097743702053134721234342854,312388539099347892855931011531362997191,36348613544294680064089377620136905,233962301564917944548451073376585028554,30507200268063640538101809642476492,2177924134394696958790757577728824579724237,22068687851210498055109441380160463,285803330275256584802972368088396665808,180786690887019922300471196623978009553,281815159004980933183323050765439996882,233962301564954213651331188547771995091,36348603698803543262561294213354452,233962301564951795799655915099240567765,169493121820404361766699523365744022491,19983809010063978008470333803460376989959361507,180786691055409991231495137509729637348,9220546855156625615821563300950689968967005640846692324327,246647580843333732037694440,1110806607909895119025172170882512439612397,154206999769849879935613096073354286062,22124778550444591446594294754788921208657581039,271179956122054274515806374113321948145,22124778550444591446594293426587290517248578548,36348613544294975410161736666747894,40989989524396980093049301631875915991838445012199571747742120276495690095625120444325033063960728250606718545580984021128191]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 269922798212953177494741462469736821157559819038837805544242862505201541173232267127772812704823267042920958478532086288068498272498812877725542942230888399886476868627382000465256676081529810552535926646217296484147188676316607436609778749222897930571283644123362241256947966074043835463647095144328805654555357136987281386171752475721135251486347599805837560009749030064005355790672995512279702417407258297468746248479824576802589035968882845713287742947352687526762116988585220010529492960626489693168775025150364494539399930933128856451910785508809589327632514294426316350440999222690239221745242654078227726670339327866530620658365290119336919382406102620810669018302741607154389472771516868990049677962662785646289648006108583952557332552733901428076005077554579393065660592066267298546299363004745801115480147429759755866149369977350522275277874405543906333289483382135658980267248565824801846623162015327590984319259016377515542530553892104479576063756972977610793570255758139829080597096407074105451488645089156912054167762299692428446898480026568888406411887386157340664958286945781559913122525766942086432584894540269465330975612932409086221753349494185661915277188711675115861454487376774599358770714654527292914359372170219278327897788475155201409572321112352762482062250461681604792027590361927327827970121139129023151133213846304616383440388228746516529372020437770263490861093017464501498110538896608233878953847491969987659221252041281027689459088773207257725376824956483416825429167189716375469568013541149908887955107960601454999164082160165070691746981126364374916630843814666965949487443622431447490445502939267769489035381196481645605788470921692467617842160183572851487283265420614560686335538569412111507425587816799197335470582876581549146446191857919460523116638007511284424123588270132182840615978571552006752079229618252555372270819780199014500809962126798305979165797614830916088407006806042224801298834354570995866235617603542902929763172596851047173301151836186498037633867142419164593892596132861682661400633212471735059814892620916395449039666065878760456888859110783709401071011815691626638939805480131490215679458781568664667520216928592455860769749182947419449825269704373866124646530838088262471260191110104387152950803939636104017296160732096539779255459869850310383601615452465401016541929812138800476814190631127538661984759206387044769755530620017980501265395091808492473363058150625554196030926470994347266231800258506273716097397231383544157763860640676746383541656687796988639144424346859209426943305780497364704509638617218471036106787932444235764161387452896003554405137140173881674536800909260587839765876389644989681195741305656160465249687277487007326889095713301760084338285636055793801678876979357298718039745064043408411341780450716828633472663712769956488204668020748880005328087917411608602156102952161939407898456681922076267748716472917986405470056972339250373611050402755005201312705537525081193279970701538329500917160266225396087503161985499825150722568907001869622338103803519134334668715584043536193245452091717603364668890766218596632449507478471944252102470771234245352080062596404382639483733891912455307761128791820796349580361064822058347322486362766247207873824926518106829830467006764634516682609317884643213612535680667221733024547609358683878642108012211505302008312559149840263592589305292490371240776312701432604849617482618467342822656953902313953044459495161146197822073850015691734041780131996464009083723070905737593194725843101687630226591924188216454813162926628117399816708212661143839909822350253434317302918092456099962990135564902291262161657741418608476951026015816112031280873335051090785685595892884867420363268336238663628560132978197038814715081926144152797507577574267384844163877077996675115885095498610409789347053904787902085116840910260097751480305743648334963558979489674707483090138069301616335190882005791142891146090924207604978427369857458647458553421888054941310106792336770673911241551702337536194)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2901971893276794588750624522022908462208099,36348613619248819020206103096759399,4437086614293820249295156974697,28559851261621995177147189905331307,26286993318060046896767398479762540,289791500822568000662839593871653606510,289788985605692233279457030375621661807,571203542524704830630848295166756127024870433028774185209325961115896747272259155786926723098851045119120,38332765753882233010446342132381830480357858135709999254316504785062764050541392025722995985517184813040459158673,180786690877146625427060645504041391250,233962301564954213651349200745378911380,2308629781919647840565619933301245562066069,281811264752620426047860531181550572694,291121621264178891503251301274023040156,281815158975264327168581900466495165617,30507200413135771963568633870554305,366235503505422981097863225962190037372384896003058455452763657975198383564180610473564730127823660111866403460157335083059090628,180786690877146625574670626888589120710,3169272790188170816862733472968,281815889647095639286250387872257676567,271179956122054274515680266722927711573,571203542524704830630848146949262517047941770558761989158532040350643774489587479845507082666697174390182,10544838505994917615988695301111162089145938901406823224743,1287211732447319389738636352083324209726735972291581352,281811021314183953288591506789509633449,34401264523347253393620483181909419,314022468416377922510427115505828075035815882473560717094517924161369985794700915566842422269558060532605352996345265,281815158975264327168581929058360890803,119857585710319015125355296985217002404918193132980,271180036964461581656322212317681587637,25962722379007763540757770020623799,571203542524704830630848146949261854453296329691974110053224757225574371234192628426132639416043192817127,1414231471746013399232264984947020534142681321708926001610203449617264487696186426635996821147555668359397758156459385511291054560758,1128797416086350198705461356924265546373224898646054548306024989145537215353234908601460085107719985926595859920584045376667588542598767035175347719369894155089886875028291258522113535]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 20351816148325904930478054058186062616101719778982548443753644574216745723777818694173349507420623666573107465141610276563941275691299562987910354962960349041999291115287202098503810946332574724225535585410225393670423527399917443632632027813094231697283253204606886681461440990321380020223927535562865695357351117404148353627989371471390194427796210043450826439764463319234285740555669473607564996919882014009788402016475047851102669881011995215759939110012525152691306035305267833799772678478863467981192917105673486643179883312405294888018747786736605714836594690441123180790116711761269472422702005420865971974532177835355330242093203316235126149193742336128538162330902234513517723124391964041757562345824036449034805069111042731368371175313515535728723279602795373632362181173903714412571431893709337775807271512314846158833030317951094816664784855969093843982354858405658347997111178124905548062478166549967830198880013350796475585943398146778751287348921461102362577854282601358274698851059901912323273767769874559866105097094386749526962267850272931701311761210737537317143532926993673331544467462398638630897386305564228466976301072806697647282997323002654742233650459861001646114387331131294533737519528796425357968347970337657910353762660834542826335642496316670661299979768722912996067528345491349336421695810400813054956061862282186253667407545607160022872546838160877605922547357089581318270348164395847944128891786930044860107217900965517128879625084880712638441238665094353499513191593034729068479927031391378245226804744487209146036127773644728982542857978876560064777192934441911505237680136892727077220008527633512258903730004764735807344644596080416941940679069784211148534480306961014906995361469504680291524638712897618271237267000952105994457651782490617120507561420690552766500330797057004466545637582647330991608774615089554362592902581411268673935810298985593484948126180174202746683147665410914459422623187316296487221372874438995697870902416931552448197370464819253264880147358193383149548774293725923544228042671598325802946599424064531911374691250178439833455725357406304052990520038824354342129075777870910208687576431551497646804779684286630131296294156125399985594759536631978867182554444215371113052925885155339204337090122833613452536275329879364593849222663056035676567566951825195215709344095733350128786477248058019784299087057439877669526088069595670415982164990304738476222716935213493156264519442757427766204142346734144417847606310147728343709196921806821736526950995558995470584828436558539686624577735225298180815626563838397865672890333926463583443030364289904445998319119989669809437023024746130985258142721061123352222610616972936398238525488980082201003768683563186800756512360999495673242979698969428702434551752932188525402689290420866537189368413830949574820486886116438957281446497900219418170248017293855839128509822782136699121124478637869374964)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [281815889647099267244372945263656179278,82372764755738445071264404416662426680610484831514864776597337804528251714338489254967431662661563772028718257744,10691910169163352806344408622477431478374183553507003209301,30830530399281401352353118770599511,25962722349988821341376621411341912,265862394705648344612942549387177367132,2943916169519694873247561717574021342166095454,281811183622980802515359192178484319839,265862475835275876673440246468148991652,33103002145452433817909320525551278,271180036974392908297564157524103141039,33103021987555305858152680596969137,372204529363633854591404245344308795256,69726994937097757645367205438142316217443399620602308356106537747262496488545277026607781862441064315,249914984556357215335738345605862004604,28559851227771334232054041977853821,2373971975063193693958798697673589622708094,2341300879343272075559443289259857728182143,5620277838513471104152997434859958932336875392,285803573386873259675482277098955413377,35537218121317955232211248051066755,28559851265248772599962280142051205,351586728002387962581041538487933835143,133425567624,297767842768886324823232579614715320201,218001829662727834746766376423557011338,23059329904700641910780984190823566856069158795,12132547385303202917453757443495250948194932620,4640294272155830270119013755569006972033655177921987240770378946631504350802775855023025991844804907417957857694083815309,4536115777825355249546074101646,27422946905149826026989546490664849,1043790776749645023136904899791837560531295416724886810716120259211424945737385316382793500669240475228050,1426203646406363384273394833299,21905774902143333542426947486848916,21905774882800077508576728058009493,32291636405231357677767748917237654,203386325559850936588259100740848555927,23853123972658047144816119916894104,36835133924361464071286379633547161,36835133924360283479665662222243738,36672854840491326993900825301063579,40242687689799242252896064964663197,4437010451524300507314308257695,3169277634155644652601455581088,4437086614293658086721343985569,30507200270481491925094298313004962,32453915507237153225034192329906083,5308427139790646515001352918948,5427397541800995218319548553126,5427395123654208079483262867367,5397655544949697129464526444456,5348137943378281918468561475497,5556111869978225804651614345130,5516497788721093635854842369963,5467011623058127387116320528301,5120204632899912386988392814510,5437269626206829298261298419631,24502874092334789106400322591856561,28559851265248772599960081120139186,36348613619248818894087720539559859,28559851261621995051026607250610100,3248480405686318590380841637813,38332765776285422966800138311832735751178039688034883409751703231608780178625917288049898589560954316859222628278,281815159094115033715935707226313070519,28559851265248772509870494774728632,32453905642403350847580440816523193,34400779244806634040597222914267066,25962752094399687139728229582411708,11683579128112548269898104159213501,265862475855098636879760462186579236798,15578039514540277747539672810264511,16714646801676253789700927842097088,19983776343617473274591194992452153018038884289,19473054507772880967357754018109378,15903033485536726505748238111872963,15903211768245787010152249087956932,15903310803448929840574241018222533,15577583899403343360427663064012742,19983776342956023431629691417193557049031792583,314022017165938229231543351748367923431874155499664813596219129459836281173167761550795522548499577461095067897927624,265862476172011286936547585587996530634,180786690877146625427060645501893744587,2572468366427175126805094764753351576592781808857436510680400813875761020921063125489923938153284099787574935449088661452,666203901988613011674618273563366229067199189790709673139501387029068149637748850614674735226608952919272514224494542,38332765753885513886610930482814058522206443358699119302833606110056937142683195104161021138411736024788546721743,1287211731688832716795413882423629771671471279035389906,904032306555553959089378864881746533872071292051986387,904032306555553959089378864863612351303845885512194004,1287202963437332084736957993318950218541094544068843477,904032306555553959086863776766251526758219632680900567,717521946815713447994360788214880774310993818040395215279027034072,447606166683197760683615782468577704922341420401486074406953392089,48552154674371923908571,1780496275798969401651987640326043926141940754932318538368705783703759750311891675623570118620,1731607412366941735581544943804218850276705513484336068353438412919254599117571594675168581597,55635704398676391729118,330041766593454182076880863,27422946905149825990960749471700960,26773830569670458128924066040616929,43893452080509369971880380652951522,44461359499843887198057044671305699,45110396607160740651623356712458212,4679292695386522060304821386156319497177495047003306529822060690495991186503552347544062773880945450109999077,5546251880586926886283386460134,38332765760606388551110516540884032505542761559331163232317786895281417337582194272805080617257954315210355480551,4728297049179121278206568344148675895746467816,5538237673780933685067135317071658155942427675907843826528187582140656160914810050877785440123512893133869225325914855401,137396854984113955652351916431498307187780703229930,2430953611362396539340380868236401094297677196968004233141626540062892783187367915,666203901988613009486366260038496191397149043123967416082430648584420435519937262590331671082542190569705555313661932,44542112798440445962242664922519533,1113222863757152878099109439111237051248862807410628403346775854690826987361474904223899458309805039523824,315254382336947799795318453774739657855175826926823764562229914146908433053484601995588040810638447043210060647995378,99641144959244673153506194373277992259805257353896357239625719,329669233399483757972621903178487044089,388070205934956382462777340,374179864719714405113499479396003912833749541619603454,271179955834823167049694586140132907007]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 198098751524120846430271740841050523221322068046870797233744086536964121684547472966297650173002137266774711379677788318112281424300966425639839633166898162770773363481675326918031299599886428118021864097097204618421891789695459111889029565339183473317254368842319066283918143613429890296383495996416192903971290001669202896020966638328653577768732104086340136923408774469136063005808647646311128202529817472695101493740252435475787592679803837904805362204245170309701348229898315190140720047551145135609033878098641168814722859111494796683614475846459997503486338390296898270221272129264297017638033120454630184568971153185326060639325612000553499642160113231093534569219015723385153939217134153078837818184000084368018774478202912872720263059616483083279226625809154818190051102223288426169593409572057872587107327587600406256055800355056342378241991234217309781637276007332212665910517010565835067884414098265962096261350954321098423653727230108132985030333821472221099144855684275332937184505659496989062885794859301120941967819587082520330306541814420146178254898102286304598736193210742082640918516578720258707104150835844331866370676837962475571550118752619756112315527683410595232396895018194358129807359638621783786929944407964334423564579094558848048297245061083037637664239607540655091243387369059744791123345357589287192292782278325517137603510545326543411399823315237480817944366742242648178651536479106111229975678807151557309841055387230891562826900768333562867463186651574068047783547007370880572491867301794041400120770708555128660165131641485373714890939083084760551327705044464937036243764286461385060248661335517412652575313996757791068002115189496759969551496481475420036727411051431600520296097523658310362285751251322366755134264568214117362943178856894529385525239689192685921283825904572214585476178791700549225590187888473990226452923745098664970717953553471918339425957885988557727962666224162350232503013975620315227834641449377011470226811802828077772939694022987771724138633929429498051171767162000303239894043852332220519746657299829863607886424673645512184017526330312136454498128754780788780331008675609113996067789297067502296140662300509834310231618174541190404785770660275867594345448392903395822390097240807194722637412793079574285542150128440803647324581662250893998440715149939056762622734771884945945338912713082541888646206959274627070703693069422847951970318118754672406896475951424922281264193247848688875531396624829286887156969803542280691615367545225863559290428377921742862050318377255770375144579796513543846553471188933300411909377700589571373058045190172293829096225869934431781789474069456793718811517054753966128703908668338936896551936930225519036266974544651512597353444381108748725277596368720875660252679545886840980190763872550899470272235951555400213440737844718828588532312284052344364912109907184529579179671553033953692520301150005489458514035456994747718080838375750883688320218320808716967720338393482922997421795952692616971063806791280368625702502742011080735016319388065596285518201356934443620450362023792273281226043563970011494860400858789600807009559204090884510893085686350981786589752577028825071412514937289284855405297520275029268798535663608120500878237104729070652821829267823419415271878412108611496550527245101006886183749441221)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [33103021952493062383989320865028096,26611551472500956498200064340236289,265865153430275555696502343447651555331,200727544980378624075911516424575162374,249914984625687903788257317617523234824,249914984595977342992982139211574122633,343615579244335682777777638743204763831,68034853086461600340152,999834466600130817667909504981141722675341968474740922,26611551490636024402067829469485246,101210691832,30507200271690417996972081419131133,8458994099313908439651336428030901116011657042808981678854642436219482646293452764789007198495617046701775206,2308595886605814757216916190020372488526183,2703749302401941072917420939625,23059569502703561583224357057891538744301951350,40242826342706435105553232332069240,4679299420362381972530396700105755474554984048915305519800747950518095123431061157994675735078402449870002553,8458994099313908439651336428030901116011481793282216072190879297662735957630770476892274500833725140057561466,289786876145961771415217476801295686014,610769428864966040251399930653505604687399105392123610257433657716552858441147997407876092189128018493731108588460415,306411555902646015009340804441276094850,101210102147,1547629772467370405609456087153856917582003151761545608,1878274002663024733792873033369696287534821737209183457265785256543373255419147418635209906572,8458994099313908439651338127895837253350084577682758993749383367136581787210977503215012479557508969353288082,567673484587659574785013743766971834348718454776549023314536246867688880007689785442008965020211752959100564189321633,20562234534143349747809524022495696761020422565,36835133924360283479665671080614310,126048834599448565295878040527222593087793439883765965049337935371211438352853695362382703194376608175,39593719909542588444285720059877827,571203542524704830628966156804478353938859185945295621413701251842197780035392003028045813696799061416409,69296079661579538338133564833185783570120843015090346810647677606308736322403947146390991150719635271479061486061,69296079654855929209640774834313743886872956513728987066660049849098383158958845745036273441841306308976467614195,1032592053038682647401581125464669685336380184992976819699805456339667299546994297049897820815103610690046,50912997220883124372104386561958171381456861577254295032356119189622626815]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 22500684403153979140024343020698976489471143445220495293553363054579474010884561863152127679030461250603874879540812950486852344379031186522398570510792920694430800120209790209987293803914814814747067221280348537059256716400771786008009030781750337685235498698835608141051720353325043508221705782195939222956219657141636744303109626343545112387265217991392882141351502560760042468653540776649062635254710882448877999108076636758029866424987471848456099660184726041660605986140422889872772984453004988359511104215559990138267385634051498220582460289184604060441964727717611256767674274466163711773922273731337635101287301032004637667568091127201952840895835497235348867443959156611070716133245542320205367895754735877623987892238625452000090404619210203059094517058070817964569049040302568987018578554200838288291058453106147003889776307691557583432386750988020127364829572688589842906695724369617074731675898994246028075000047278262610969504420806236997217587102361952459339622000313926880244222801956104780665924293782822335092787603022869475164936260271252170100269449482393293742219303991552222479494095496943788131036599671857721210241397308590063943217996701975820044756492884210779510067606770885067633082959165232161250449998855671167557015354595474879127773017457751650124882639101580847607365174751452432623802550299332171655796354484023983123345782971300527372114673160678294872054712109249066107885989491899464558820700462013969115416390917140743923101385865671621413941474661639486747354998075830792741689106735396440895918393929768336539966204075755229966290019007794682033225854829179176349771913669199898487413306260141842551016780015313708709588210070732689400392394953869538700062570674087675787676751230171587903525686961001881415194010810906850107348090974535800891685308861382715523875128841310716711993059606852430172090853642986261999400697529419704022874790520015506013752280087924436335222189131127095240501892712705086841532706317524288348550661400711944724760246476090233413072910365045223416399038051818588629799110931698846252288891060260101039576747793515331170378693296342088024321923129166502796393463935375687548601831409635062759778243589209935852305067590614293575009703951329453099177217094055994824681070884610514608943522140533078307975964350210041398978360477480609283206823979481744507777663170010346090583720058808193369413046937382462387652853130920879467070474969940130183992630147875277016473581770639755050314744823036781267324616774593389700504115346034181595297133034512871213642351693516735138265806789839622117941729702036280168988007150846510244882260778189035959897354884799912197205113268106314228547979525397648527000232255473168696629563683795195882845282896254303507469558658261671290871815064430325978318096049033122013899503697272217402705846197486397039720700150969596000125605201215226747466950016727572952941516358674589386728622586198667804099551289136123289)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4679299420362381972532385385967365800583270895829992232957018943509517119819016562918039942055905096561171001,218001829662727834747757170540064905789,65887010150625506511631089732596156705984235308453672570165960,271179956122054274810954279288916679396,13045727560882080535408572310747863774655371362589943601968,4679299420362849231924180227408115673133487297249802664362277064110256281877922757967613039763690689797397397,4679299420362381972536365307739938867405586511898521034511894298236613697462253927128161003238943098023287702,4679303900672786232908285392062390009872924280194287916359696590778711137316785470883734106894837671390190487,4679299420362381972536364943193090206805932289500176549699103611626650912884420124547982310493427111913692056,571203542524761874104784257102190281129170205136318209081236978499653187842651572527740066844198511418265,4679299420362849231924180227156148466904280435085215316795262337719526199119942002577651049915446035885431706,566442171894022247309630215264622278135761085788813842047332046392281620998405922418005763085766805919896020073946011,4640294272155830270119013755617898819405101302712282869585692903421780194987663109124598005413171417569260013842738551708,4679299420362381972535369932692177772360991787532926903606543134006361567289042568759468178390746676349475741,4679299420362648983139563249142277185544115618042470371000740349254773834446385831665598006613689402541579166,4679299420362648983139562520641442600895714023244255312181150358352209189894065362235944354524582450588392351,571203542524704830628966156804478353884926128574535772176029981914698059884077852296039600095685052046240,571203542524704830628966156806287826296915135465432675145317653615298124675828323983694393572112306641825,4640294272155830270119013755617895835465682843992429937292204022496739592250758325038293362629310058612277938642485353378,4640294272155830270119013755617898819769351720004607070383092010951189989983114391446874165647886244395304567318715145123,571203542524745576822327108393926849252898433817388117133175349414952663838128783691022966125482293173156,610769428864966040251600199809976319332744447348398229525422750394945331770158217616266334167403786330610409781959589,4035079456979211080617131410377213184578990325856014788460184395601752020617321804244372366648803292730756976136027216806,5003423161261801801741108836843326010037980101808923282678045214072762500111456489244891978816511893561554154029425204135,566442171894022251137419124325976365135240297839334087100116570721239843661544481333746294647652983971908911911508904,4640294272155830270119013755589380316100668914796848830745360716696469432471791283937968199356924906198617853432147581865,566442171894022247309630215264621913833468937486295389098464715698594442828858647011638555681262982239797462018661290,492563410275782598786606962097504190009286777687391811953960964191193994889706150393027975891576904825204295625448363,610769579245090014636780094726503916238170885853680770329028869656194860949815433764230636870159312893406424338635692,38332820851611093876219894542422813536046288868754802079950275656500874836755758970474101962613582343526651370413,316820247726414318129568050523224741610114734845243334383355985264922858524558939271755142818247282472276007391238996330866121646,22478475410929719332306317416314324335837476365284517841171931449145039771109700417622140305207010374979696705821873090436015,689573441257754996215200821080596353256269364987596547149400407018064964322170258489466283972234047594748867508280240,4640294272155830267879269013440094609515451453846432959592612436657715284246001359084979094663320988036130868610421857201,4640294272155830270119013755617898322081864892925640714203444756600940094531512311776880564949194524409763001309363018674,4660468099328384247955190108512928417491705030678189428830120168228531191202621196345926394517638764518613005760370678707,610769579245090014636780094726503916230760192142492533821920326615638834847206154745629640771634027516899984041679796,612000741558603367726616764421872485667325489675318932215446328175277977969146332360707114357149725736159103020014517,173312929573676829829539634060927302626959513207434035762220245056672944773325472586341044479278220687231347247788271204261010358,33055370911573697172415540513910271101143904769944545408627384021509911342186411041058964863128045230699369617248770572000183,9101173711791128519940868682156030703420915386380357354161143092072181569766642702601934787155772724186553272,1032592053038682643422388098266414999910122467643982232587460231296879153387652876123259959141248578722746,1032592053138904838824626028812365858888120336094020516624863195515470697952974911730013977152554337934275,102286269380,281815159004974887521045105129060309958,28396621432548131937947549894122439,25962752089563983915312908680469448,4761337235191154090100611834535478012434949077898181440483867552628033249911537070166760900196919362632921118509652614089,281811021304280432974074240026029595594,4437010450491282843585693621195,45367538330292077071016395893336201737179410302398066754955601114633180156520348167893944291726614723624951010664086010698700,126048834599448566085065042292742656623316126157037269982314791254457687798148864392467041759308913618,5003423161261801801739468231913520897538606755099600730839360787964386766718146102151666810163671016276624282565417737171,12163225703032797015808861617732748542942081257566648048597,46359122283477449969444268855385358296922017326844488583882574307544788843374815186631728107386187650896337828701621048155094,9809162813379557668365207738423880430771185112591521815511,30830530399284353119661683441015768,30830500683885788332508126117272538,36348603640773775629360802011061211,271179955834848555524960163888471219164,50912349936972086050380362397443955109543753128050197813211526017609800680,312091797054005117566755629198265749332954565896629632293584552646066772989181631950034397513046947315782400679121580260348500985,63104804289001015689744899065018720537659132023394997755378295180388088946725951395042161825796096389485722997832347034239777192469547973260891763725427747334495231]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1450835013301066351051254028369531668277828217772547724381599262380378718773777006769636908275195170147528481901846069574834812293807787318871901561266377640874362760244314536775197849349513854384434374045466752234031411842473054616646529364043146402206632566720881774549509537786094911229684719969955547667161549127229255704192291533261176923586813422626627717840714840974858073551680878478351488674725450454085150747674023521955606594071181238562344290878688761403615384015892353189354719504238406339074909901832842501811545593799119770872058054338539284700817107323775417480575563061876991520869549918885236110092480933594485736415445524927514294698612421686116896485924713069155294453995083547503396824971284408441033049686848168178845544887967377858573787661149691676603059728350651579995200742579526226800504197534784916347689156243911828470449097431013875870298880321811114265264813983234750012073289888981670243258431630034959400374384618134748889310685534274011577816537619968987314698539252782662059333307863881151210140772792627553656467240438612285979912833621636573027144455063068190359370003798160829499885941909978208545566771180313231984077631468512696799622818288254419555445201298807226519592622388096279775997168430726292214222900644964637840124249425089270257503068907692642670778135867907450874245910084513439625463941772345982744474979522647148541729794284606818337022057250370936991418758345592381933902866585528999227792903788384282447192271624975854052644208023849176173977779246531478670287976655238498457437584226734486395770139129931643813764577270484260134249503628906852354422601613625159201906241365213397001082386088559488904891934907473181452714321316235922597839010526932125649802055171801471327234007725318126920670110141185528462376684343492455991577786521392605209344269860755680905525458475607042101069692987283478758977360978260673925543347106334507376828958089821590357553653103791977611012295783649325766426333904748982885747280846552116454341777623613511563860348841442066567976607387250788945757114538740538177951539462388443405082674594429375198984954371594655840515860713309526280015929384454017840972498698179944066038084705307264079967756670312362783565480049991121173799969414185407308713763389879044265734989537300283039434671996117680901635639939833621286648271776298320335842811664424695715521121018268671014981612207870759570819034543864434843907174098911050864145780326395692205931513277694340403679873006103472492719885959761536769641773701229900943283003499838822240175522702517987796082434840445210943924604669137595578741905540053777217450851774610248956694082233683630616125376886468481522043156906854058117211131326281988760206561231313290428240365021310112764380482431205046242643417460404197521581197000244188854637084887368016154578600495927355623244897528739657280115433607217426128716597484744824642371590778746424432352475015701854601913786615149137541993264944297624312048101691847115692710446656785402824711252004860460756783650145495595074483929488)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [270789598507611727236428107889952940860568381137727573026369232785749593809053323764914046621756515074918120170770970554052746289,3248595254672217649483201387794,316837683117938815281748580557368043338046037561620976882579091636328327066243140864008530268886482764924301505120571445139840275,271179956122054274811332581657615801620,610769428864966040251399930653504086955091352858915423983596438532629126850962554742525237875004766798213287312989462,1287202231928277182200142455520274339261030427176410393,850780496270947030184113091622970377538553910440664842034571484444,227315350220280950139801021908056218909,4437085405367838472092169280799,610769428864966040251399930653505968937816397716324407656541187126347853892430319684036326903954844538284584565054752,3941850151993125098955074542888,1412918410965138378109430670095694985932200525997808937,172475391963517868015794307432506072044084543626538,354247131343001714000621606652441074988,329669233399488593970904145081876880685,271177440786321753299694849295800606053,233962301564954213651421284744609406310,271180036964486970131641859677476363634,2836646320513669412425570823782266377969011,343611846874858987872655140025574595958,107066489577455947733575308234805715739897082639289666769100156,138253991913213185178547718289151761790,36348603698803543136440712900681088,11062487351322253089309488979098320861083540865,9119521699898296004205508805875407198134648665887782442793123630367239347400854700443992754389157975655816585,1211771632513129174174155543828771101998087149067847480720163337959616670333324568750935109295795614096779,19447578403764350494485233679613207966105738637,44706482361501828527117410177424940876819750491359272941528272732028669014604197353848259454318594815699300295184189004815759,2373964665282911193225364101751031268515217,314022468416398081033993376095010347465081431976241152787915347528154991264333422881997669557241556569345555553164691,314022468416398081033993424986857718911206222271869968101872137803999176151587524454011237923751707871501704207900052,314022468416398081033993424983873779492747502418937674612991212763396439246803438149368454062392750889426503954701717,314022468416398081033993424986858083161623514596070765500979667213794171602869846730171472638578533916055180184493462,38332820851612460907922886411916687219045826393291248359853035207593196272078794666217233682321635313634550848919,314022468416398081033993396468354414478818306837831127769685412493236660279762337824205181677240337229341293616930200,38332820851608633119013825057465385447685473354593246707998012562192363586244472558478267292319903202184658001305,314022468416395841289251247182647829261357356421959975021405373739088434489837484835100488073322174742356471891205530,314022468416398081033993424986360395674796435629714585853725316963898720000790176736570773946858548374489170832367003,135891462860972121080422508358254983359973771706132563125495102438055955816183320438879740032903650717,1710426761947310209280425233825980921723023016714685607919198444082595308983222232939907822164119924947052806446422640159841491874813894874733985,120541453730,45367538330292077346249672383495422080792098583455913254722384020660355937007787425716329963584141113371121419393684587257252,2373971310124390039708249346681830655827366,314022468416377922510927900449648908470881730275729124673657529673416596133480101904943593428441526158481554558524839,249914984625692740376979460881928396201,291120647708510662520489239448689253803,2373971310124390039708249346692825772105132,87990549363443588043315068865755395761305804791446375331438001,291120647708517916223070978194240380338,610769579245090014636780094726503916364152678943880790949874101345647304694173177080447570545089164294015909386886579,2357306247030429951114795392439,2357312293725581489278889860538,40567315194272303165123300609859003,34400878286054996354726196572102077,40288013329350044786110,4660468099328384247955190108512928417491705030678189428812018412845418883588836413747719974746351195154316818109496925633,281815158995071367797147947480680504770,314022468416398081033993424986358999351874708561400447441790373494502088454741365362780363873908136495391391621422531,28477394470477356009708587325922756,52175957023708724625323761522216134018399301952690637338379537352099086882926457758004775769371345463056459973475161922671619116833960394413445310684618,38332765760606388551110516540884032508256638650830761562557731856422540177893209538406031336932741440395819457995,159521477160563835800972051588714798540,44715231907040337173965,116206206337925013761069988314196391071795246828093651197663166980366378823388937129868121439696166351,42512980422104154377907133038566864,4660468099328384247955190108512928415973965303187012926426317423688565273363690824241320631632830514705990594244204666322,1393966067137469206136686692278718388674003,36672854840491326993900829864467924,2221522815901806024761582831198841428778453,289791500822568000662839604866769886678,44542449573744375997458735486311895,315254382392007446159140243671147521199456185340085639068848175125855094611476694218724286265339216696988109857988057,18824324433768419273541641257098714,850780496270947030184693009000118460968403774504092543313112047069,30507200271690417744706725779119582,658573108305412195945332529829978615004899693769137632,37970849813664483375029323817426402,45191149905757299415808976963673571,5527942667748205077654712938742329150051324214893287571734756668460799773216514804597332836434324154442807572083995942373,676054403537711631477688033588402193226872006662359501039672999575238104947393406179783472099574110370581174009568743,329669233399488597660252964229349907944,1484768762577240275642494071526380411887058966063521257,285803573664171828623017455461854551530,22068687843956943137421666868927980,350923493178663382704348382329758359022,107677697782156332955455546982673157297491663838976164132888048,5620457525548188950950143414262557164762897905,10055269136042998244325046124420716139689518054721753047137936523140551252158837313423687206840787763101539826,47371563053654512606707,1227449845608151630629554360904782581414828461430361503052903485566691572124417081809280270477458103442933,312389269266093624316066273632409296374,370989074385345214938076317515182918278447779600232187993174836810545153637027314789844126579353865772369341986206991653540044280,3016268536164266604342102009509224348615480805237666946554,1685199085051895914015898220603048354278323534860921597487499572256254,2308635765473988689807524087802107230690815]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1466963563303406949820958354841277769960826480735259594749734056826988314187523091653458767823493274487827692063449579600321654156059805892452581256022411593597805070803115999821693469898373254733226648383229953620448168730000562703607385222865239857726701971983336656326891485969917222231802073425441158734604376000178762293336273565913572556552207695105476226052085970841236484452847346383546036088766682195118950413346794276698617191395696375771568895801525648348500457590877050253612838451572748243449996006854218876000564801564237675351828905204930508883037095681601348511821636706107016969965125600822087399870353428898114049712962899034192254245448222693919840758651045880887819430336476649616451376373465708186363972057482203588119480043593696696866896541301332428470323064480254328875829685931606776981334366281991204987724922097852318457833972438590470029749155709262944705600556712484672952704196041063063752327573218866432137653790200264794166128459065433671796119674360871621854309664283513919275629457385703437425938273083643240136986355835079946022463244216771569199184837052809190594314048496716099740044727409498212892193439594878310940943993729382952239652103753935278045241794370014011353420349395329258905037519165541676152693663089003044799126596732967882846143551811610585769153608261068269040394953728649105563306328789192362643404221086995846873337207666630803086338975125755635662911931214249351257319621150559213851260243322203002496754452560786332706903382342030593703148524716113091356879258477169363196043766492547358191614461272632858719466799395067069849730729715232744659283894839392366528379777505954519550091609786955876271273922102689395418199390041511500620087786032097692045818815956581990277816854064039439438567654327231639281920825803500536548694002163668450721944740880468484098541077141473058799632915888548239656741739332702496307817744764801475702056071466428755832162528888730587527052911526088444619183096274523116847308579135537332360735274706046670993505538797813547053825679314063523838474137355498434695374792592886830277120022388090840891653522694907104863174763134426957023595587110806143841265474574057670989121600266407802197069800263388170865081938850735559332076692662707430685661262482776264198604798949627184298100448958529849354665082342243820905033524080959532285587887228226927911080479134681541904502108802597060687372003563471001423176546314413318466849002595778306871447116596385594458602478956334998526456732308699486121414401477708497883404088481226632489460505867874679649257511863574367830480680609105126222034951594734405851354631376167490808253858943362674643138183894850383042275724202641516473825269079282356205224720473442713978413702805018514781861109594556073141085536867710418397443253226396776038550503578710380335412958378471252382945052477808271117949861642814453049091839569590750145109744661131472137024215980552299566783490997296396394002059766335808016617432922728126082654037621695958573620020732492443421072764697720210537612145669059402278625098705118707030368316393295616751667838626832733576493898829366921405571901358923165674024342427008680892525200390245670885049316346783786077284610783614863545)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [34401353679209778997006357381783041,1113222863757083603954274275749371153563265849680176505401465177920282849278922618370438803968911923584514,33103031854804450847416890883317256,93181702348395664878327935800807336741499735121419,348932491296809660466281005539713424909,4437085405367838472087873822223,14767376979867085314798589668498961,281815158995067740428888890052562918930,25962722379003040868005932969008659,30343732759337937568186120579784212,10348547683050981102456519965861136751056395799,3179125528681243526021012102681,60277676143728018509414377287847343987128710681139245169731633426861054120165186053764368260150797049550549917213,44541984052677983956524303715147294,32534797567316195065547530953825823,1829385139230997067722430336847869002007175996380301008383973154488264901506211756571971657251,314022468416398081033993376080586334348912841425572850316042577720949997581730309910494165506252348114880467426188841,281815159173340778526134768148231233066,5618724890024697957759803046109399083419502283018062135781219901667262431355112419653218380785106002243158957746473246252,212690515951475500046591039888205815342,74556815046992924835355596244586602157210735617599389889617569161351966592172989218046010988161908791746058362415,2703769857682865580741826780721,28559851261625537006045940329487925,316820247726414315574298665298966464656312469399226237690696877011904827721394122742417088905966888847419803707830318077499776567,233962301564946960096413498573700243001,25111423198109535113332885581654124277511383157483258131881532,2373971310124419751478118015423057409515070,330047521977629370054975049,44461359549411616743750903688961611,45110396656728470197317215730114124,4496472679249391230081975819853,34400759436557670040780546606636622,74707121772290450161940523000716856160562193563858667323650774681593487854915929678214144393589306702661582691919,74556815046992924835375968097351550878933992538005127181945599335449902779792454497786500215317248943433531366993,610769428864966040251399930653505968930405704005136171149432644085791827789821040665435330805429559161778144268099154,24502874143112625009266541457874515,34888131550802225155689387042217557,674797688934107065143397575526587727972882058216147129720056016046585119924016204121403912018906510463013036023193174,4660468099328384254676611685903671974181509474923303288680160701748235195335147643932270360138465227400930572399179570775,25962722379003040994113323095039576,676029001572664591012870237465283312726892611073345679109306955455775112175993686129640574525453514064401946820845145,141578684861917544822378289598755249754,35537188440981190927180290747735643,999834471996911155712320305232785544656245452922003037,5649208498982359266260770522513664825318137762197888498788017847571392775614080344260969580901214996009436469857995562590,10741033857842234868568733911252326580730938537767035379296,35038538814248099778926665400106563536467712824873592671155166251788659171667282971997708356147249323506323549123596205006434,208792329339271265781301908426023061733767458095054395497949028818676185178615993825704427287187070285906608699878526465236278089959191191139,45286752244304835807870644227927598253844997632071176181278384635462591987465896568323933885342715168851581108359216173784676,6369135378870693923989716982692399172167883539141064649039891729148975598771000666514957605202454331261767978748609557729023882917671261470097251942,1666422261124238180820954681775118749123058524887026108333081918539914397525144820077299867239,2060145019191591904061881327208,135891462860976100030616086037142182247425386499656612019076349018552609045578508797733353771654815337,2582563900555324998937044008160680355939399644711294815854637721999615492588619898049637059458615874375561394733537402474,82523071481038157949114334528724362525801276216469359633088237382265021769951865681751237035220937020331681488491,36224031551856576092675769817607366316847058720691598761213895829276958316,33103021987555305858137282870779504,314022468416398081033993424983872383169825775350623536201056269293999807700754626775578043989442339010328724743757425,28559851264043388645262002928754291,9220451074183046821757665455994304450777031447255215775349,1000036316576575781556095618194017583743683993636531185497207906719502622816412889476249725734340141372831669882272804093754359791105225913376375,195404791584025603575745941116536594040,348930787247542048227791371861170953849,11419293828651806479085235473206099491153256059,426761587546799704031469183,11374692308342571582570688477790858738012692099,26611719850481367213785215750381188,1053718575729995875105113833959558941624897860394655366,980554908393378670689491459721,1393966067137469202508875981346426041310858,1644413893086047102838886063731295245508235,13470597561009150869015588264451101484585688716,169496124042945989665566130117869510286,271179956122050645967460099145922780816,169495393450287224308704798802158296722,11374643307681167020338084883143624603819318934,249914984625687902164655582360477867671,5538237673780933685066041591462652183032493203227096403648788384149678615059726159840033516998482134005030544019650879129,1023782637246374174374468139226923248000974142375567009,282480259840127418054408643319870987942,370205900027974678770231356408006352552,364888988044835015278616128166884974249,314022468416395841289251218664144160578552148663720337290111119018530923166729975929134197111983978055642585323642539,314022468416409281124836157677930994085945599889083280189870295234646803868191419307924234252998746090833223539072684,200727544861498903604052904536343158446,233962301564917945138945061925138472623,83124298382226070903193897250313271517714717784745441282372613152171738273891898418468509824750167730732507700913,271177440786321753299694869087009906354,1113222863757116212944658609481503802533326202017364267330957162146255438895215163062386845480172281503411,189999762744103641826122243552342881194195961355958,135891462860972119623324496550663885818482768618321610962969761511667442860123583191810371547536924343,116206206337925013760973645676233421012444015573456168069516895062696332096057603136125097356206120632,1306833180442819786241039957623375431474875,4660468099328384254674424335046341049164031872383522263195056659932479795902588499237302008058121600661245485575192026812,45286732070477663217201309685017665857801275686291873376593063957326459441784973102747059415365405501914272535902929744404158,777481973775809130847114945854093224340271169451677460275940604041088735305420199000800619756371020372153290163775750188101095547679031857094336,82372764762464241817792159523466464506040264060772015711659463688709094415373871397633690481941759187123810967233,66502338992068549752119530147614822992599975042755,159522208010750405368408703335570087620,3228691499240032483407235751623,348932491227475346269392866984326143689,249914984625692740376979460881928429258,20892646864586795759316194190902671780450075600534528195665614,12683808315684608785650770646971936926119021713442645047326647480502430542246086614778253251026642,314022468416409279757704314007413182886199277851105194081211490211573219946294995695926674751585452761955528867946195,4040897443360881755720910544597,45037010345896952771540438239319816217265207960915926145313276716995977260902192494981349686506757081201155404651574331547377,21073660835605384585084519419323227816548333957239661899862610121141179997054549527592303020081909892998378670595728323223295,38875353955561698818319496243614159597400123096856090484935825558644563737,6369132329171428399901596565646938144231711977712157482127865528313984150033825451899144117954638015084212498658069629283898084730858517938781134618,4679299420362381972512988322716064940392077516972973589983680790028553369095486715588808900218791804708953943,24896644247733238917151203318363463622661713058731383717542001653000027801051715792631621406597635825011029855691159990287334819013697370,447606166437992490392351740450328299844841674001001433064397709149,45434875596309772331040014178819937,3044563959822358080436357653823093402034943727816728513659080016361190629204857217276867972335890080888354942850818213801727520513891,317310643624962961497778481462557057410980758411124580,21073691125900955526967088131185717392841072189285200027802245161737926435977572231331623504915689918483890079492129419272113,1227449845708373811608325580549047190428976783943748739284723714829790835165187808624958906749008125992921,38332820851612187501582288533665567322676019389826462726141974377873022071561222707863234791155360079225720774621,413069856737294662537552661370666366253593039174815333577807470580,536364493129744456324685525052811793617165389019919720663386413561178138203246461247967258046075187410543364697917425889584612897771977544299352077998596095]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4134149320817757815156748261823150907157505276303724118373360191495593529427831520586143282732161691989248986964175457010283910580414585048558721706277379585120864301352221439684965184546899138154002363853794756410455330271605585675095954468779748890182278926229620371737734123916372087732597435691433764450611170789642056059334167440700443171027089836412873201879310320577319621231827532034267507466769699944965589437188238269922881624327070430701610095619515677485987430170472867699641768218829768486098516067570360663535417687195755316469175574918216687258283119271792679808669687958988480478567620667535481626737626074323109580406799149056986238332570035404742472962157931660365642534781807083248000216802493959652231976162769510279226428999353792609199318012447629704767863049326584633634092145294612469773533427672884832705991004704402602444297879971194874949234503949227833200211301263446801637009577416906384108606060705369299606485223771016633336609677734486426572790817740415849404475682032312197720277116942954816246238544923318741822218325417950273596253425769033802611260284937740947353508880818255546233554832627356567232772294971330383191417613821435222281626477819548719895431111865806210208264402324942010724266864440857913279457244886483753537174046327305698498527670306052826734902872967402606744145319581194394690455206805510502234682103666883708951589219932524927629919511620784599077613703417467003965227811088000112089321910279637507434380012320877021734130497879408935747138769979824548515326472901717318808155818174387116130458472412810515868859424189943991661552719517452594607264855118760269853327177931304336740598566434335411103076077870103742147364637537137807317360343372979961012043934457795973747737369019060819561736307320910489129391397959138022281568350688200111466550210670851237615950843944665942829788275387026342592229625612119605295088257020148310228713399715704962360277134837834618101893364067572047722375621236569592013501973499707006686045138826507844638624873959383072655607784949056548155661064742793660641899352704386280489673822778966623763837217575511301785630759776813621555291935888213858224960124221494846929082339588344978219292892679978193830234343182684310282436726073873759963504224471647644330699957332379616234061924438114230319735872282695032871117078614805413227921009556932319972196897479511583760656147396849151728704856019550253341506487087720690656900332889121102893422158479224303254675640245576676876709704238423851948158984810218345615457184269692696629209286963109217593307609410357393407735250856827303282003645544593424933827246424952346740299034096685461381934116087245611920045846090350237089554211912868041626487958522432363128660126014240573076581446137638774378510399148554539368343854241962734410352361096295507192498691753972443464255502894250049245009924529513551891307880916161195168223874739848589875554327395496517652092940718802655464457008476152670157460598730335140049141230355188185851202070429679371726464811889185362604965326651838685905943323402614872542452450929322514422819195501130050930775472192505093318257830924791084219758581042048343196949600766102228460618074376587144460666668150756509542033156562344058501298096558442298389447539029007429877136426394436611380145869421206257223531703496945406596998366288176879164854655797588502481404762919023826693005048)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [291121621422635216531779983057375404092,314022468416407040012962107667788327507361950841458382652555054103535796899546854087769273286612140682085181549551784,10948041819568668418659565812798846891606825651020347424169588195146505209627900466939683953287343,371650874001752695365766315163951831303093716774502992388920109680990883758944623255240854071518738600036144314927493264219152561,32373003811553373743090384714703026,27423036036831769076487460338376884,26611719850481367339888204340011192,1227449845608151633117141899631909790291908954443506584676583750800793284890351168055803337202048476225721,25962752060549764190503218990457019,249914984625687902164637537175642808508,28502225811452361162832354720013255841776448676030,28559851264043978941098753941577920,281815158975264327168581900465689862337,21371373725824522494926580266962631133649178872356023410763487682337571782849751785668,314022468416409282218461520083363403214592466496491412587355847680005969086579633685092616848870133649946079458861254,2384868321396153479194634822201594236051655,314022468416398081033993424969449766376578911868269372141118442956191445564107767709448456856883568089836444734038217,11538982678284483862967939622197728881493325607857247566123561269738637897591402283171248590009860755780139359618184396884595341941114257706475167947,1017773673175377741706563406954774033830805179914657996,25963197756447100751516811624718543,281811183622982011441178835392545431760,44461567517291964023857485674127569,1227449845708373809121709398500113979652065543209816196242682810735988893175889825621770607509952866132178,371650874001752695365766315163952098317771981315121229389991723293520968489622167266918574195396042292221383090588002450824863955,26611719851690145459447255248675030,1292750854402733558097225575638611789719351208918754911605404635070778927851371553578630828751884148542214921439348583828719283758572024570683614,32453915510861569230414072198471904,289791500535351403258168309819045748962,610769579245090014636780115098356681327699409671984490624280399645043293737593950708476191271469177434206161269268707,285804709508816567281951479211538981094,314022017165938229232210921042822711690471479504644783034763058143944380469431637654171119017209565975527989300011240,285804709479109633116561196501484118249,46825518616197769787405677231235006635960620501555098592421988085984076014,2341312177781236247344510581603462275342576,297767842768886324823052404841415876849,36348613544294089822331009730650355,855727453299151705431290333532192108031511412372274419098173153524,2608810269265688781118967317744457423132746733817864549264316566679858344934613237,343615579333458902830439810956124037366,13384332783639645416985883039830585360910745704357900348859742622295823592699202642137374703853816,371650874001752695365766315163951831303092721703056517684228847837166959964654830860330422203648347772061133644888255258794500345,43486635129164976250902078178894074,30830530399281401442425111318012155,24941067958864757394934641900118799068521988685238637016166538350447582334214372901846538758771816896411596074066856353328878622395703548,13384332783639645416985883039830596880246238574572959842523670237682111797846053073217589249941758,252563705030939839641123597313348870399,674797688934107065143397547011565321944945356952995167725789507206730801656490129237520868895820430255386883084361984,7798466497087747749959498601533875957635760568887516948370755198311153863569983086447470112597491769336242435,2341300877963919657616271256415479780516100,2177973983284185192088931761632634967269637,80356661767205336419247791762621884832238187176470805066391815,3248500954916242623680628400393,82526172306849564689771999459950297592958232749196434239061851377146931918643319503219969451889349081812118380811,249914984625687902017081598982059958541,181602953114332830000558248253803462044258414108945,249914984595977341221752381781044896018,83124298382226070903193897250313271517714717784745441282495212795441009382560566180640534559439666860507195875603,329669233399488591904544549644377825557,22533819497118834564958779571945527888035070859900313803525698353292684605067724693728151456736310267642817854843889861214421925811560727,35374374528327423139978554136731928,13462078443581872428636162380511486737112387729880360165660,233962301564954213651331188545892688157,26611551483382321892399853842047265,25962682697221200165817739172127013,281811264772426257750606972362654228775,314022468416377922509392480482053426745516321728826610628797530396430908068174947994664119687900677696274155402535269,5986814256932008262791284124753778604157681804933705758336503181754314242272165555215110310979528535342263188762519669798803361458661655591037670021059376685429,172635677703381858087712605148765737743038546975626785656277842917198440087218255787236501092014927949836432261807559525510783385,2572472061266967941207879587289124479108322768800499940862585111346867064176930773168085162623732951302870710697181946335,81757177277072145103562739208472830434,94907467501919670896385979288067084730888935981649895110714174796097290595150824587265069377292022395248397788056962724922663824122708074995,48366824758866745027040655339245705990066271381388787954569625169772328792344522146237463442629428045474956798436100008174641374577257408986119990276195539373629941,2896567923351183624278187298349710216077815,674797688934107065143397547014052848782688437450301517287717326928828098817640722635324562813613458719234557483262456,289788985605692233279547102368169075193,49819812236134696911426356393571239899689022966231675649401343]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 24375414563904089246155961910906839006651150516140001345404625400839760341504301504507162741825319384200807976657149435227695706897476548203884200187747761662118639863335326847171986135868378377149366989757539037446570909923977044964503088013143929475390922970717493784583426094861342173857340356131754353719993916062599361167151707736148084862485068533811932695781154143685664504638463230932901823670922933581073762871086444571873993272444169336784855745652155952774733347502814882213804593639282793402606979713221452578033683462400318502172406962620043097331919116801280742865938906902828314153646462939331859516527342298353911267888813959822228625813122601829105641269893673781398391954476140180961311442876942909594992660521917094492900378134057720436399965580831774300847326693791646411067728011531883610537149232811263062346949088392194810003585048607399423939669441926368258792374492758493579602327301016647340150735398580671853762957393700254759827084292188186113233671796102532283087053452991036858736781727598549063568363064589857347301131810091805982851680705929570915789895283023964345359347869709646540804807049392309708468617383298157096718572599966029457289001298924775519832067390452152012474852501369768105736099295804151454906048235376087580117999690487433421550271230577047961125029974960624422024323241223547972833715153557360064488046699882683642064753186862286183891182845925944304013153084878329552160100548695191542617362160889141147084921292851306957502422254924438042966332871053294305308417455437330816240056379716796539176758660177910656974859545436752700149863205301440772334859561023637167891342700085261453151574655734282629727919396003105196010997089728340446697324968136393790951111540152085060962211723568655217577775424140197540864855845145391560893659207790009322488515190564193739310810632202446725319913692842393392647402442986749058638531045460105972363604052132119361527755885142284272903545055790509253789013194682866136768702706615232544987900892248496755522450875045887447450687331244585524344323241362251179907245627579083222044155188185497255282217426230591931033931770138456447555101153190436754351443399598950589734146701685728774149027178609791763505458055469479130668537093303407210043829651430747993485429316000245752010701299264508948776037574133635912767252623472680240780563450891838969007517538601962838113767634886485574382987591585331399266690438106888699487246530717482158891644201634302879762774764667592297649014681825372009558519279462459610588587646530275054774352903550718685556443402255991166201061764528931461804704764238657342068144595810195481421178824648159977305581965278440927720514773479310527012381197499495502969703515999384316333364145093717502910333127024415424760921175937839499067756431113675744028951390846836753305118064545722862604182268260919450172606347791432550176797427747071603823249597105885125982425126413988835671357479989061653928050180705855992519308861640622051885662572117298604332731216089614652933223705175956802857700465520070360068083566287066703034852050900)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [312389269503781738784198360649446400513,2923872924840597328651607569360796778832386,9220612704570115443012304094107932051748605811066069000708,32373003811553373743090387130622469,4679299420362381972512490756586752647869122175681259372912358323349589882864800070185159424507491436044854066,314022468416377922510727566097085171906193902593407643867812967458901616316941724474773730340013094611415457847157653,10055269135221978158129245264331022432524104328695210343856075629307077250995352294375575207027818943238742986,314022468416377922510727566092111696604732985753663588823926518199236962201000060404604871176173389629192768051061754,340166982891361853177469003707979641995220242689755432818872661885123429737471]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 16454916483757171171211779778119671701553218678193012971320084091460802237850463666721304779260856855258009444058265076536661464725837403902316174560089724287748844724496601237821505324107935116462625745953037007075898693709230069265272366437944539870982398823845719572295007373039381243135343444579341188803114488282252237823639752999459512929831310483991345632242560951306445459572467955707146619742138306358150489409133651372889808433391259411043602011174193096800323036768807517244038108818550765024728142647424167194183676427222316500178196100111179433366389004936916731962692610201586194192374243975485172217056291619892480184338428403967075992278843148238305177949415623546296455914815818746448098025178004266159459912825990740671367050481477689430334372195044838619912349438352833167120582006531978700484967748196965331467966056023373192175145498525914976231382248677124412038667046227313338488779677029104627635434845251685959507216295401560339199553628651046767448747042767662164821494853151049932774500801581441107846254328894602312735491757107839289470433583104526484653805829449074811005185383893166888063874610421116354712577767738718237013427586694969498701213491367350429439965171515807609703460408478138892191091379311363443131442046380355401726689893152702755410031808044187276796642005660908794564934271310038949786932937393169663791756532691579845058053611572898711119252866383398094636856645829408657646525588603816027502121939869902810728002133565954967621833651217952522383328917980194136961476535042779256143012912760103053235177123400534927670597627918142346408727153691217497390968323275709379344666873005218326233641977110474308871427770280203897175212185420464054622227789289755681577312978570963735877185986919545163977704930261595435697609343179525237980259838847709171367297240862703904769676754414374318047607957772679117147014206559446628519358183650207323064598834830407968873164679409263630096013064598893980826610769977106114408980601357925899953501290363671508293051458765147857551662843342147726458391135113638418540274059388098271581626618658402752126422613109006455469895377074432338106686361106147211933055075714393952091192451607781563898035013956139021601498206311851505042628225263134781260845760699652212688324646180925060632012306247425602464070310613100481254458782306212220624167376647171714083552860393159084443722090705238708674268747477385416026366175967473101232415175398549189368511722998499067553983002824661205633598246166479967477925369224357245976552895960799986852579031543470475286793631029324523943176304313051297887193999608368834253821477422150290397432248857544256679673966872997651424193531505797916925313364254465537263157876624566013240718985940574512742601864780674192420293683543872608272654)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [233962301535207383162880075824964314184,38178554669698123759248917368937909596092169057776932176299479519342045624948943507355514633545792692772552886279058434925719,291121621264171637800615552318292305147,46360665586181401067891235621568264523436545123352453501354247131011425819517808889458528753152739767035699000778602594804989,571203542524704830628966156804478353925362756360894510414796114485272315629307125983276864848459999585587,5528167998572367652327959500450923647420460694181387543214735386855287198706647733969874036653597770064709415100318065972,203953400532273262907550480483698850766147867871985113686615966402675266738259195551072264170077770987434110170903756058695593952199676372277,184601410358291313471035952727406967534581083237281534811749579216460291905379729464670914705137449472594896446280032501060034123462913140027,271180036964486971459933571157525800252,233962301555014424824553915727936791869,22149282682605386001565869664707904,281811183622982011441178769421579330881,2572472061267133079830473736945868896040573292768626330217535319715628193109470395835879190968014857574211542309054555458,360836163656687777288747877245428710753616689836542053121786980455152630643055952647291315156372736578053690922403777706054493510,8238818232178861574536700050447671491682015938458537989232824105557005166442927676994831292014967544524940619,194765120027594843265860168052009988501529486796112,4446988934242293590981405943125,67492398958009234485864038608594210521021653470381795797494673241225824962220559941463290086803979826518313510238,4446988932028720286939123033441,34400779243598298606864944455755106,12776226854801488610119259801968285851287942880127812216168,41944805526716185043048721537017193,249914984625687902164817711947063207274,3763488853013401896058120709483,67492398958009234018604626920094931105341534653006324402684453808031310251238889089121080148378174579084986787228,43964751262774238613698866695557025538187549151847280971044624517993502572522096693814476734322069609494676198444258409162234,406225089679285012434431848906607933160415424769812465508232235119093617174015]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 65112988489879821255656523028211199416816305981232643080012195067085615012041353966331330334190197621204597602649585836148467300687979334623359576816980082328259963833566570718788067000424390738942768152881552032513716494425078542494030756223263487011709508901526538323727669600362289945471094998824750609784377309540310966609852519385642015536615610510348253708714419579957001065187559700718458534173733501411839613014886911526242479021047011979842013792304589281473536624545977679137177374088218508477786472785784700690964633958479571756579678877182200327821739591442231572618734989004140680581597575920551319829336907574976856274184996756625204603268979623767440629622250483249452035884157796600230953847461308981501088438729927426277786935278625789599942085451212391601444037625585965108958853839980063388150845196812391548145624359769160532172506070771771506845685899833615184299456414901902600029178671963896077110106344707841739213294780273108394899468655279224396405027964708224628668155489427197004842147345476810656147486012827751440054042250454739288183583317291561366713385218116477692907096884236720924894425536834195491177587721719159734517278932832675912452125850477360629035217961986009517439404830617645069410391259622416911755050813361437919718907335336757173345769824983609428351626085073420607352838862747365038650558572899877081457951652898757450824156008119719573906004938650447036760335548936091856689582626490499934403400723040105716727320677867277903185541447128660145661445866838050925466507838765881707621127126828930045540234264690772909900797834899359849975706497839937436682193736465773047055658317633721999829922566479224225852707774446899784828569948291048497617465181948836176156081207186632541349725335837800791095345972936745964529993673914734566562168537153008878429256300787872878766861991989569394699511904556816561134449494000766372277418630654265467439812193780020210197365577602157679786975290961972115610122584977980447883276431100399515600076376753530401085081618928236061274508497590227507047654080555464716882663635894959815901155232045944063675508681803898794131656666239097049144033491191219687567352654836989444427018963798533087847540734121832815622055409562680246996839678459706721934059872526611467578562691785004337990500935814589834560294629911820738672545360533102153191037629646813437166942023451772230223029062843134463938805935868354724996473194138566788155291499056674313501702126460857101236227783709450983023732306959045880823181104130527404787545507737938435773922538285626273050613504653949986622644693400837780857530515913988902954606562968463081848585834496519351911092515952543142905667559422608092085617695983981012798816316663320579199914812047157829696868136991360755856714107028093063784214384071526908272794214721862274919721976112538622363892)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [30507200268063640285884836541605402,90620818252999833098300484683040867039397253490322,26611551472500956390102677898503844,200602340649638467309850074452056441200032125429417,1633829685502886403440659550760568698546235030588371128322903671350244296728931432778365511340,1633829685502886403440659550760570908208645529969271107189448402620847499447547013893202224813,2743954517935756754431923512733682169902057921202778808993204363854834530762597429597570733525318191984594160625932936879,492563410275782602614395924118312156320677530011599227243225885914582132281403824356826252622128392623799045678278320,492563410275782598786606966170581253305131605322982671099705500470294302605123445761537002416739156171372406256019121,60127369418430493015943232677917991944493014854394907526106174585880111014163954340362687061366061962554794682034,3169272790188116745079097403059,82372764762464241350512395875738761978392526375219445815664387936888550926543105024789201352298310101327677597364,22478475410929719332306317416314324335837658490493164003272330148698804476007198143263301443287127732393109728087615962457781,33055370911573696915536971914294278822076443424264647919114413779857265649311057328488900595271837247216585964254805562074806,33055370911573696915536971914294278822076139867418899343901777739173025261845658130120600271962445968504852621321681619756727,22478475410929719332306317416314324335837658490493164003272330148698804476007198143263301443287127726347152392383568963282616,22478475410929719332306317416314324335837658490493164003272330148698804476007198143263301443287127732393109728092015082710713,22478475410929719332306317416314324335837658490493164003272330148698804476008294403410108345563255042890325619379058107328186,22478475410929719332306317416314324335837658490493164003272330148698804476008294403410108345563255042889587587473329000392379,33055370911573696915536963165191238996955929913720954303975671062776623941859189643780772510696011994266358621680197332739772,492563410275782598786606966170581253305131605323077030913040527709575637157928014468894732422218048175056268891891389,33055370911573696915536971915328905692734378904634166686745769314129172333295453457789875702624730324229659838899350023546559,2743954517935756754431923512733682169902057921202778808993204363854834530397222020264845166283201085996858920921276196544,4035079456979211049259884267007922063305704429757956320706323729954603255475196312385010609424650745333388281029851195073,2743954517935756754431923512733682169902057921202778808993204363854834530397222020264845166283201086734890842046230275778,492563410275782598786606962096509300636159432786185654094284205606638849826055513196613833713455448648382856525096643,2743954517935756754431923512733682169902057921202778808993204363854834530397222020264845166283201086734890826651456874180,315254382392007446159307129902426801262133745692296707412736526222855447810444119020166050123917359405558281166497477,2743954517935756754431923512733682169902057921202778808993204363854834530397222020264845166283201086734890826650383132358,2743954517935756754431923512733682169902057921202778808993204363854834529300961873457942890155890589518999539607358514887,3307908781126934531351048038088,1388506263144673708536330715349041385055945,3248500958310695756813893379786,4035079456979211049259884266881625832772966292409533611307906249887209613923038847209125021144649613469257808780667758283,4287252296636135716218470123648841191658214761088935138941272807015816182812255829768615903000197571623691978512399443660,43486635129164976250902080594814669,289791419692917496797961727574533383886,45191318283739038639238790670100175,22168329237589456767365641845460140888394311377,35537307283223929161876976973850322,33103031852387927499872723498968787,3479275619725248328994404160306048305324992212,13720589426028859485766716789366274807032731140670830672231962788253159566313087086532278309199098922259861385503329533172062105442035416,13720589426028859485766716789366274807032731140670830672231962788253159584414039368427370354024328492136920212288467138509016194837751513,13720589426028859485766716789366274807032731140670830672231962788253159584414039368427370354024274043634980563875174679894477628898387674,2384766726542408390962568277236982359851400876533200534358431428366732282751556629670497087654038311171712498459832944703361094100699,1674876638919538511446132420576937842655362688070169759793940770050434517372203010499554401287216453677527948132126691557656448050908,1125543344016485207068989077390007457364146695949002461,18173175325102370135725938873678612174082320362551038403996023980457551589803294622289056353181002020770232011282525002285618833385432798,101234053484519940934037237459598956171110293419468905571280848127657175739070576227557682603965711724806753242202602018017181596519699162847,10740107713330181976005942756110971411752611223543825629306391321177902387182990788142827036441559942422966423503334924886785269868902914557692978913,829309366145187356131633049269034648953735523692289274439932707861767582550159785022995179244371111804444874178406313851218629434897098669663970,1408567221470273909053703567162808701354165723615386665786567537809892321483325474019927806397688080539567792922141650010326579826796171620361955,8791673227055979310926709432146825351637006105268251150226367378903851427051871268676093775646750940071735226129452493599801751700453752427920860901,3039141143522123891253808998821424701278952183514235287344104815047158813456331816310744504701221762671801796961616392427147597293286,157806500781583686291165231401197728237225489369965199170581620492038443341228587286345756157249158390703439923361232369788383353405589006055,5516497791230301218431796684522,5120215518397971807012783367915,8117961297425506150282801121962150571137935084,4679292696206841308358474328455609635759033357262093113117143717045863732203443136002669678291882248381769453,285804709201802601688288724543343109870,690804753896294598383934461997167194952656559460441070488363381876110876969548455603196057325384810120682600285710063,1292711408183793561723350054343440797001197462843056081517906290444190341344597515681680833409933178243011494245217601430484899311762535509763824,8192297505395308802501442764026537420933275261876576589128867794764874265525299892318824930386101713806335312749246630253620058486776286560657712881,8791673227055979310926709432146825351637006105268251150226367378903851427051871268672802766532108525794994420361877299564161329734587161815568983794,5618724890024697957759803613480955499911176221142167325074481620465197888594960933859720797248262312561830946408816027379,22478475410929719332306322884574692524099117514259521523258862760744555411607770238583480353517580724486882705142091125729017,238974296841674640561721015583917106086709296377909340967152838261608845153747377954540441657226946784361247718034990393920169772,238974296841674640561721015583917106086709296377909340967152838261608845153747377954540441657226946784361247718035010185129469767,122767958524508201696525478692083072210773997818262295191169785190197538086831967723382041822294550436,3179224680523241618948928612262,26043574681372147396584235627784104,503645224518518545244307297275834460120413670216788387648108129896712839664244752669913849817893654162733104407619499,249914985665566000154031639291049519020,612010661875864955461311551088816504856598091508345546471195701064292796139155547445723105000213308535485911623903155,364229161101704128529852430847194900404,45516024986148368785943576886650805,46359788024699846330604731728758091785584590164652972565422850586061127288532701040085843704563264491514936599569661471860666,172635677703381858839301297999257290046752179227019440184690031644388360345734022724956566345347162018760765847022651275804256188,82524282463989988570440638768742923492389124011540664633799581437026370314728622707286704550189607339443559180225,5013510074848078757059196923389003737505714478224065373557234456745815046936172361969947969200245532793466762006393628610,65989331698308183672512246816138268565981737907910339505814817867142012335324382977129386667224394403186198292428,3000299398637229289788976226116743387231232023194668202820439280811316089825739659108871137373141167294574867620141874946972135303118,5890275649405028346647217025292563742319329005413741213604776143705971691489418308957263871163695954034534357,2582563900555324998937044008160680355939399644711294627125137622817631828463158223013201337369761086885006476949875435478,395289707478433730692217227116461064070888074136916292611275602891971797392691202391694240314465713376014534376007649,48253138119925992382620236632103783547402577902885124453053601647590639312368132542325625714841891611971474794471,14583621685699680802224689317285149589248264132080660359604469017520766646527314270481444124950555920073146554925437647834980472036894717,1571526408231531129711680515694335613320771081183799295]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 154624174917973837267228836040183567473004207183081938239338060161820119059387297139583328246925443851005259084249730637589747209961680025647549004760575958836981699887786189059718161588252473107586721948245756323097088857338335243248895165995231662070301216054786434255841209385701193586798048409592481786571323896983522494361925281285014971123012408992774022491925377485349293981377262053909133234682485875914371260814203581992104163249358990014024747683235439985697647811132841208784788851752569065223204616768466109145281162963447681233045894247681215823872682809336682130603215657683403978699558709778923342151475329053836637008725884147555663806062022583217690877901986963771527315631797089201025767083307583364382089751249467398369094525620238826412548207282752011396581001563125803470409202995386304930257976276341754363176053101833709510905465012779810396074073001596473452343677955235041473723946535909313195807976933566960597000159781844781202391548067652690299912556002000902440902642626974426628026997662728932865954898077025531360623827461861054644234350393522325246556770887221981902961757536456555977589232031223360757765596835228584705997200336716194167725841172322084078090057181392376717392036550360732647294692222966681936150745551061671948029971087849295064218530998980536054653919580389831002649302212141269378936058889489754767357083834409506110654803398744273714009407982596405891568380693786221904874765083345655044116063350858452736688349197386473095355983877226266354744166423656047301836807543638112242468839233161287014175071872479032953577735326473028951951211052691474696740896218341047604208246675927618133971846523028525716149457452508226849937408797440149043274809688375771488987919686766961849181733541547368416084762234775205601181178149891553103932524573415260158994486275480948740382556080265538880297249122699856969872747479676912277971608993829410742454023771792318982187007832631584168456939086509553317953129345777079974813980369537523015281538782008129210622828765458804594860919797578279236701582811928944992797109185102532369843754373427586287505378385421282860299529332008340889374301926084940793657329312882993656704386586741005258610693829797135023912573899065680876846522582007942945130662486296079184305899257014584928490656501442808646256961674863420704489234890626052283197135467187939419857477070761182074716711498878216734404019313290082172120186028982927507604672479933596106661672949655672646013005378391763847043586052936007564621442097837427067221675805208593031057274584740506500137786082177108220059440604761056530980567477342096193092102308004354441841402093930126152613638285152683531759197967708712015403980167542987883257263971413979086535795733148779689900036035607717204596685506847845680350789712717208357774967695320223393270257023728448084410795877727083872821128779588417231239253094216884188721297570188639663962732647047139841099910852598689370637406463111141373209199772152003884014908388689483975161436961831334899444339556880267066312694532047443614787034701666717382524036248891154396925889516132933278700210312590241532194822252347646961816197798424141507804141104056695557210662133480)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [5890275648584008280806361033057608831340566368214119724282946124058421834582015641414689086999270499979208756,287712631308642089265247905812459051626714797918554085194061595454859568308384550071954812249400504489675694931050825994685491260,719027789234012249346584109532784212117793858698936861888077762047395036533947894298544618518663607200040,898207368508047007236685396799409009995385929274331335826409757618915174391084623688177598320114636269873,24214229234569150595171235960435418820402857241971313537998417616034873433544783158061906772970696995222617252503261071466473464877132085,719027789234012249346584109532783659951111359245667336458562370075696193617048131622288930816851955525992,38180259444287145510258454886314239391765811862861505031359327954664991582612716933323037078568786227746046699847733410376058,38332820851612460907922889891418768748532929033422813490216030175616017394015456730388231534223454053555274623406,48253138119925992382620236634228607299190945101626717779288646880710536151257284787917266231906449037008719423931,5890275649405028346647217025292563742319329005413741213604776143705971691489418269337136066309918765824977358,719027789234012249346584109532783659951089966481169581738864542974578247742767247090944946907637293885911,74708332748519492341055246039700524730508029844681252188671115998640210642536955112550559223863462511745005890026,166162563396819479086251795126235787615520801237088367479519168342599396972153292033618478636134023495529798146083109771676098859642329249240629762589100373714307142972384584247807]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 25583019913455930527782301208877166269584850512847385024951979721570776095115472345613729479666866346860372725674241263743802024203773054168856309160343736865912700693911903215994497026909454888434424330161535108735808564358446564653245305506383550199778719638547322820722057971670361630894293848554213823873299048940728776080091468395003228689714963572149266526112832157182926772445873197392289400285465742753984500982310369903879231463810722717880388206420716767742625471212798322093340782912084175136913919623124311921965194605096899701114043468968933304848504872641551149276471091374159499175020593956689315009437486402222356504516414208889536167863181830025716344533279809386276651057752668828302741704107661144832548623172373859078529423138306825800822172058712176232730030652071320790222534310441639821991437719629451788764111917984906879122991750976427577155624938750058288518147135615707071187786963567407996195917604290884273659820354872799120325316795216483667343807542784112901063482235602849287180196962664532941561215023487254859732789362674324199885967248051118621960334547084444632935819654512125892952158578326202068320605639462886163670718369365715929073965833834968590766349887450329595445694271231186164614427521580518643124121467136860334380883051967610176816884550140597445965856054367096172666268923322457238159541655029179831249230093884693581647343352314799703738196377752849238828584504798017390466490437666034261442748430381509572758692927392088663569584970319841018831242003432522587248378976803110832545569129428494613447757755011211919806967253330137223201728989529195186032635811944807580649044618602224620421800203298472604572276989383866591029033310893461734393638530642397299151962591407587786880295060671746012276237973094385801362063638155425906882692396407843816555717914402690036121923217380776650360084252253253275251970188554119455480740318568149899730325967532469590873966131233039000402558702566849905596323269993208657968087436194040453130461396571715921664139448452395601413899804438885269892500233588894296672523044895759721518470590587331486832345052389138231479013520397848483870698849565317494868695000131749970163186043692708249758567444051447925519641390051410180167510898785688469548785282071785668737474772277882043616095142936566818999081731551942691454642124236067888715569264829774927562107121743599097193652703097810688994523429551541034826906012544622313619696827049662344257394195285709064445345398835182717390627838828175931733913633072233767407613690823247441992747791737687560414064170303159550451552665049320921909200341003929220621635904782573493985242789559296961828264764393428842948890479359455045057047762814687110675903003488072781714606619551929817989219909087364426666230939124497)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [12683955027041281517044850711589144025351890628403917672529206805562428041930349045256237942778411,314022468416409280304617135894745796107741280462983048668536026243254405530243113363899907924097019238900625993476769,2572472061267224828734913061487213917373272296342630916557137402944683042241343863967135970860613559174850631028315368100,87771946927980010906565443058201130365123286923970896208357455487638290099641952951805830989925690111,315254382392007442331351224617311106889051478058160593036330953893053723651328947408443091319484471757133741700524800,2582563900555324967578429232065014577595899665719272966809486708506223941319855768113188548325252596390416883749828537089,314022468416377922510060033480717849166740418733654085903279457989777494061334860684481711806334453499415799179356930,314022468416377922510060053852569582220830641344577116741501531024762799173089410198207597280826929623820461139929859,4277166614963834359059947479854602246156433776405926048151316711456250204150180327476020514922012712251169503655529392900,38483200975586845987713772536292837495586283123033873345283132557129762260619521985635411736615442808082008222469,315254382392007442331351224613829662131210026031177368190023244413007476842946269144063207679556695378192326486764294,38483200975586845987713772535746417405485529692418732032730774528479969681461996139306748344664116939226261596935,315254382392007442331351224615819137202057818761899295882164292478306799171776821151905180944542746388519197977193224,38332820851608633118903815167549975593990057959574342502252774663563940754050796681638546678437582533702723939081,315254382392007442331351224612834712094140341846494422937532860452422957692443054916598602574343601557949640018602762,38483200975586845987713772535746402580478610675805648867472709530062099450824118956821291132196371022610155285259,38332820851612460907922876464298558657723694962500834681488281405698974153265512371051260505419279720832638757644,5003423161261801801739468231913513935498964241143042823217752209178505086992636649046657523980947614478392178399462402829,314022468416409279757704203998020590846155095976867464626422895526033406100102277110154529775203768977366190028598030,38483200975586845987713772536171361400652988910069281159590354290890125946866774477095125096826756334998794644239,4337686864567520680967434438427800562384113624563677820811981474255936823047335129209962007653680049616394932188044438288,315254382392007442331351224617311349744898706904499307559343107938471497925023745821666729351773442242592448754854673,4679299420362381972522437949904723954875627810882157092250029005149780830088652717266802270266470186629573394,4679299420362381972522437949904723955427794491736105804454252478386783346374219112046742660320592134932638483,38332820851612460907922876464177097387797319766149325661053568137877208070150642044996431078098339164365531491092,314022468416377922510060033480717788458337536679620619670094869754811661486121140305121672687196649158656886516591381,38483200975586845987713772535928527789124662348262799772216815471466028659578017819195093819424510698960562793238,315254382392007442331351224614326681803369701441676745036026261175856044755537876351266763840844525401186077402835735,2572472061267133079830474104137917326762678467160997623529333271097752999411447800319252379919209081293711319757859433240,222052668824929307146510004656999189013581775335069554847576832496554925103966777649289786511923377920266640796846971356566367005,281815159004974888111431009471082801951,115708832553,49455591922306194828413415936752822735097728321518628560897578189681947741974180679416226814810920320845087877946,28559851261625537006045940597926716,26694136973138362909997292354874190,736945747171434683031043795994825486747637233795846853174165392052765583503804412529196161497377915644778,4287343414376746870643993925741574564492223875428707985007300379769236682083462197148853308040097810640901963846229535612,2572472061266967941206239483042410393918352974853558382851477366980602483898956974941076222997692281017415196942151035774,233962301564951795799764034488533232605,6037059560828392923390309562591897306530309164720511205523981829426734755559973792406866674964587261615778814,233962301535236399153690474975717239807]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9172860531613055735964612783604351475423297186832374275338783362121491222098896293999814124524147084080725025457031141589955027531551199155817949485911472138785664691285819655908830319405731013903636936197510945040760059623495287142485756438010588902070176346202762402691353150884732707808493477633188953488377911710116427988425408957466345569287931588465493191527722758598658870505036589382802241841025625114400685171035150904586487895252913161703714077003203029974770984249882324894746965052104630684997828247434973970728677066515913939559765986296559984558724897132755877306486456094335868123710322631676561949856914016519696747864061638459323056774392186035128115626766744450079792567696958756931709470529262155706417544237166789053184097536842389354737863804779523172781652044418243285434313518827792270878185400157179872428536435008656725759531002824053870008127058594556183213550773221831976437011972707004553473190325652800803945923058565052351101144565122223641767355484595472250051331407554077479853225825473112555531040693443271059118675378624458563857935627647723160683691794495232662389907499045512750846095204124309249154626673918498515801988345851331978570228958757542087594301367395939014256676515694769244088798264404768243944969494640034297078417762120813603678984916551081334631596416258193113793637411023159134418041388355758977035089444676145246936061466046351493055410814991635449584921916633553153869966591811667909622939853083883036224493257899609619819645000374443110720241602008952043969383564748158758123887245372627239050846741536210989820201420131699935173486983567785999620467931471394723926762926727028224837287578515488503622190057616246125529517984820734450056318476581283379096254800180011176591964390610854368556508757739470414199729963020776967479278405819499895654313861929948656776954822069977834147154251630909624538532298338480544245193119117809636951564634312254348937489261114598511640421720381168489117462550501062599297531001116273483352247010141015366720875125133652877502310428691054876329573930693815134814386947107511995597217540917875115259307132855907269049230091895280833848177343387871776285385383797100730818318217038842519246566657669340550365016620026517273217262139456692550205143007608138348177693273360498350795320856209376831527874368831536129349663317277093684402791331334429939126216125964128758481275669544599301069711504281205578580197059063759362232276227174010680458567571281139492724436253940987437206313856165080349523522131905762396107196061936998099364042585334162238979399249941410959249785553746205116501910618462208529826691244585442490087499235130913380846663361721857467499120409535157794242038470264671177303190595850550157312539456228829269492956075113361189335553886478858466560498122131605769993895956150665424776603523254356632754387963515972093977340359428101477660711906496107984041176920036337449653567272699728237254578037020427964848)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [89959197652763022830937945285318751730476456354864108644783226094048243098841328875029344166948744303,5497681926989374117619682402260719753084131831166494836860481849387793174308176562080229015302746667812015554389585538160,671103750853195082717246386994716766733902811421529499648277080816336005364710288416592056481680953760860798242106481,81921844586571665370757615599941011556055268175308299374938752049718283720779438745446211959376799486164011691122,671129303069894342710307968110187521520950119476314332611766836119654341994188950028899372139896366916914625059597427,281811183622982011441178789212788632692,492563410275782598786606966170581253268076326080056945546075746039548068618742630562455934460529213103065772748549366,74556815046992924835375968097351802846140221744867291769293166350176293509875212478541890177307097188087443336441,69726994937097757645137470313046674041761868847081035967773945355681847583776381864779034601638178047,74556815046992924835375968097351550878933992537982088912890523409709653089646576026500264438356052016192880225536,233962301555048275485372888293210631425,112496207430793522791616403802404648217055039203744305636650242,32534718329481388133791710879952133,314022468416377922509692869962230262194993497725154010876005141576701703478086750805646562239711594853156818973207893,35038538817944442712392710456321255103336859037283823515713626769962955139425345959711436955051993553218415153139961257110954,314022468416377922509492621177612676874768965323731997414551032883659642068777451112356335184245160400619199197719980,11585384216542928576251005742347440349189341021044482797359028545070536807588110885204348379485837918482437482656528792622159665381354934,1414231471745962960962729233873620468899961184757943503262428333220325142319602789953936826283819479890577874104510722886423468420536,1924952130319276731142975182933194480448826912997662530180102542383264433172475554030002533654138782266750486373075784206159782326103909482832154036129826479593913803976157,8669213696811937141760053069309739161444137195576960859599883852043805333367422769377795625302370155568105570484429446254656973164844386691284110370090856645238632435397266890662967619071]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 6211137056579279348622748259366436955714865495022692181383949213783922497993520424039929195747497569562413806762578858966249147755221648697884808032572295371268169352162384703327639522988351846310938643595273444984316575106684019878648420049860095771946407744223076597724371024185133981426958928335056967680647401990259829315145680077451757476618239823364824506190582814685617516529144177832310806860388285885539682709599607345930382419934736089139488886662635912779191395061445944181137679713603913890966984956549935489677981403916863166697696777292458097107486732737252247666520028200948537812936743650171044332760051875527252338183189929074822050387762098806964275949249032075636574435850764057497775449446949639495119283788851744212078839577775330037261682043937054016102140034972537129047204334475085514364220560946637840055283082100348093783127736777273010180040080162626427828158414796880539017946605750177814291374183284403400259269457818708485680862063466049312002377237969389937930938728075742030618538545483594643386677815835884913390137006617674132019596550690699816280145126804940190179224101105916014531952203968119767048583102556942105822990379325672043929162155100071815698334956728239621800316279598354526757845482527970898864555882177082417490843362667287880719385475255741259421118659429401581749904387091538468886941468506837823316379984544043236887952759096154700209514232626178403651940923381570582979954011916253940261584324840750100156163592286452409772559470692712659085777789621861546470807712028391059149591080898012760987548233449640704651701741140203251592686619185162003643155126124878150337587456911113356522296370682856227332749119374819429732883328511119054417008960934503431947986922337557143982360364529198060373818504448825733917899553814153925353007546830966756344147458339285080347893518577627365089446857280422815818585586362111481406901889725780392592408313553565172381651788717012806164153146552831804462670976541350175762333863477346700873237977401184515169496704979781813999171519149130904537893982843222147340941298523551335832405336913594812341342479367085155982065150468228528650077160241208489108539055675384461840958853843211148562739915466124396983626036072434235588854711400569244663337068337536362624412034323081040552775926979142882229657557235610572333131097571087692025525055711722308088876074172684785098497550685718100472302284436663483000443241251768067258722936901209331576453957772395644155205921269442628744641886797141360062284066314593677293261303022215538862769962193971367205138432696277062937610207203732073645593580547686392868196755827024544807340579629766929810085653195357643853091715079168245366030610752936067086130782896982650180988954546951771453906164647056735719283746585467618288544573880916283637944627693836995424913550636547682109697423216155084180519034818288)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [523346227616715785671199962174746498884322700400369896526661833978457510266623770113829351083145104234753194427788924,4679299420362381972512490756542286675466999641657096849916965863659783216875556523765873686542599476253666999,4679299420362381972512490756542286673920927576844598039740450081617884735439555538713368531340216561729384120,348265605361961126402360251552511635130,2572472061266967941196943200108981671110038238054711594500556643731385774992703600441395893413601831968653039684242484923,2572472061266967941196943200108981671110038238054711594500556643731385774992703589549701695952001169394857987747099029180,314022468416377922509392480482053426649174589606288036438056230924241427611414013725431816087929125179469789223038653,314022468416377922509392480482053426649171875508313678984612845206464447027539585989212595396599099380293273273872062,314022468416377922509392480482053426649171875508313678984612845206464447027539585989050336119769886016901695263583935,314022468416377922509392480482053426649171875508313678984612845206464447027539585989212753861387346750240787483700929,2572472061266967941196943200108981671110038238054711594500556643731385774992703589549037081954108711458406084216958856898,38332820851608633118822324277594412432760238709510947141553767068613711752720174359171739158293262979338537643715,38332820851608633118822324277594412432760238709510947141553767068613711752720174359171739158293262979338537643717,314022468416377922509392480482053426649174589606288036438056230924241427611414012396122690667017235247074334744882886,314022468416377922509392480482053426649171875508313678984612845206464081607528762864961395370167815790833442559733447,5406899704712881237514590158861788165304470675611695043671470256826528564858472546398155775080124017672588272864589885128,661253249304096462914176464004812613578927134871207787843648852457067132189619499703107600979484509051657419925597897,651402747754997843111106703979776710127657200053591426176661779106005701746745197050254034415763280141455762928021194,636626995431349913406502063942222854950752297827166883676181169079413556082433743070973684570181436776153277431656139,641552246205899223308036943954740806676387265235975064509674705754944271303870894397400467852042051231254105930444492,655096685835909825537257863989165173921883425610197561802786586676336006289728953079754508628643094316766730119130829,314022468416377922509392480482053426649174589606288036438056230924241427611414009737423270565441822609096655589453518,2572472061266967941196943200108981671110016004164105658238657619733036664583330963320246147322165179093049056905226464975,12357672544497063102299467463329950704481236989681262887119244156208151335335763699653034503970997341424883106840359313164395209958731472,314022468416377922509392480482053426649171875508313678984612845206463350901311587812023942632974562168028531324464850,2572472061266967941196943200108981671110016004164105658241948427931356751876659757384393928427401768816234343228466376403,4679299420362381972512490756542286673920927576844598039740450081617884735439393279438957907720024162820009684,314022468416377922509392480482053426649171875508313678984612845206464446982938095591989089836698449471604972251623125,656327998529547153012641583992294661853292167462399607010155315781536416968182348376680817697624927758348704672755414,5366552050367773290801216421799241104768069022598738426291718727167180989299063014616110916860980826013665994192923504343,314022468416377922509392480482053426649174589606288036438056230924241427611414012395879232418666077882006785860153048,656327998529547153012641583992294661853292167462399607010155315781536416968182348376680817697623894722666178428382937,314022468416377922509392480482053426649171875508313678983608459826083526678316340774795828687159565259978395816668890,651402747754997843111106703979776710127657200053591426176661779106005701746745197050254034415764313303247876173967067,4679299420362381972512490756542286673920927576844598039740450081617884735439474409074953924658520772992675548,38332820851608633118822324277594412432760238709510947141553767068613711752717515578631899061368099685210498641629,38332820851608633118822324277594412432760238709510947141553767068613711752719509745173846700356811075808397471454,254543487018622575564236524918704929616741418026177153489180732853753003325104768521630128034341033935529515291898491875562204895,172635677703364619258145658431838436145014793061272400300037229465848366740918096481805968563647058904958131538050379989165125344,829309366145187356131633049269034648953735523692289274439932707898822862234905123141715947498781482949445486675651775964570304323825916952293089,101234053484519941677755525894001433586151064157613737634193089500737725706714281464177096815369360699606007447245197556180081333197026209506,101234053484519940934037237459598956171110293419468905571280848127657175604267551882689799310717359086533015475711347215275790687439708860131,172635677703364619258145658431838436145014793061272400300368553745228073830536374284447387147167147189291072505181109521186139876,314022468416377922509392480482053426649171875508313678984411977950932073243113176275367537710147695388025106479558373,38332820851608633118822324277594412432760238709510947141651852777213343245567322753964843301748532343980410646246,314022468416377922509392480482053426649174589606288036438056476129521949877582745982230635207487590853445257728732903,1073202298224606849478358084978860516557251721834503314236617111682599051153792879476660493961433913593561770380110851476350760932152434189512424,21073691125899001374285358695292777849733251106112353552250638360119911139287800641061323271673045489562894690041975881707241,171941696872324533381312510031577217840355594188170350013623895999441808280416134435139620196533754648744527683134031105051616565813267508970,314022468416377922509392480482053426649171875508313678984612845206464081652146588811180632114254791691493041600835307,1073202298224606849478358084978860516557251721834503314236617111682599051153792879477062228472500853593314663363689167801931546280029018052996844,646477496980448533209571823967258758402022232644783245343168242430474986525308045723827251133902665812464521430806253,38332820851608633118822324277594412432760238709510947141553767070075347238087717321078719654705407499486212763374,636626995431349913406502063942222854950752297827166883676181242648187388409841121061955232152532941424825830677262063,38332820851608633118822324277594412432760238709510947141676372705867197461856538435664232833272438451026251591408,21073691125899001374285358695292777849733251106112353552250638359718103005578271195648989041980567180531826631105137313165041,38332820851608633118822324277594412432760238709510947141553767068613711752722168201155513011788335647729765166834,314022468416377922509392480482053426649171875508313690504751978747293064586026586077973044918797308042517320841670388,200602162134785855818984475857304608685577465376501,22478475410929719332306317416314324335837658490493164003272330149703189844413304291836023115325767936485231578325956199296758,29171667094930986396694459910146131114100255905506511348529399201856548480682052972966362506985711277387847621830442089557755,4660468099328384254676611685903671974181324203960474775941623577616069566717215489813007736833013785382570146117894385406,112400068075547800900339136525760235392437297665376194924607231775795832125186398439446586639925481414906445367690054373924642340356095061764,271466519819652939697405646398235251269042057447597707663494276465976597728813986682475448650134773775005386010673069810365083403,99757478178645828038646971660450570450421823385358,2572472061266967941196943200108981671110016004164105658241948427931356752607410576049845387529244185174375833265760218898,314022468416409279757704203996031237177288060435195856317485765865667331051468527983850149291280858902640527757389588,322235618222744033449728338346973268442454010212457373307480872227439845376837829709665437207890890176404263991824319038670090136,898207368608236586191179780998933987348889344659059390251460556898459951647701872577041494635299270143978,898207368608236586191179491978259202200821606259941544530863403431842203960257683966730464308849526550507,289789310322324762096201707361492676588,199442100281114062920002386567452307266047819660870065950157982418760732516112310726668272,2572472061266967941196943200108981671110016004164105658241948427931356750049738109230368219426512656484461374924665237490,60403520038755104514598147895421517262739149700089211949250979011398613539237773490625215856012459416835401656780325153777255528830692046947347924309011412962881535]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 249219738461538909215316212856144143501617127311538417896370896800458412643329357930535113636596853169510528040227538758619314005617413115961182324851639199053123953703853896453053927246714630089200979987332469865431320166145575618111199492774186168358301032633728589268542400451551535868427987458872555094937777418600470394667673591993106183919523210104277475336482194694721886374551626949291607567593922838399785022364603102104035684450300314430655320347249011978200109515185764017716898267733156778476283197279278280888159394022773152567212879087834945570196947147143803889598686901136789366780589019959715131114678904844022610561326684259664195741977559401631355531398491221900580736860524434448478470562237033283635850596275010743216788700125634761908879887686717214173489036802191458037915074219680083406502905803949842255915907018302542945770163936521717481786827965909014741857013017616668129635997766864698093841985396653971818237321113928933174036643548975838510500447142296860906543025979729735156188511497919213250231306161598460479218671443142803473692197198078806968193035755578321677616819829993032412905470156480828617743420003169567920272226024832659442957096919752276635587167974710116705068737248758452829349421569094502808321549936249541763129948729052401826064980421933907381564963364360234483975179396020307904731159064592881930114528246851188165449670128501454770784484964085126883008515193393417591762104506561894056263358313720951392113641082021758899129287293702551733767549029490310762276596978341265803409709739852011784061433220702442732371237577511390085328094298738156617833516552789689507617933327200514650832909443016797508126923946280304283907011612365703260965159114688862018365469558682181389096751331624714686478428820831968951841355712075592641719072084593567834960710784798858131644430951796779366479773662438981111193077319436711896392993877586514140922441428809564880506157592764700172468810984096808926843430548985689449415781186725732686746506371370771235123122606971510010815237729245502851714725977925954229309107652802837754880399241106774796530226737846336915479621681007008730685397754863938694243491593515649739146200444474999385640694559308404308475553022344756185130391243259862826827369805812890572558425950632909120329127313493909854914825812129449910019842719841901091098030248220683556577353839515224123425245095807924569001959210426084766313193678146147770412888011364309570569802300156631702852861263968650967135860696119614293116905671765000872788401545284735409815248692009861928901189672630308814064448260825706385612274627397454047866036440147288238648597604214816301067380624297578784166074563364022989153053008204099661546524558464360449593035688783304010325393991600059086793448209732792840082178173013951072689410534411014993360168574704440988015533140979627649055042537056514509305937463382111651149849334396141744742923994813214571585470397104416000017056259636487842653371355254644443148416054148228537848018581374241543848185984895307546108189773014222938665881416857343208496732378372276120878767562876064559776973246888176423795014238504)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [5497681926989374117619682402293314318302037960156832984904563185672808325058965005837880832627214201877247096409555054713,109644454175810130150290465329377344018654981232903020572615161551737820091635712184040962760156229836,349989392016433829275309864753708543431325799649860304092599640491853474163231288889881738036842515525989649081834027079535014095,5009572180864840886188663015694275437959783104108187477768323091650914218886522127138477582994368287368917237,45038725126132321939315448830022943990812279015311426198229966015185746228931991160006052753129385912571408620269126962753800,2754041431522033741110267614511570910778028210611278954032899798606651659353025278433881332399642216656168855917666873775,9119562017218033618232909273214387206803693001526324619236659401635227780953908138864049966191261209172488678,866551608884590368545014492603944999181742117639728936030627141306055796495179000292267046423253660456025094513838508226895178533665921136662559820716552703]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3444523090977464897767870867254641518883568165910199567200925878446145628459310907265074683573510239953040053298320683769999282750442056297552453859535408889603735918182987397589524438931394192394803652327585378009359120304980309531564572404819147731005435294153301383346745517866643915282178028775147929353704832721617757567501690920091168413961075983291973965609330976129697541753938186563808808446795143790967853868877407982024677045514864978398023340890975896838321618256284977866287971780908417683849534975347321569279562305002605829989634052746365007985483626610588869866118743020783206379344378256090266394844365527678758022891102564128956903521679483256619313368920906631087359152722465499622293775891229833529773402907366232690622246708414881778602323872232502835236788831269186821488589847901801500329449940011444672469712295504477589458477234390418578053618825659284044272453872409841829320358061482498688480061014737234882887447468535667390167791944160096904422263543520807821882665534906998734338863539906622791800581834345228642737825716560678216085254731559238437524201472772709547464832921296786580114934981987484297281479042733816448813092795233391060476176340957271851564315226201952928622615377257405522924667296636928987495206675509971376684737605126663362831989165508761688982507724204601686924563434943792091812161914016482825936075006849446376716082526681136824802335562175979228074470107747871747024947708813020995439797290507879168374975545591260486629258959983767885642583081681632880140245479650242684337342738517710140359217185663486010699058225864566820853225350916899653443545472203688322878419470167375062136514900938850012176615409645242301001715501700294084707952320315101827555541720886174981116021347343667735654158181161686187855737588637373575122509927962174450161570463921868796858867622654114976383533336386443237061766367127998094207196195821300204093974263636337238881288145925426133522719428102214721508417766886931303042729471536285772006994034382847243363517628803947416865146808026224537669430354024584283748866486515350372877502582547098410952334976565904203312362762530687045501062318977521547407859086854167260907826996856781507045645160689671293734584406334103532013417309319407846953008558850818201976388766636450660691433676018684897955717546293102345424718235150082143916645072089146036351847622400032024730121931927730381530381653494258341254254743375072775592817092911622224373863532757475959751172037727026882834593546668735676047154962903409169372800428379497240191054285156716709792962986991213589183255449400858280200100044080245175332357065511855476802196336106140479840786095848527955750499385434418621292182867870554389771034790225002400879452076880803124193882636217664036803039730046143757295282271385192709412526054525019668424)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [433460400981190879968188263425857346268309892213829424294572781213774841710754064747157658838425026601419678907740812,1731607412366941735581544943804221059939116012865236047219983144189857801836187175790005301902,28559851261621995014984613944144528,314022468416377922509392480482053426649171875508313678984612845206464081652130253262022641653239252336110374093959844,314022468416377922509392480482053426649171875508313678983608459826083526678316340774795798970552812631066150927708902,314022468416409279757704265101639121560315683867940671274258097550714143043964871909029854999101499143880753392235241,4287252296636135716218470056760725882596151523352879827455949114995227355338419837050327257797622863433057343436260225772,571203542524704830628966156804478353925362756360894510414796114485275638942893485906597954611985743196909,2308629782568754283409138409910422914478830,38332820851608633118956770642175411101213079731830299950635590673233990794708706411288460762552153388728925139776,10589748564645621457981963698166981667336556909369391514967867833581317209771733715838678891865335688571496441778407209461667119106270191302270366581,38332820851612460907922882928893459011519938669341839335542285105104444567002007074264901682733497400043824591787,2572472061266967941196943200108981671899269707602547594271109369007573972612385206868288336808047575008519236821780116396,2572472061266967941206512655726830656209276050586954881974016136976087495490037229440073286073004837025363003637646865325,2572472061266967941206512655726830655905719204838379669337975452735700030090838861139749976681726125292020070513704547246,2572472061266967941196943200108981671899269707602547594271109369007573972612385206868288336808041529051183532774780941231,314022468416377922509392480482053426745516321728826610628797530396432369703660303572545665171746083947040404888728496,2572472061266967941196943200108981671899269707602547594271109369007573972612385206868288336808047575008519241220900369329,2572472061266967941196943200108981671899269707602547594271109369007573973708645353675190612935358072224410528263924986802,2572472061266967941196943200108981671899269707602547594271109369007573973708645353675190612935358071486378622534818050995,2572472061266967941197763552687005535695765506893339743231299056334380043622352521311988710247751886798020429029417530292,1674865130926675539804620331237806129956643922224833413345507493429880451169621287804625441177870675154633657713108890906238151406517,38332820851612460907922866516983757180789130781143893872218361510610137688691714147924436066947113716195799446454,2572472061266967941206512655726830655905719207552256693427833685971540403108067918002666496806341881159761254772044313527,2572472061266967941206513690353701314144756420105722513329550408882771479886166530415180638966081850099237648182108337080,1414231471745962960962729233873620469333857996855862333910770137283437407999003107786641837016726891920239533834288294306982272283577,1311048304077587401539687279323664387321240006352302046069168786127171589601160130234419259212530029366021257403163104434293047030546079158481850,291097237868848162091881712193141622408520301858942430875413449148787784625373340662848217022982061506575035059281648010425119675,4679299420362381972529400110964043675541602341918835999525714655559971229978187691992702715983164937259299772,314022468416377922509392480482053426745516321728826610628797530396432004328250970846978423054640096211800700231988157,314022468416377922510560753216009665539128462294581908418485359841346073881945776189744924435383714789574822433239998,314022468416377922509392480482053426745516321728826610628797530396432004328250970846978423054640834243721825186067391,204451309927572697730056192778052506098223135037211110027527770194077203511913667953609812860856560254174713472342890523163472832,38332820851608633118960844714128072662691905367570744930538053567327682340380553935505527394003138300006646264769,314022468416377922509392480482053426745516321728826610628797530396432004328250970846978423054640834243706430412665794,2572472061266967941196943200108981671717144498956385493872409815242869075114659565707150256690690161595496971078908097475,314022468416377922509392480482053426745516321728826610628797530396432004328250970846978423054640834243706429338923972,314022468416377922509392480482053426745516321728826610628797530396430908068104163944702295744143618352419386314306501,94907467501919670896285105224848989264142046906312492969140498333494110904880297259638872541428110116458096528141757966935784014966167811014,11585384216543672294495112286370113925553702855075287151638402045175886890033070078426328767791505351975638270144552444318571989634757575,11585384216542928576206677883892698884782964710243224239397028964625784443303488591128824115789892278983666736294211540027926232317408200,131005367631667999170937540630691621898235443553233676531036649935954919739572339244711818795784263016631640012317518688676869679794171786185,20988882395507395038532438735743320053301656907548664364921020571938604466882660208582815224491739080551827245478722804568481568582120394,314022468416377922510560626919779132800991113871872510001005292447704521724480600304156644434251850659102573249803211,131005367631667999170937540630691621898235443553233676531036649935954919739572339646446329862724262769524623590633844269462217556378035270604,157801685475037259981644124525929632410912162872988289325397880905598655729694101120341044606038550311528474339513460125995812790737714656205,2572472061266967941202411460477169933358293473960067580803721414758509573184480527047198567261039668781496291296943387598,2572472061266967941196943200108981671899269707602547594271110373392942378718533779589960375448251667130369475162016953295,38332820851608633118964918786080704579585199238862196722078486476546475027497919777606274467767592982922869715920,13720711423495400801620538239590377102715682343902147208161270289354706627752185466812123644734604004023044388769292520512025908859745233,1252389994361172439335977674201381329810386,44461082186765615965986319117693907,94907467501919670896285105224848989264142046906312492969140461278215530465917611696202760486370997808946828835173886362324518422727048147927,4716004358018111732702478730304845776240257846526047140984467543687166449697350599222185236559006292844327898,831356112618947064466112773719950764280554447890949005475714198777171727050031244633637905690155629587740858832179754083609297129425126582089806181566624767]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 58296062479069410686105679300594842591691752140847329843989956276834415929662004869186497490005218041869157871335414577184032706692788599072695192981552114012071634494054362942768889783731196429037445462128574480341797679598233384826355380866468849669962329416839537592865889845420253849069699689081886077815790562597090016197050042760666637722111722305710474747141673586824751470657757490433715542651376830261320707126794696417198445841476914278649858207932868074713266393892057485312043519301358264433764440522959246463434061560104081442771428162957797609126096914637999928393782420561318533542296979877547783386162769949841729467829798321331232433150537777486279433630670086786594451726768470492080455253036819356205932635001616999720001480422152372233444025614467013814336563692212222942590987612154429639228404776446470952388358654264731494357631403697040376273510478211889566816305633417920024239513583209430394191653349827385127595779143905190951803784962989417575427461244217165811944357760556983214967352101608497436340760134016556729931656559289225252659369574211701028243043907160988525518752160898649330744035724709198581073572085820542783962502022666350921563027507049747066635267909811101632207082430987076963228781606191882966522431054152074367187884068553574216876970939348506653643378809409221297822964769100216739088010765300189380266714176032927442116561853588745130047854507777389037219029172143068161757366680524452652734994906017315740852598485183932661141637311010106511418599114043121088411302412063390586184510658559563489899377301430432952275688542232803002922937566325498262472556100446226421401667213665326709968694825944641338754334518320481073143317711679333249650838279734250408764128190694147687072582119659244016389682684028762281101807284702729142126382196659145373834736814448573534002448013500144106259353395574587283754076544211871395652181307848321916678917622788174783080150544100622917893888911575880048236717299188514494268442590298469331141290063691507281629251215432144464115551303509394899441009222825559560993905852175467413329419198672460217726647755976612279947296902306228536280986732129303261293163556376469745515581382897078239955222079751594854539318836650061583030352870954167036099021042053254040238267214181860049602038270541996414643952878347416048266891317352788805190524854934117677415234934909367610447983973067333222997028482997427281363254372105152748593302983326279735548265445951622633484599506193642696127257193051119716711401390146914963771596952339827011487773384304003235228394878131144848512262336409935534838569535043301835969297586982190779565865658863260252546346049699635450476715284489102896431567837054569050869207644851478686697780901919428593859739096757929712638602038948681953072931453147911720809278254224448300299951819550021724056252330855269287537628815389456378845793373034339891231590716621770600560541349268625094862322241615507710734589854075624675145673692829490042801162380074130578652970278738774240333)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [571203542524704830630969563755025962520228796061150579984889907653016459425833830227091364587881288021015,78314483179431057966603967761121057792665678161797546904830933095161275098621646442271446298337207858503507620889,2572472061266967941196943200108981671899269707602547594271109369007573972612385206867623722810155117072067344286487786524,157801685475037259981593686259400603037347950664651087947532052700706970057229653312811966845960591684026178504019215977843521676935199568926,21073691125899001374285358695292777856198817466913960498205194787050784016441817413030419182260608416949430797761353567286306,2572472061266967941196943200108981671899269707602547594271109369007561998893909311035001206736024521543073655883561022500,4679299420362782482329305634630375632638824761615088927214174644513508716622456534607307607849580482458137637,11585384216542928576206677883892698884782964710243224239397028964625919246327833459009126035666323527173599835617652376884454301360043046,314022468416377922509459246380176412654731542778221863776716299724041414086193583355734866493732957935236371372422186,21073691125901105723597719729989712751945981459780182176083976559281936373293002155128588983254791408826558067512757956228140,314022468416409279757704309936325837428117527761514239316366563733863327846557504901248990214697657965705356044776494,1497414270502943388791601805095697038291874001415447769724616440589669361311784869569596345330626834745300651637849356393253819233333,257251172266787433825543614816396095994122901375199791635762457660461734755170378314692560544804525136609587108800614940459250745,38332820851612460907922866516983720125509446103212225645655575248000442947718113240181174396202723474464382760075,249914984625692740376979496070327022830,233962301564954213651187057964654048637,1158556283561327161785160882098782657763157984051585583048557309419753496189722906117543282389742050400823603936940535940169783818634976408221068,238974296841674640561721015583917106086709296377909340967152838253380920411938952490095699893609212473002803607523190385137530260,135891462873206273242760492054788800402893014403621569809724408828657256082028223262723120884432876949,86383317097998953153424713959931159039535960442692889809794454,86383317097998951235527954462161175635308213525478500482692505,21156363473349222134402492268876301741708501445963568377740380565931790869008089046414354376091952217485391920882480735958427,1952132100338757025762461731295162765655449681777081688052575091810467257197929211635071867562618113427610510192916755970852976178595,314022468416377922509392480482053426745516321728826610628797530396432369703660312213095594769874482565780451063084454,127612297530110479096301852871817934248,157801685475037259981714739078048693622145357595761125795698450137682973494187869398298975680686406304593042066193051170570981687127884019113,233962301564951795799764016896077215147,314022468416377922509392480482053426745516321728826610628797530396432004328250979487366063661753479782709527857706414,4679299420362849252296032870836281920325705459421206213354735131459486554324068474839210591151234387787494831,20988882395507395038539827062862049494052861930152195637794908724513913560499327587873582172364930504935564004937222304809992906415912368,20988882395507395068793179494574280088878905941882460335505935950799712613914132700225459218888712056971963712595034202485027184908023219,2356941875680396012499739769079724884264858127129039119501739732125138694331147428043941274330830089493820588207529881719716190467520,94907467501919670896527196078274742364033103956501186133185170400187499852872480819010649013866550357649875852767931297156075064141415560642,63885037550868626647825796410711591133891698928933581509054579192015544053776454064696147733708925518589838079448,63885037550868626647825796410711591133891698767173901506150740424013453531658670022873281198465490631968176584172,63885037550868626647825796410711591133891698740204081409872595527890082427742673670253216375607015241700457166323,74556815046992924835355596243736536299367706577498021968582204483594709709766631610994779223457098138173697013238,29089035098832205578704048666281016418589664855939334398235123361803999282102396808100592047060574928598153384608854593091064,1295799441377900115542007081818703700218780532967196030478761313516708364977293107533843142385463286188267103665956720337928245396758755453023743]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1968654131668793234326167638685269725842715064420534855506124546706410317217946543623713943640156451871273445315421733872190152741388388595246624165060595492510169359510918634618237759061913986727069287174621834655106835417237796600587906080055966964837234015155814713334258830271359144784397308146701206529388164961772867204197359692760261955662966996805974541932743538914781435121781872805551973210070967368563108371177892697507852911194448180513385880370952073684747502921785877658633817245367950593961650942056223543072015641704670096577507579392523784006873403541162849116981525804466678829925321176397287660700043494316856513020467026935400303989247094446433964754193657699401309388228526388207347231778225878352678916915021391282293078308958751985172950155382725634482582321286831331427392158372751615587468717033839270556744714230854136715430600135776896123812104183364980855884396355324370574774299243581298618731330858006901576435035804261990468388442852345476864915250404342052552986220881356011124150596061440041919713642718198150334886271831519397500655063223598779012858049435210121494505886610489428429896507009657314416022126586359601200824026590534645061730241743118048564098460779646758934246543987038288391068261888208037693686226047646820693390003057023064712444833658516138017054378713666724759123175766477491994133693480116413806007946469384074443751043086085313741311208297672881259320114186444042804634983566270696866734459042915717543820225657614618185140778275372447495431329583910476986202456822984004931602202252233642643738227051030820886507174451802796846609094759702122047858385928205168844201903398100978737480142137159085119368952789659405698008198472038457653752464058017336314776888546334276054339559358544652223960534924611851992035887625209565273723088398818053182656616242556422108590485741800353727514192546349808755737820158711411071555527939133235015252278580426746573191691696273906855287207209079108170503458225283457281655490923877894014482543252699594187852445367808576344153338695382956587350459592059589658070471452513255967402220627519383291032793809351451797689315184072907658572238019574024313317629181267691254683725557102865408464481667277365498968213470624411272409003733517934508334328352258276011473248303068550941535183622048194850340208658968842314432299588762971418026864821259663252277285838656679744984455799174765171521136751207176456708886917545397968842495313353190157486130998772729860919383240560158976142482804149702276109537463927369428420674331939401299787319121524073946621682229714428017577622882436535465333917166602819688402988679795778003980948491921627316268850496184657131454320778451756556633620381575154968737933726626859067157988303779323573989027251782603937739713252051163979108080851617271216021704217256451016723337522212804856991794726247491800780002431986022893092556291822899194617063861507032588617177833978828648838118697340880)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2572472061266967941196943200108981671110016004164105658233720503115964590822652255870459951089254482356365553163781125770,951961242420503894207265919606560336558397095504463932065257363436968362014591951487253053003306650154849,38483200975586846455009844407953458823925706281091086566797343526356963562415239969441248528417567539522927966051,38483200975586846454973174277902259434927161466346975830321890386173491608669287309509919443120460903690488887140,315254382392007446159440649464026687369396565862772874949343185616000664192101447143163773126489131807411046698825574,2582563900555324998938684746610063975675983991731002566973732435289656858664100736508979012489290302881747222402380707687,571203542524761869131369597349722340145509360617855170390577384871597447534984180101168414793999937812328,314022468416409282218461520076898019016056593986371044661893412053802541400572952220286467791845647166506407588640617,4679299420362849252296032870836281920325705459421206213354735131459486554324068474839210591151234387787495274,4679299420362849231924180105887560197068785053683913885324561033523298934858788734349983435811082700314490731,4679299420362849252296032871088249126554912321585793560921749857850216637082049230229172580999479041699460972,1414231471745962960962729233873620468899961184757943503262428333220321852113957169665501424559659814381103056414758931684883156809584,38332820851608633118822324277897969288461353117948449002227408594672079387970137231198933563146860329786635564913,19535204946916181287701920205916969103950058912438708112767069147732661153253594976302536247980890583753533984142882784689627553010399091,1414231471745962960962729233873620468899961184757943503260619192280908381422429367380096180735953792257478468350682752212807673034615,4337686864567520649610186460476718808298620936683294175287015684289587477430853438974961074322937884930562923117076920184,34401264537855543892709534736856955,233962301564917944548577176365174404989,204985596545651556892991489887617775736952730695554,4679299420362381972512490756542286673920927576844598039740450081617884735439393279436539317976824983987533700,172635677703364619258145658431838436197980712506819132557467057773857105370539609493611133655072838861640580075208467515946678208,4679299420362849231924178041623993796483048182828876193263459096983184070464308520806652966583796621794981826,314022468416409279757704203994041337117969176298045516277409940878350439430491222036249433930352660388550761362077658,21073691125901105723597729846625089747722699226423802223581845788734048019107851558244177383546097783804352586582881866987500,59842803121178845091604753026233538151983133642433723073489827428431911164930697111663818909706724923227901766423489629196999073756335245429694491341346007867832319]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 5985130920005507804138255201858422023309127822157831153511815675476555180235287311181724225152539618890748101891078835380338365257913027328067263351456104581572543421653564171558395286891084600375271390674965490299879360926123299437891816732049253929360954966385315790712862923046351576350707025005088350581130288896858417339380798416687707077792442229866930363871763127474519991586226962323770652609111017093244176936441132166995432477633199727679245547532887353662603880594846510905982720280105266641202433056437157331545022904618279710402570095141531643246291964262940890673062593626460682467946668535718468280387401069509257411325686200804999705906405712862508737433570219729472368940114397888999209195930546943477921039735564804434039642635245970606235385431747839684276494520292122971776612050276842852175110353017737407806858434747729711955537112428421715563549378568473605168042126580416650679530788418162770599924467620465420767573395272023817159272506089019020935212391055381875838628946340644570370161791305345425700407743203142384665661533204204203711705888838047041878466422131215031823336761430237501028009648159103081879804508882302791269638059098045518866636610384736327987417126733735272367881671438958198096377185655290488433012438273625787868113018511154245797664741392833564226373506717533040263117641483552659960528537885445806954856519433023042136367381936738056433786414292697558285273253761969528957149361498514956525603821384196532758327416799497805732781295150499806737356944985061446155810236584101520470180112753194312570115601995500853841134026833872252343384911434381306181055636985588724127876105649460721987696158156810019898218986294032950160811926784217593585030403534735292058139408521234503505365840592021442684048528120114451356041158236839560754205141421527917020871271115807740536247381805199697651790220034709753126241088157382706286513833656869927333860101961232766225218721477426869414129749102839542521793041212143423783462734190068486496024937302266258362775089659462076918185904874579906633767963752140841091645381371295673964752149347558447761625633897407899197099852969174948204280257084431268105669616937225757724614245755323136951018148130855946374728802540044325107773907357560947621390461443126211071196476596680066325290501752600497466915759859489436946056058389241219074443151686827405536274617796500312316489284185569848157661135029272260459653479153244765172645564449060271881232466287231221501106517089822227450309437960070560566412385425625662306552937752170205837048425362780525842758681363873901136271997694329000262542096236873695283834789480581959615311731038849864090213651286033124745992318080726273792103970403135124718915699473938248392215422894918723965417717430335482288986927308769809381697123013180807023891052308364130485137723241958375808586860473880426768047198782055859738904491165372907908)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2341300876828104716183524748527040185448518,233962301555048275485264786507111643209,11585384216543672355020288343578447176620060048877682566325318333040617875478847672360076663019380594196821880517340319573231539683702858,69726994937097757645189348789073798541272794587628963729643915050816072582180670177571627295314131109,4679299420362849231924178041623989273133409897780926634281102213996895622668680394680190152661878339423811751,5986530984869168037035320869127223117148313486121001703274591806741915597358204102283308639637385799186917469591027439913074914381151576469682238392640741685427,38332820851611093876219897029828204822446202080725428709144209508562951632676720502797552484001863692194796386488,1408602946274962158770610088743001987837703934344223368951488291357983110610631191162827133467890868619530632626646877165318057562591878826801338,52643278210381027789552984120898951126186229107793476950558912764423645832931956962626418855146079768335246017292494366956768992480342593445585903396252223205914831,315254382392007442331351224612834590677334577186260786578945916702342079055322951993840843321560305548967175665072336,314022468416377922509392480482053426745516321728826610628797530396430908068104163944702295744143618478528971973703890,8791621399663609849514560166679558279907865690817791551889514409966131200156138975076893585634386151485650200549117943899871211738359706174806407428,19960089889033437212155476648671496,571203542524761869131369389846678378068066238681765846712007609797188801160205381290890825587987807582546,203953400532273262907550480483698814058971288319951906860694430166441992602611141372401036694156395291849133399246022211494356723830655924564,148890899172158333981001919717132220758,38332820851612460907922876464177082562789848582853743042525977709943945867813921945611211189374905545937773508972,674797688934107065143397547008084059290076850457907491988761761326027608600908695215437621057568313776299149455636845,1670797421403187750258922335539681292798024237631363064394405695979960282189081585634792388867742881018176887902101372525405618122089059399612783,921568931322139313247693488479643923910829162631491162128868915571,702375872511313098096949525647025504835058162106374073035074258840826252821694932458434458530359107413644838161229829806098180300291784611250033165333444241162839691312111838006124787015625266564074165090691,350531041661110054497539310049799893775612424118567292595440728536,33887797806595676560937090863374363962317064883494202470286791299212838297932465077044859196252920846133331763829784800744981446249732415153228280637723742843400465275229944297,21073691125901105723597729846024314873376131682590316620453326686016534666513401391786995507458972900497895819404470655236586,11966862793364768648288024012083917352171924720556238520156405590644331124985612178138195986071385233859533850952706113743765805828086094804467348902660277162237024670779993798520151849471]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1068655840238808649774590633772256198795081828965634852449852435467880062645705145269259021967505409837696493279028140385566816470556930530888853610470451195606407600453509382325800566924845703838040473719150738794837839138094020994833334557783447156078680670322601812085744988840284945127139111941480083710647391924996704721815252623995198483156486354282583126617654191515760824009496760620033724464074564357312329252076057324764360311063723814379298290569165229466594032219689644085068726616550278011696259388758434237418595095033960940469160592735911812540132103205184422981279170365471989059017216797281328035958118009985921365833823717329940079463489503376958591649576429688908228231103022351061988685417326024855959254850149947228115566819787775895278608615724909763733507274253485948846452607198979493762447678940928214041594737225464976151868112616406187062185562167480307131754828214687033007860733731417764777806722217400445724492315767757328281349091849661186990143474193695597801343724766644596558205091119835314419222526154837793408236913135959779163530236712419769811942953705706531599476144793480769045889129224864056902161868729369092134731004390890242370140526119949170770201421997214657734172038866458564214023659569470187163228678510285498017173837771236259258895088022676170304154131862411404302620813551170763329699210078386220142223452213819780999485014515771552209476258882074265600877305048837536183817023476767615471869630377931520391476130588916366819948737064816121116693377294811381743634622476153307249615760532438437300106775770819830497522816418497986840136101892375476839610556969939159903730177836678324820153314847160287379577497377843455024966314059813220645814267566184042080149905043199564544988602101256012812857866440091387517597005160545213336706540510372260496205318095541757846381268156134402708497121448877793963396688855508513449753381842559186293534328073451824482327249053644314796946057297067558810117575125293141887266982534877437531593397976953871070418802654614161343195006906506787471152355694391626206197326059589813529956699626446109077161918583287926070411538723509550693581145215425728358351787872175022921356340420298827547651677715370945066181991558902062924469813787949339246324899105294597956196358908607735940272378005178356912237045799384392698639777425228922503258048543081308058654430567975616762869563590754648801760500452566927380092704707026085547532792688624681407234466599011856275850018998416166572011946332626264305595477051801266438484224582482618270395202417627324809611598585794119400687865498040583412888664266592031454138342103558454541996070153963897776309198272327833991113959699540784649379538095490153853239683348911939244204138994671684676303168486902741727727881406803848133529363615489122300416198742599530559318902069423756597582913305676329763707764199133136)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [314022468416409279757704285471998884905176545337487985568056654301573121126768630528028932271702715289922228495432453,172635677703364619258145658431838436197980712506819132557467125177016188898493784654942305090476985889444730497962301710122728313,425725469828869270426393596323565061578171909990744222754278002378987293484197892992168994195935254399047249894711022612334171461815741040734654107860699645740937493503]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 14955383912797838271034035626115474212319577985159878760349834112300640493760721819476967090997212682937047984967999013449063986156895090391855346514695708914101493568205073288740433570149332051029772338937077529943326571404226152261561934236229543700904649687942793033050352961990862401298434362539617087846704237241815910792319970831720394375919529118044392302662298304332170300948778501744496229353155132622751481729197023063292284799472039085069227332411934719829385197019044887597491363782443881347056173948060383232883578225277370930218757112799311446343852931681506079682169144589685327527677482151666209156996941964923565549256974186860518401950159205076387565804473806947029625925642722924909551637757510998721628391114572244576485998236718188139751585797863401853549419738007879726427994110373247594278873709661072601372552439469661906361308237911262334801847109271133581279849566103318688589291987064605954550902769881070594793802740644577901126423501881624130129029403163395430567189165754142637276119544537427908103406614151331938731238647666557282178960611276113289911398564298732563253908610042978176643320241738799460254830827558297200706471440677712841239400342655492477232414740636059305124109653789100733853568400963659062111526725266579209600700000234210665184155220690997414485973723651224277382519479392609928017871435643642887009162850355012618815314677305005770206970735941584504141178316067753714596519032446568795071926861763527414856389012060760323075429761828865717064662901031368814870996149146798757291146495401421782062540008019453605901953158293937359844623082859907429296271973043379042447043120218295390781158481282352086142205875724901738728734163134654390575014357071013519800843997866111097007405873464133977325944616188782548329679832044116759042634323876631223226301421929746597904748203906659143685485329241423829481672212788031707419820137311296376410963309780550088224274965706281698877142417717194983293468313783816158002428041046911875282374148303495481420903867420145989416629489010865609826024414124689314649497451809981132991538477841336293596420878949298857539081514669557174244064780330308209161958789420624049281516894305699692577591656882370056117259038857921464957254625233090671144761962409619458531624110912449444165414319777654846862122892313034860754307627632545764162015492317635499612864129955382386265545597183433677579190045173397828680499097771172719487562817392508098754909755219806924385816690839765714593460350326561674167695539429472085028890122816643851179150925681341822419459086098725433457761539152539716155409336793614595849286267137072301385626777875790540286267748775646246089081740221610567368425733221174244514583517748322066127764572393205)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3550907604837915688699398253984623380630090981462021611657573546183732931874368914810603241541216708451969185803858459921,69726994937104720352950364971518356697759179737879732761995527356816763023549700380118362873625951621,314022468416377922509392480482053426745516321728826610628797530396432369703660303572789103614263619996157133132512647,38332820851608633118964918786080704579585199238862196722078486476546475027497920832360904545516660171030699031944,314022468416377922509392480482053426745516321728826610628797530396432369703660303572707973975849013314461343053626762,536890667246726392548428866044497580045492891063170265056477387738365571238394212607114986582860158967814666963762572,182789827942253831639599829723595829869613525563409151577711967845418623207004988961132366373367533538244708451885887970833710478,11585384216542928576206677883892698884782964710243224239397028964625919246327833459009126035666323527173599835617652376884454301360045455,172635677703364619258145658431838436145014793061272400300589396145058819838129537312683279365192848435193244191254752402939690384,4679299420362381972512490756542286673920927576844598039740450081617884735439961186905441564748695507023543697,20988882395507395038532438735743243900886330244497271146897370356980995835701320680085349443690151812444818442528411643905820257203371410,233962301564951795799764034490412318103,571203542524704830629512562085856665717062237900088016730648352213871903784588524147236649248282709704135,38332820851608633118822324277594412432760238709510947141553767068613711752719509745163943180042437941825179336136,6369132329170746933103555231760080239110671181235912465679676914329386642201269762290400425045026024790446672455084123127091237183562160987430829513,4679299420362381972516966908607337805553985123377421851073807175874363599366815804576438737085534654666227191,42294622913684013224020930634608153376579825342031092927956438238869303176049770366209450084103628761205275523653870477377735909394389659942627233020068310894624255]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4622125994943327402474187394919969688869815714707105150787058728359011799864904623608098572288655427225509475540440557510665549557309548112661079015026024208165544441844021587446235869484714123098242564309224050088842104756122107690003608696287467734548651621233071130240540607118953726886937777566061165477863489738890296160258608171059535088791896670140055694449974499720772593772452437339371491549238348061582533409407463457286978583200583159035100714229234331957124117307556189279511065613916253030740731525937034252625549144006785408631935022242532583241502510430199549318321667868024831775838052429767657512452951647266422340332290951308001341548100184836943240536664253480991452087505363438371388345322386398625189357658651700475642778803870907987012859716780320791401744813423996630749379736211606569501034532358262515535027589508626227709038197919896823063389737586205900642525305607603106474566928459190991175479435581610823345198028201020190144191064083570248565680287451957368946447438210566530977551774368405321593428491209984525883888818997324376792857108459976831538696138804928189239077003933401463901857025036545606545505766331444739347677969799489393267568482508761606008345717442804211122591794765050402190372410057070825108835011971028748495289831231549810582769275997314869854181373504123772486033235206235699866555843852540059261612563610564113825866438495866582035655769036414515614606608099035957761445062465586660460585322635131636098534558592172524149795019099109929631803568843597630009626813766151335939022914266273119531359754438313194289598180845740666284970476630643365599683763294586502507057781804112926044688480250106572279995333412149410303663832343868186812509477477878797366010363529813656748842920760961559358065171486460361942587447174008275624246936430703935826238711160391409575763813690166296758909621025137891187804497738932033962430803431042865557424673430120740743757228522660924908856450267764907459126726554487178324077045035742816270966133020274601698261892104078197708254640337011859251831067249672707962059757751225263840304160072687353927777359095326721990155858551483014167206909779891519632066979235634579007491741049529093265149736634876407147336412428737786083251884749663411706841481121219115273497348167770996052802328976250461497324361334374821539340276050129362275852554044456042885349772556599499050279945330267171300915561745088841606955280850710436954747353537808285238146032382251201222256424215979635950633342532078231957203310816266560000180038244240784591900840000362301816494476732747959835135641563184483701700502803287536696589050362876873529881271658543216064879579881878496494855785139067437088838875601671780436708080434457941825351919891189649493998751285700494343945582489378270907026804415732355045566227753628391918150148384702973050249817749918850808)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [8511596061657441118791195106573080327363509380747196773409905438926006766994032462364761875660634]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 347 s23 15872 (Replay.Compact.unpack 347 15872 37410679744577538617016462269306870280360299830394825518663434270488675590543938290279991394346394426667064538878504506401320965102816824840534375661011361571872926788503011894896551938889827503724285271558665166012063791577322329507887627138862724254375662887787877537513699746267913383779130158687634562465738967643554099791869579375241159439238322488014996317690910879297263961071772813205034733584022045506251092794997714084722107249433801330531741386504842564271659198223708040301625576161502837111349059716856852707533095477583269146556829832942334589366401994366614266848342429621422673477506293075650513528839174114907636236780093573436753674467534128327421392384075395644983421552628314553425271836425586392204871225693339944265383892067189636266281088755809241571169376833631952802548472697896128204940577973997440003893928591025122451034936136649144473815168253541910675227376979219941871307483203735829464081681010031558485114170693279127067152733759721477990302385718502309022669557916718852020968190123027193113986029908156840785845607292834773347564319245060545110830047357043737846378227989459119938102373323254574644204615895190515868324693942189888513594478054422850447299618340010396529305068305203139589181176185447149029219062952203995167247597780993126532749358997086581104395294882062748240102473147995617606742645971426900227070263106365727201823557114680388009426414433617590216836879900897639304134188083817774259108413520043820459578165504543651988845797089824966965998552414135796774988833681961292501049560608527578877230501647564920096238020950463705743891744106808172329735273981809510700655005251209180809361629336645035891362237339132112431473508514469466391776484591973429521823778808733452781431549512659358668621253927637195064591545105985622953339828282813452806758626807758520930380779740872280214025379533361354233497127348191073088440160874730172836171005104293214611845642118173694748060306498921603419636499328)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61966860498547015211501180819026115208943521438350737722753337806314365255688 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))) 16218
  rw [show get s24 16218 = 61966860498547015211501180819026115208943521438350737722753337806314365255688 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61966860498547015211501180819026115208943521438350737722753337806314365255688)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = false)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61966860498547015211501180819026115208943521438350737722753337806314365255688 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61966860498547015211501180819026115208943521438350737722753337806314365255688 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=52 ∨ z.val=73 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b26,b36,b38,b48,b49,b56,b60,b61,b62,b65,b76,b77,b84,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b26 : total t p u 26 = false := by
    have eq : total t p u 26 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = true := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact eq.mpr (j2.mpr trivial)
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
    exact eq.mpr (j12.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b26 b36 b38 b48 b49 b56 b60 b61 b62 b65 b76 b77 b84 b86 b112 b113 b124 b125 b127
