import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 12644987756547) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 13745036271623)))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 40133315338245))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844413698051)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 25840603766799) (leaf 668530540958600925356459376646))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 668530540958528860065840054278) (leaf 4210959)) (.fork (leaf 4342031) (leaf 79716807745551))) (.fork (.fork (leaf 79720028971023) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448230117843501064)))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 31339638366229)) (.fork (leaf 48933971894293) (leaf 64327134912533))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (.fork (leaf 48934106112023) (leaf 4210967)) (.fork (leaf 4342039) (leaf 48929945346057)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 53332286906393))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 4374811) (leaf 51129237069845)) (.fork (leaf 17044242358287) (leaf 34636696870935))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 53330676293663))) (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)))) (.fork (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4358439))) (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95111044505637) (leaf 95111849844781))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505613) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (.fork (leaf 95111849811981) (leaf 34637770711055)) (.fork (leaf 96210421866511) (leaf 747768376060085867642511212558)))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (leaf 26941189365801))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 35737416605713) (leaf 32439284441139)) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)))) (.fork (.fork (.fork (leaf 4325683) (leaf 4374835)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 30239992635415))) (.fork (.fork (leaf 100609542250535) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)))) (.fork (.fork (.fork (leaf 4210999) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 35737953558569))) (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (leaf 35737953542169))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 67623924949019) (leaf 35738222026797))) (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 33538661785629)))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216705591)) (.fork (leaf 69823216672815) (leaf 70927023349823))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356260921) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54431396159491))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55531042021381)) (.fork (leaf 44535120437257) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (.fork (leaf 53332287299657) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 53331750363153))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 831958574674831012416107118608) (.fork (leaf 4227409) (leaf 50033618231379))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4325715)) (.fork (leaf 51132995510293) (leaf 841863304062557166928214392852)))) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661)) (.fork (leaf 846815668756404478836625522710) (leaf 53332287348821))) (.fork (.fork (leaf 48934106603545) (leaf 53332287348809)) (.fork (leaf 53332287348761) (leaf 48934106505241))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 48933972287513))) (.fork (.fork (leaf 53332287234073) (leaf 52233044189211)) (.fork (leaf 67626072694811) (leaf 53332555817045)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 861672762837914890463374573596)) (.fork (leaf 4342109) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4292961)))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 57731273482279) (leaf 57731273269289))) (.fork (.fork (leaf 57731139051561) (leaf 891386950410734484999266664520)) (.fork (leaf 4358505) (leaf 4391273)))) (.fork (.fork (.fork (leaf 4334095) (leaf 64329148555347)) (.fork (leaf 64329148440629) (leaf 921101138278652443468940214356))) (.fork (.fork (leaf 4325749) (leaf 69826975260727)) (.fork (leaf 69826975162423) (leaf 69826975031351))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (leaf 4235779))) (.fork (.fork (leaf 70927023611969) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 78624276406403) (leaf 109410601984131))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 970605443289509498214958530568)) (.fork (leaf 4424073) (leaf 4456841)))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 79724190736521) (leaf 97316510965777)) (.fork (leaf 114908697010193) (leaf 990414902064898750246514917392)))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4456849)) (.fork (leaf 4506001) (leaf 4538769))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 88, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (leaf 4571541)))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 124805644050563) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413499013))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 100617059360903) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 130303739076653) (leaf 103915459813421))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 131403384971407) (leaf 131403384971311)))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 106114751783085) (leaf 97318524526737))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)) (.fork (leaf 101717107974323) (leaf 4473267)))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 135802505322675))) (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 106115288719541) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 141303955857593) (leaf 138001528610971))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 106115557138605) (leaf 139101174472877))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 106115691405487)) (.fork (leaf 106115691372719) (leaf 106115691307167))) (.fork (.fork (leaf 141300197744829) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837))) (.fork (.fork (leaf 4473285) (leaf 118211393167559)) (.fork (leaf 127008023109831) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4538825)))) (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 114912858317003) (leaf 4489675))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))) (.fork (.fork (leaf 4587981) (leaf 131405666967751)) (.fork (leaf 131405532717255) (leaf 131405532717199)))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (.fork (leaf 4489679) (leaf 114912858317001)) (.fork (leaf 132505178595533) (leaf 114912858316945))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (.fork (leaf 120410953392339) (leaf 133605092925651)) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))) (.fork (.fork (leaf 119311307415701) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034520660) (leaf 136905641107669))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587989) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574))) (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 136905775325399)) (.fork (leaf 4407767) (leaf 119311441764553)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 136903762043081)) (.fork (leaf 136903762026697) (leaf 1168683104938148213610415063128))) (.fork (.fork (leaf 4473305) (leaf 138003542139035)) (.fork (leaf 122610245066907) (leaf 139103053766861))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 1183547452611514839355532492894) (leaf 4407775))) (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4473315)))) (.fork (.fork (.fork (leaf 4506083) (leaf 4588003)) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))) (.fork (.fork (leaf 131407277777123) (leaf 136905372803303)) (.fork (leaf 136905372803301) (leaf 136904835899593))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 141303956250857))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192058063) (leaf 132507191861423))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134706483716307) (.fork (leaf 138005287166179) (leaf 138005018599603))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320629)) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 136905775538359))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 136905775554745) (leaf 141303956283609))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641238713) (leaf 136905641107641)) (.fork (leaf 141303956185305) (leaf 136904835801273))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 139105067229371) (leaf 139105067229307))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751857) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1089541) (leaf 1105927))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1794139)))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1957999) (leaf 2007157)) (.fork (leaf 2105473) (leaf 96216998600721))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416021889041) (leaf 117107719839761)) (.fork (leaf 137998441078801) (leaf 138000722780211))) (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (.fork (leaf 10201686040) (leaf 12080021515)) (.fork (leaf 12886040640) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 13825564750) (leaf 16107044875))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),(uniqueC h sub rfl (by decide) 7 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (.fork (leaf 105562780467216) (leaf 109960827043856)) (.fork (leaf 112159850332176) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (leaf 138548129792016))))) :=
  ⟨⟨⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (leaf 13422977096)))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16107331696) (leaf 16912638076)) (.fork (leaf 10939990040) (leaf 95667712540696))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (leaf 113259898847256)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (leaf 138548666662936))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12215148598) (leaf 12886237248))))) :=
  ⟨⟨⟨(jointC h 11 0 25 0 (by decide)),⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩,⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (.fork (leaf 16107044899) (leaf 16912449571)) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 113261375242286) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 100067638165556))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105565196386356) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 138550545711156)))) (.fork (.fork (.fork (leaf 105565330604086) (leaf 109963377180726)) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 138550679928886) (leaf 12885450816))))) :=
  ⟨⟨⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 131954281152576) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 14227767363) (leaf 16107044931)) (.fork (leaf 16912449603) (leaf 112163608428616))))) :=
  ⟨⟨⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (.fork (leaf 131954818023496) (leaf 138551887888456)) (.fork (leaf 113263388508236) (leaf 117661435084876)))) (.fork (.fork (.fork (leaf 131955086458956) (leaf 138552156323916)) (.fork (leaf 116562057658446) (leaf 131955220676686))) (.fork (.fork (leaf 138552290541646) (leaf 131955623329876)) (.fork (leaf 131955757547606) (leaf 138552827412566))))) :=
  ⟨⟨⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138554572243056) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2891787) (leaf 3285131))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (leaf 3776651))))) :=
  ⟨⟨⟨⟨(jointC h 55 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 18858770448))) (.fork (.fork (leaf 19932512272) (leaf 20737818640)) (.fork (leaf 21543125008) (leaf 23690608656)))) (.fork (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 33354285072) (leaf 33891155984))) (.fork (.fork (leaf 34159591440) (leaf 2302099)) (.fork (leaf 2433171) (leaf 2531475))))) :=
  ⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2810003) (leaf 2891923))) (.fork (.fork (leaf 3285139) (leaf 3580051)) (.fork (leaf 3678355) (leaf 3842195)))) (.fork (.fork (.fork (leaf 4071571) (leaf 4169875)) (.fork (leaf 18321965080) (leaf 19932577816))) (.fork (.fork (leaf 21543190552) (leaf 23690674200)) (.fork (leaf 26911899672) (leaf 29327818776))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 42 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩,⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 47 0 (by decide))⟩,⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133125144) (.fork (leaf 33354350616) (leaf 33891221528))) (.fork (.fork (leaf 34159656984) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2301987)))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2891811) (leaf 3514531))))) :=
  ⟨⟨⟨(endpointC h 11 0 31 1 (by decide)),⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 21543370798)))) (.fork (.fork (.fork (leaf 22080241710) (leaf 26912079918)) (.fork (leaf 30133305390) (leaf 30938611758))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 18859065396) (leaf 19932807220))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 26912129076))) (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 33354580020) (leaf 34159886388)))) (.fork (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 21543436342) (leaf 22080307254))) (.fork (.fork (leaf 23690919990) (leaf 26912145462)) (.fork (leaf 30133370934) (leaf 30938677302))))) :=
  ⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 18322292800))) (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20335558720) (leaf 21543518272)))) (.fork (.fork (.fork (leaf 22080389184) (leaf 23691001920)) (.fork (leaf 26912227392) (leaf 28791275584))) (.fork (.fork (leaf 29328146496) (leaf 30133452864)) (.fork (leaf 30670323776) (leaf 30938759232))))) :=
  ⟨⟨⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34159984704))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2433091)))) (.fork (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2891843)) (.fork (leaf 3285059) (leaf 3678275))))) :=
  ⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (leaf 4071491))) (.fork (.fork (leaf 4071619) (leaf 18322358344)) (.fork (leaf 18859229256) (leaf 19932971080)))) (.fork (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 23691067464) (leaf 26912292936))) (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (leaf 33891614792))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩,⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160050248) (.fork (leaf 19933003852) (leaf 21543616588))) (.fork (.fork (leaf 23691100236) (leaf 28925591628)) (.fork (leaf 30133551180) (leaf 33354776652)))) (.fork (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18859278414) (leaf 19933020238))) (.fork (.fork (leaf 20872544334) (leaf 21543632974)) (.fork (leaf 22080503886) (leaf 23691116622))))) :=
  ⟨⟨⟨(endpointC h 35 0 61 1 (by decide)),⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 26 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912342094) (leaf 30133567566)) (.fork (leaf 30938873934) (leaf 33354793038))) (.fork (.fork (leaf 34160099406) (leaf 18322456660)) (.fork (leaf 19933069396) (leaf 21543682132)))) (.fork (.fork (.fork (leaf 22080553044) (leaf 30133616724)) (.fork (leaf 30938923092) (leaf 33354842196))) (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 22080569430))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20738605168)) (.fork (leaf 20872822896) (leaf 21543911536)))) (.fork (.fork (.fork (leaf 22080782448) (leaf 22886088816)) (.fork (leaf 23691395184) (leaf 26912620656))) (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 30133846128) (leaf 30670717040))))) :=
  ⟨⟨⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩,⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30939152496) (leaf 33355071600)) (.fork (leaf 33891942512) (leaf 34160377968))) (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19933397116) (leaf 20738703484)))) (.fork (.fork (.fork (leaf 20872921212) (leaf 21544009852)) (.fork (leaf 26912718972) (leaf 28925984892))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (leaf 33355169916))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589))))) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 12644987756547) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 13745036271623)))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844413698051)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 25840603766799) (leaf 668530540958600925356459376646))))) (.fork (.fork (.fork (.fork (leaf 668530540958528860065840054278) (leaf 4210959)) (.fork (leaf 4342031) (leaf 79716807745551))) (.fork (.fork (leaf 79720028971023) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448230117843501064)))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 31339638366229)) (.fork (leaf 48933971894293) (leaf 64327134912533))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (.fork (leaf 48934106112023) (leaf 4210967)) (.fork (leaf 4342039) (leaf 48929945346057)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 53332286906393)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 4374811) (leaf 51129237069845)) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 53330676293663))) (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)))) (.fork (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4358439))) (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95111044505637) (leaf 95111849844781)))))) (.fork (.fork (.fork (.fork (leaf 95111044505613) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (.fork (leaf 95111849811981) (leaf 34637770711055)) (.fork (leaf 96210421866511) (leaf 747768376060085867642511212558)))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 35737416605713) (leaf 32439284441139)) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)))) (.fork (.fork (.fork (leaf 4325683) (leaf 4374835)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 30239992635415))) (.fork (.fork (leaf 100609542250535) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)))) (.fork (.fork (.fork (leaf 4210999) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 35737953558569))) (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 67623924949019) (leaf 35738222026797))) (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 33538661785629)))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216705591)) (.fork (leaf 69823216672815) (leaf 70927023349823)))))) (.fork (.fork (.fork (.fork (leaf 35738356260921) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54431396159491))))) (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55531042021381)) (.fork (leaf 44535120437257) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (.fork (leaf 53332287299657) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 53331750363153))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 831958574674831012416107118608) (.fork (leaf 4227409) (leaf 50033618231379))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4325715)) (.fork (leaf 51132995510293) (leaf 841863304062557166928214392852)))) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661)) (.fork (leaf 846815668756404478836625522710) (leaf 53332287348821))) (.fork (.fork (leaf 48934106603545) (leaf 53332287348809)) (.fork (leaf 53332287348761) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 48933972287513))) (.fork (.fork (leaf 53332287234073) (leaf 52233044189211)) (.fork (leaf 67626072694811) (leaf 53332555817045)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 861672762837914890463374573596)) (.fork (leaf 4342109) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4292961)))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 57731273482279) (leaf 57731273269289))) (.fork (.fork (leaf 57731139051561) (leaf 891386950410734484999266664520)) (.fork (leaf 4358505) (leaf 4391273)))) (.fork (.fork (.fork (leaf 4334095) (leaf 64329148555347)) (.fork (leaf 64329148440629) (leaf 921101138278652443468940214356))) (.fork (.fork (leaf 4325749) (leaf 69826975260727)) (.fork (leaf 69826975162423) (leaf 69826975031351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (leaf 4235779))) (.fork (.fork (leaf 70927023611969) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 78624276406403) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 970605443289509498214958530568)) (.fork (leaf 4424073) (leaf 4456841)))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 79724190736521) (leaf 97316510965777)) (.fork (leaf 114908697010193) (leaf 990414902064898750246514917392)))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4456849)) (.fork (leaf 4506001) (leaf 4538769)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (leaf 4571541)))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 124805644050563) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 100617059360903) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) (.fork (.fork (.fork (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 131403384971407) (leaf 131403384971311)))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)) (.fork (leaf 101717107974323) (leaf 4473267)))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 135802505322675))) (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 106115288719541) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 141303955857593) (leaf 138001528610971))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 106115557138605) (leaf 139101174472877))))) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 106115691405487)) (.fork (leaf 106115691372719) (leaf 106115691307167))) (.fork (.fork (leaf 141300197744829) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585)))))) (.fork (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837))) (.fork (.fork (leaf 4473285) (leaf 118211393167559)) (.fork (leaf 127008023109831) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4538825)))) (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 114912858317003) (leaf 4489675))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))) (.fork (.fork (leaf 4587981) (leaf 131405666967751)) (.fork (leaf 131405532717255) (leaf 131405532717199)))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (.fork (leaf 4489679) (leaf 114912858317001)) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (.fork (leaf 120410953392339) (leaf 133605092925651)) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))) (.fork (.fork (leaf 119311307415701) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034520660) (leaf 136905641107669)))))) (.fork (.fork (.fork (.fork (leaf 4587989) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574))) (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 136905775325399)) (.fork (leaf 4407767) (leaf 119311441764553)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 136903762043081)) (.fork (leaf 136903762026697) (leaf 1168683104938148213610415063128))) (.fork (.fork (leaf 4473305) (leaf 138003542139035)) (.fork (leaf 122610245066907) (leaf 139103053766861))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 1183547452611514839355532492894) (leaf 4407775))) (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4473315)))) (.fork (.fork (.fork (leaf 4506083) (leaf 4588003)) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))) (.fork (.fork (leaf 131407277777123) (leaf 136905372803303)) (.fork (leaf 136905372803301) (leaf 136904835899593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 141303956250857))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192058063) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 134706483716307) (.fork (leaf 138005287166179) (leaf 138005018599603))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320629)) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 136905775538359))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 136905775554745) (leaf 141303956283609))))) (.fork (.fork (.fork (.fork (leaf 136905641238713) (leaf 136905641107641)) (.fork (leaf 141303956185305) (leaf 136904835801273))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 139105067229371) (leaf 139105067229307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751857) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1089541) (leaf 1105927))))) (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1794139)))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1957999) (leaf 2007157)) (.fork (leaf 2105473) (leaf 96216998600721))))) (.fork (.fork (.fork (.fork (leaf 98416021889041) (leaf 117107719839761)) (.fork (leaf 137998441078801) (leaf 138000722780211))) (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (.fork (leaf 10201686040) (leaf 12080021515)) (.fork (leaf 12886040640) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 13825564750) (leaf 16107044875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (.fork (leaf 105562780467216) (leaf 109960827043856)) (.fork (leaf 112159850332176) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (leaf 138548129792016))))) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (leaf 13422977096)))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16107331696) (leaf 16912638076)) (.fork (leaf 10939990040) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (leaf 113259898847256)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (leaf 138548666662936))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12215148598) (leaf 12886237248))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (.fork (leaf 16107044899) (leaf 16912449571)) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 113261375242286) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 100067638165556))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105565196386356) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 138550545711156)))) (.fork (.fork (.fork (leaf 105565330604086) (leaf 109963377180726)) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 138550679928886) (leaf 12885450816))))) (.fork (.fork (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 131954281152576) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 14227767363) (leaf 16107044931)) (.fork (leaf 16912449603) (leaf 112163608428616)))))) (.fork (.fork (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (.fork (leaf 131954818023496) (leaf 138551887888456)) (.fork (leaf 113263388508236) (leaf 117661435084876)))) (.fork (.fork (.fork (leaf 131955086458956) (leaf 138552156323916)) (.fork (leaf 116562057658446) (leaf 131955220676686))) (.fork (.fork (leaf 138552290541646) (leaf 131955623329876)) (.fork (leaf 131955757547606) (leaf 138552827412566))))) (.fork (.fork (.fork (.fork (leaf 138554572243056) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2891787) (leaf 3285131))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (leaf 3776651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 18858770448))) (.fork (.fork (leaf 19932512272) (leaf 20737818640)) (.fork (leaf 21543125008) (leaf 23690608656)))) (.fork (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 33354285072) (leaf 33891155984))) (.fork (.fork (leaf 34159591440) (leaf 2302099)) (.fork (leaf 2433171) (leaf 2531475))))) (.fork (.fork (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2810003) (leaf 2891923))) (.fork (.fork (leaf 3285139) (leaf 3580051)) (.fork (leaf 3678355) (leaf 3842195)))) (.fork (.fork (.fork (leaf 4071571) (leaf 4169875)) (.fork (leaf 18321965080) (leaf 19932577816))) (.fork (.fork (leaf 21543190552) (leaf 23690674200)) (.fork (leaf 26911899672) (leaf 29327818776)))))) (.fork (.fork (.fork (.fork (leaf 30133125144) (.fork (leaf 33354350616) (leaf 33891221528))) (.fork (.fork (leaf 34159656984) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2301987)))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2891811) (leaf 3514531))))) (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 21543370798)))) (.fork (.fork (.fork (leaf 22080241710) (leaf 26912079918)) (.fork (leaf 30133305390) (leaf 30938611758))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 18859065396) (leaf 19932807220)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 26912129076))) (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 33354580020) (leaf 34159886388)))) (.fork (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 21543436342) (leaf 22080307254))) (.fork (.fork (leaf 23690919990) (leaf 26912145462)) (.fork (leaf 30133370934) (leaf 30938677302))))) (.fork (.fork (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 18322292800))) (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20335558720) (leaf 21543518272)))) (.fork (.fork (.fork (leaf 22080389184) (leaf 23691001920)) (.fork (leaf 26912227392) (leaf 28791275584))) (.fork (.fork (leaf 29328146496) (leaf 30133452864)) (.fork (leaf 30670323776) (leaf 30938759232)))))) (.fork (.fork (.fork (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34159984704))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2433091)))) (.fork (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2891843)) (.fork (leaf 3285059) (leaf 3678275))))) (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (leaf 4071491))) (.fork (.fork (leaf 4071619) (leaf 18322358344)) (.fork (leaf 18859229256) (leaf 19932971080)))) (.fork (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 23691067464) (leaf 26912292936))) (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (leaf 33891614792))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34160050248) (.fork (leaf 19933003852) (leaf 21543616588))) (.fork (.fork (leaf 23691100236) (leaf 28925591628)) (.fork (leaf 30133551180) (leaf 33354776652)))) (.fork (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18859278414) (leaf 19933020238))) (.fork (.fork (leaf 20872544334) (leaf 21543632974)) (.fork (leaf 22080503886) (leaf 23691116622))))) (.fork (.fork (.fork (.fork (leaf 26912342094) (leaf 30133567566)) (.fork (leaf 30938873934) (leaf 33354793038))) (.fork (.fork (leaf 34160099406) (leaf 18322456660)) (.fork (leaf 19933069396) (leaf 21543682132)))) (.fork (.fork (.fork (leaf 22080553044) (leaf 30133616724)) (.fork (leaf 30938923092) (leaf 33354842196))) (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 22080569430)))))) (.fork (.fork (.fork (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20738605168)) (.fork (leaf 20872822896) (leaf 21543911536)))) (.fork (.fork (.fork (leaf 22080782448) (leaf 22886088816)) (.fork (leaf 23691395184) (leaf 26912620656))) (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 30133846128) (leaf 30670717040))))) (.fork (.fork (.fork (.fork (leaf 30939152496) (leaf 33355071600)) (.fork (leaf 33891942512) (leaf 34160377968))) (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19933397116) (leaf 20738703484)))) (.fork (.fork (.fork (leaf 20872921212) (leaf 21544009852)) (.fork (leaf 26912718972) (leaf 28925984892))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (leaf 33355169916)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,20771693305280312827445610525757459,2535586541190792238241093783572,186104251986542214890497141950568992789,186104251986539797038821883895200616470,22717804197570936019325552790081560,43567507215594198805125342282715166,32886730854116157514563312765433374896712696565794,36348583891762914624401709066096677,25151990491887668129870123727786023,329669314529127012267222960764056244264,20771524945435118148133764784984106,334986226631124635566015799560618381355,22717804196366732980586534314741807,204715716399240931661029344854877540404,43567269502090665129625028923592758,196739373710084838569004015051107209417,3169205089899514502266808701130,334986226631124635566015735788138664139,145237709004,143085244621,337644439194149424428049649083057311952,41216362200273177183272971102195923,24989711405599679413259709092335829,147387617494,258732558926366215664046295,149531234520,146314006745,139865002202,149533528283,3347527697054309484932488564956,129667797214,146311647455,15578396065443909484708332898619617,310730685032267724477960418,232140323415797669238149348,233962301564917945434128989302559871205,37930991825220477128935,212692057929625910616795628322530791663,25962752021863400093065534578921728,36348613611995264012430942070116624,20771574415884892637034747332006255,1644360053834124851057981014944967000494448,186104252075675106644611919399380095346,20528096378630978767029331365859702,196739374185455023761037313553412002168,24016036828635119678110564402598266,265862232723678548598829126245079847292,20528264717921630841987060077302146,11106734903522168657075622219490917734616961435,25680515988141875892637,265862476172014914599720371987679809959,90986193825685377104644462215445135714122268971437,186104252075671479867369263687937561006,43162096766047774152942870219264431,24989711368122979023220606944547249,186104251986539797038821883895201075634,90986193825688701472747756850853966601736454181299,291381968131423621033005495,751328401830199965595201289394025873053751355124289976,573443287300245200611516850901888043340113189180300555236041477051995210881215945015599475411974409523656,4605902978598328215515200341922988595176758084549092975632888496522238128342872889360300731767981586375610879]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 8885643317699224183071299844682958662493024019295345636591616280669299412221146526492107480996395936620072399218152869874104054544248327449559962334973009679263757992454940570940442622469382787282992658378003988597141490337369556158834812083662920253529899382304972267551509538406144527137359177111355617560625319630729054584670415398630125444740091212780390779573404578444148929734899652386259258611400631079136538119904621856176892555509175076641660176894608664492885986105334997833773490009500074984792855972262456257046226650677340489246657152860975251933323621448665060565169058155070797554067469534632211861894020697823583064164225482335179466337208897154372679706240208718519006557105974883579409836321895284627040731997014162877482130501184490376030588850044534339131269325299493079823830809714498621903642951365649915395763625022443132311663427914212034427842274915526903816777037716077907544543421316729452321185138819013357851410269303889411268906519483198539346288010112224256347165885196550453124331153463037988886488892135981750952587911928513329615814505995365322797375065091970778856513818614784221995581157730739710516161356916033440397762593393374175733531163511789873868436253754189789105581150108808933223926412898249422001574078917516487238617461394995874493183569179063098795655970311356133587898348528206389944816932556327147972077711112964133901457162956500484552502007771284665475647203825481557173115040926546861798397611145017189843510208542473532723940917320270283031628878988301073588989100387640942987505653474500388507108137178989745232343020861937953329587909743590429811635725795176564628915045510583639024991534854925577977725653959645720618798345266011905628084535833346749332843750442233940544987587098079156263288005937119463891548375061943782210539566666633672375251966753570456372201863688019761627692432017496186788915111841794877855884520313828904737863203987862478333142950855474503490274842750283539383766126122087223460858599804057090661168668809875662904860342604999759282764479552545707525196915377795762137358286792134073834397824581118566212627525911735433222281125818898791121803558492804553664800108166371094649905631667188973973703960792660320302686400218235333331097090653172424125869485479771031890667376188328584609794950932242110934078065978881792548386276080318920493089092375513134973697607196811607630768770180100185091612648618810979742009769765238988488413680746051836861834547408495089494030227479928610728489462777902110624294202031239689460270325589910689463182974338469000884463062269569584657034952799878930860845855932284588548151034419745930308306319204992047116543874840684004102595844053734018846942531313142467098298579013332960245763453406653618047088258152748305723183675827936599925604347356788095863299396288525990397994905857932846089186087810218745311545144256138492215926978850888070206619223529114026408075214173222907112124237829123314527322047715683408776943129339025322199484110511252488197209034085551336089365439499365184596315123962834438993354669444856386143667139499725407365237395430067101830884978315000684700063894214)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43242750948432238402841872903017021,212690516010896621932307325074059301526,32454242362093741088905258800255644,2911758290802637286683556647581,22717804197572706780649241734025886,40242836246231324739646833957540511,4437082994599965164110731023010,2341300881777161219535163002771723456516771,32453915510862602248077773164221093,1393962082617527843616429619147690730066606,110464539690253933991034224379553576044001492488221429137671667255012287952237632622446604032141267634,329669314529129430118844100839923421876,2177964678688214697677821434996383518560949,1247606454695764262518022794493121235873312566073337388621522920937595702775929164311067810315975180522166,329669314529127012267078770800868201143,44542568424457712653901311507501753,171281835089387574307023303571711355528227158209629240461160518952764545693224755888504316331904953813544476816317656633624859335,180789044280418483373714350468254405323,329668097554835392831448998308226798285,1229688496758341828833563256248573681648339402095460192342323008129885367806487876748020790369802323595985,4476666848432088471460024292054,54640601848978628977417969761551445214360679917802768776303319,904031575804392245143645056591249485087655456158094042,1481004570367263352856031381048371540398812,25962752096817538833002882751959775,42837340469862738669863241236419301,43486615319706200879726026239841000,1236407730984875253401782547680256283055313420179080060145064500296737661323941382479522621175186434659053,44461359499843887198057040104985326,45434994447018386152554990564086513,138791064306,138791326451,138790015732,138790277877,138790802166,41944676733798531495709248820712183,41944914447302065171209562179834616,42269195287456958222492404841288442,145239020283,145238758140,145238889213,145239282430,1211770538820919395149103718004026127423366238117582996063123095322175032837046589184973770423629466669823,1211770538820919407085650682594003395995975319709498915261164620186135950740959612080332968749198756385536,43893452030941640426186517068976897,146312434435,140937827076,140938351365,140939399942,42593713841115384949275560861864711,142011306760,142012093193,142013141770,42918232394773811676058716882440971,42918707850803954107855503203832588,143087670029,143085310734,143086883599,143085048592,143084983057,143087538962,43242988661935772078342186262139667,144159052564,144159904533,144158790422,144159576855,147385389848,147386045209,147386569498,147385914139,147385324317,148457952030,148461097759,148459918113,1238647475727053045675793025370847458760825984084398790481922964533740535291208520529544300342888752059170,44867086978116139380684467528078115,149531693860,150607008549,150605435686,150605566759,1256565433664475479360252563615395012985799148062275986761122877341450870260649808092591320289061608985384,42269848960903835281478738002481961,44542112777886345611356556604085034,19148456740462739700920832449975083,44217990394058842542234905365320492,44867027501375695995801217406473005,156864482255270293048355539223127790382,45435014256477161523720047385776943,25963197756440607443559670334100272,7963589438734071351946187107768776171131516464171910887281573757477558190628459777424284684756657115989381937,8550725084427529658918559199857352413062464445123009862440236097822691187101153971591518725551177597095875378,2931508511770125558515583161139,2931520601028285667213412930356,37322020676646271670718814619046709,3169281252668908119266956415798,3169281252668872081673844429623,4437086614293784211702045217592,4437086614293820249297304687417,2674044787859293618926168249146,4516285764802221305012859179835,4674732419752592854441660257086,2753282622960706511864854680383,2931567749578026538715247285056,2931509719957967308410813944641,3248480404358026903088705835842,3446574989898129970780940669763,4516285765982939033117445460804,3565412400770423373424914338629,3684259481425906158219733635910,3882421773158037992859834127176,4437086614293820240499064181578,4437086614293820249297305211723,4437086614293820249295157203788,3169281252668908119269104423757,2931567749577900431328611144526,2931567749578026538715784155984,2931567748397308810611199841105,3248480404358026903089244672850,3248461060364195340917863093075,3248480403177309174984658391892,3248480404357900795702069695317,24014927634359034497631122274653014,28559851265248772635984480359682903,36348613611995264012428742509990744,36348613544294680262278551577203545,2931530272877618485211369182043,24015403004544226530929624579445596,92007747315602274606655111094563386244611851848767959769486175,4549711394572603867728902718383357571207631713,35374939035030261663501614721930083,354244615838900883189965544579389297509,36997412994932974555177245632369511,1430899996627767868591858276044089805040776347854246762,10055260176516415787499338717464287047646333823093524179100267182837097931925030594483726806857290642884760433,265862395022569459364706811967606887284,305740289611161948329642283204863234936,372203474579307724337596985681841820538,12163171762660447947238513916862617852124649401321390510972,329669314529127008725412001644814013309,212690516020836410021178806148493480830,212690516020761455292052988652118086527,10073608165444336290333498319642983940783402043525891275411752583109301130793201890481926022353907595039839104,36348613544293942338457013966607234,13470597561009150779875443102776468853170017155,34887626399937359663845067264856964,10293784032579383155448137125591984287099872282486046263290561111690445726897696432056647803452479660949083014,285799435537612702230394078295844393863,2880193821469335973430541766318724724396936,1377628525841276796679312010525527233008524,10293784032579383126919189426110962031640235752610930417988030690899739034408040241104002039965466922844263311,334986226631124635565961729976810869648,11106778459664890910575025910906120530865951640,119642852593410636267825210153010729885,204715715834672574343773432228915319710,337644682622694467902191211262225814440,28050691369080579026262532968959820620433103412027760604904287860177973325667454161840,233962301564954213651331188558778078129,36997581374121130480728698708562866,212690516010896621932289288684243522483,372204042546194121397460360335843201973,32453905642403350847595833979311030,372203474559489802933572223882201469880,24014927625896553688260121381278649,265862476172013705378482625205320029114,305742966938750860027394045231904461756,1481023850745019875295676635358312045745085,180786690887019922300633359198328099775,36997412994933269703086823031706560,24014927634359181999515117696553922,41216362206313673940457628393935812,353595011675925481313622101479824364485,40891873363221060705815666282468295,337644682622694467901488632115015619528,2931567749430452586125570872266,24015403004543931401038843735184331,914780032049367674085929697732020411077581,1355807915735364025667565944146153987380174,36348613616830967308897256181634000,36348613616830967416983647238525906,82522998091320003090660802852100644667430914493967839795855019596723589460529789971787408350411142964774436967379,36348613544294680244259755021210580,337644682622688423272967090107370574805,37322139518890043049210806425490391,4516285765835455165716335203289,329669314529129426429441249515931177947,2700651025271695116664775025046064295482333,196739779526644011828361524457514406878,108163253709872121097190618865302575331717933470687,2931567749430542671314674815968,2931530272730134617810258924515,22480545122202621796268017445193195395660649446,40242836246231619401088478442165225,2931567750906282192812317610986,265862475864986437616253205729169937388,20908427134934856377585010695892856351775277433805614615827439526874619077277881151480172335245942850787873399015983498236927]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 41793066942111291502286535760870889543773603122739207660127593588461043764086336362250238261360102327408921894368120816272259817402751585266515200459469533835077427610225364908681423430129619784995268091853162992604883354977230686949554369785900252259090440757913096477321991906036673736432540241414452715335176457907151325107315094125749387416442959272392147252178602860501207165045455648411294546359688038808695545856945510932007197899747221057027097664711353861598350305908186063933995443218274972043088051039554471055422445035597738952925501035481168968786504946588782655777819207754121494853915748263002276086519311204863418993707713143961431569763451047013068140982110761489402613149848028604519787426621463117224940207435384271775053555286236642269291522252419209182351631079729072258214838748146896239052820622974720243426687507990390497247984209108058627282255710796581728383340358823666924910643890024441640449684980197853749568656907034166079686390889031655157138166545231407193488082435912792239584240575752271270844195489232249667327571743402891936246718539337911165608524907408627908865826441166283176180136812775064552950080157797472428536370680201645548534057036617285350837127509517049143062744607462226421824628309474095243493627445112882399467019230625556787570390833419255189387873423919685884294332114058044392816870482148440468327974192478844558477810249010141049781898380642050602350284205354505106147345894747966775428585894360422315576260531861043818531937676583888014360861720254347707403241503519484943096339576216564773562769047429323960921916242925481274456365798611704526878994092354744978955878983837619561049645933762329468221469995871823473370746309057795018208098616638794747555557462362284789074454415352715623225589222942934157887321333969782984242405950872279231421297456432092015213716172244651134296259513211980046636252150403564160453287908605077141178165522751708441598583505180013936915759450598215001197279652640975205592554551903166394201723284955954699981358568262655888267132184420543716225639042417400173080098526104792981712322459203707912259016099927047458650114805217055547684491759064149294904351712594112275766400580699060786408115992556005410981183870392499624031935515350269155427873425113510471182998664735315755971607430943470082620804906511349211322337613801606066221268103305933894633168622833012618679349382735354158347388519784557181986209285218408054847238697586887064448446984694067740363816592248052082658053113924939558412918110043894422579690809147300311225636739981176840318939243024004724499352937911682968834766774661218264630615020795147863552428943110183893221049117078911880743514451738612946991199532473367597514575238905631189135674182088428236868633736687189477068980663639736309637159622909757814524010219448133853642562730316916963515298444903582625853865450809148245876799366582619024038747424223236954077074501770743702191792278652162327581346542160078267953314973884372524695989402505616700504318845276009564664048884446423578943113547419822280337794709905723602558523144792779957804723041120667066280518360494053168797765166512028217468233301874089188357272612280718380267839294622401333520749982105686652062791476351371290516526754497573540112861076336357834792995287044521503135843655506123043354828736593887388683195972215472782260146094118565717414412894925370990924709283123755180908947634338850617408256576857766658101549455519266829446098196377427972031950058773377852277668641230487474894986759695688320767335105709873537797381115163874119435282605938273681312163227670643287734880652253892212018661433234863541528389143895773804434828917627259901043192482271612050228832068689305497444184088048913255335007526802247719326602175358707027750748659590262714241520843582144979669306912620109557151524603500)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36348613611995263976402144514282499,329669314529127008725411999445253887054,334986226591503298392206174830169166941,329669071219445975590504187168913101939,329669071219445975590522201567422583925,124843250391325987857669117904062220732938781046785909982202761357726096777939159917630617,5358087406120805716087221327003,19148842992262549350840910433326236,2814859607507293618933214021940750292456605,36429713539850698912568583945589920,26611551472501694385977413647635618,1030085803425866628615685379237,52093929536524157818026,138253991962742876746046859520825103532,19148843016445345784024781799429295,86177518768,37321971153000070040366024809944242,354245183993966258135752028319805183156,289791500535351403848500148974770361526,28559851264039846780347651235779768,7405832655303098032851550218666524904986062293192180733114,233962301555014424824607943530302182587,289791500574969112473386972039515608252,289791500535351403996074101564446774462,79197344959,180791640716103037802978328794078909633,329669314608361218967827416766899295427,269408099157023010857464874322448136472502234062623941,2765985240045132897769147393483157471630534,25962128096455789640779783964759240,334986226591504509679803576414528869577,334986226631124635565997741180838483148,186104251986539796595883853344057595086,186104251956814728543199351196382139599,36348583901434321181318742463747281,200727545634048443732645679314963469523,2700651024622628291532537856485110651983060,353584951521513355536728045205090014422,181245383063859461870383145730450198027520330601689,36997502145959059028320866741261530,25962752096817538850997489246409948,206045106109543777319787973784808133854,5137999143833702283256086995358354216000890213934418527752569702619956799245846961457227241166901409906529505,24015403000916416018380011912565986,3169205089899388377286107469028,10794834846150292915268020629002363708123714789,24014917728420868575359661779752166,2901971893925831704530549098773975979365607,360822198808996962708247454774921084052010596499843729699111785480441859122228365269834424732312776057367918466083289320118129899,354244615769565360657607717522465985773,5137999143833702283256086995358354216000890213934418527752570067995366131971576512378435420273685120908629230,24016086405474498940258565040116976,372203474579310141894088338353777874162,5137999143833702283256086995358354216000890213934418527752570067995366137953102493404511481336952000895620339,24014927634359181999515119844037881,25962752021862366931282223063635196,212690516020836410021160769758677701885,627197161112512485749034057050580348632921168693166324188546150878340593011853331714417869403444314477825,196739779833647096794409754901029819651,329668746621658105445370254809787536645,24015095995414188626730668753360136,353584951561122601090581810463697343754,297767842590622959166011719239675057419,25963197680277837977869680838186253,186104251956814728986137381747525162254,5137999143833702283256086995358354216000890213934418527752570067995366131306962514485977483785752793749493010,1043789683157657429067206933576336964485164116836304914848661633034996482800394217919109177160916113921299,350936555684355638941192705867319153941,329669314647975301553575556216891381014,36348613611995264102518327780742423,24015403004542750683297541253535001,337644682622688419878622027969315345690,24014927634359919941346655232824604,354245183993957794326849152608494523678,180789044280397931634582743388680099104,24502874167286566609022247913329954,289791906767859638938543304787067802916,329669314529122172874523561740882941223,24014917721167018437698118224188712,212690516020836410021178788556307436841,334986226631124637631780853866942960939,181245382982185712283525437601411127642498677511468,36348583891762914624417102766183728,37321971167507476194809173950993714,3049095516376232303599166139747339716334900,1611636444846032052761212015524481206031670,36997412994933269685059215350306103,334986226631124637632033121417578681657,329669314529091949433362871076364227898,351586159847331051444157930458828608827,289791500574969112473224703885473125693,2552298234244995926425208204563119328730124835899281620457067233888270632762483034868662576641004882541428446953465812286,42090488986285689104433864665975637737479292632550756579349051003862686191986094000673385153551872123587096843585,305742966938749651101484358611524523332,354245183993957793293813470082250151238,5137999143833702283256086995358354216000890213934418527752569702619956799246658297466335635488423497250739528,5890266689878445743144973707324003621114821196184487180597829625303606952781636826780344981602859104591779164,362235400544715411550911641877412189653,26527856809085047247562869910260624977382797142255581457154757307948722178589209142436424602953338058272151304378349378442751]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 34815869341455243837847605328207630588723829892727506605216714431546583134811444206561125460003146527983021708223671242631473110504208774871117071480418729880898977102936675433930710562117997365363461993347726851443684808093845214550239549714559874582748555700803146064039369052468236066554307371565252386158659220787433227784611174574516064157354791356323987538674518871115676526529986978459771582244251162076050572205261637018960388404856469157562999531464799625084685339403565620297096586097573737615437901384830961429878271290382684045576764703914532722348465837550507819282203165608709330460487630033990191224556779932161484135159917217496083978345543774867573989534845343014560445654379514196959754765169681313700956453561795470656652701565781253020458406692958104987050166000801233080097610292006783472748996353431824941494362090880855200523482147552207749179599789392747597451024366297994516935895552185278281665164834057109580142399570816236104826697937908314765879868612700557555554973978680185492065361632630542645943250697071730123413058278005948456078276686419961186934861814819010975552497357462267590123109317634850288159268370702063427690415823201229286202988565239600064474618232244841948908936604294854295183805137717991942235774892737181176812965624964646462875303908191716596333861978040434958191082357266431940177234897485453852424515559655872379851548397356155671139544379574833766796930901306457505985685550586410260898997291081337528360208122900789527399353900222065830120334327144996978823472457761836026896507997409254277956333847580941621828747038054509661542962053789337033000388764111844334973644255109875885551601511261533047258455736034093940295426454764452559419629602241077942754717214695165366448821841482229887447097733687416817253496770327216729095502961639422730779891733502983729339176204931363411229788418601419203612741321481126190806584468913443543145901556722385256723386408837878455599477713517435042864618170237736268783909108690831391814257142789576588118888941109860458812250302407205802484419516931993333741224214661146237647181029605964035149041695694038272996370245416201759244914396373346858386727388826926490580181622422244826301361118469086770226856096267432127108534903961731377171594199332174594477444353220634979365223027104919585972691425031572221414417609186794620568411375191349862422272717653348366799218588784495740952429793726313973010780728604042588049734693152683398879874637933492504157336873554227506583709873838399836872709881239354671878205157046518578103653556122891980039508942395199635240539197778133176980894495668004374847831403549148180253471119897160105057965738396782010748584642605509548591766166342045359429937909942832727766108939283816161728519474734704503554921404071666398338877984707764132558936189012363444499283448841132707805216214149047190665792949290656213921862934853345840912713627261639952131213127423629735653710979850373524384582301001759393098958136715286379525470268053645621924670950116477475219887512089884916316654148401727920206484110709724200516565758369336342500954879246582996200297287688706285758587236303860699871684748511057065569309328303832674375185954386050952641565560024)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [42090488986285689104433864665975637737479292632550756579349024064733622193082747335098077303180802494342606460525,65237724682109512515143164786841814393909382874496296800850318368936481651471957039633517831344529742266667996782,359053624936848659371366001,41468604950067456087670,233962301564917944991317048532981880440,2703702151933648721566110946937,40242836246227044608562604036068986,24015403004542750683273349849847419,562244016042429424292074296965250636287842693529361761026320450205338175819441644313281075509286207067775,2703962104782417766923493152385,5890266689878445897963189960646108334803668057429263077576769239030494614777881203078834577024349654256555654,674797388320658709017167376186232888726877502139025966080937603908307280305993486147081795153607724124994521599678092,25962752021862366931282220647487118,24014917728420573355390289171453585,627197161112512485749034057050580348632921168693166324188546017073869402477230822817245481404526623823525,196739779833645886687998519554443843264,42090488986285689104433864665975637737479292632550756579349053999575756530318033547116814116456243990934300235458,5137999143833702283256086995358354216000890213934418527752569702932178134354108528560824794129470181492233923,2931567749135250637747737106116,40891843652660117082052339804411591,627197161112512485749034057050580348632921168693166324188546017073869400854558821525566049027542749386441,206045106109574001498440136028421134034,233962301564954213651421278132237014741,6154882267792998118155891478051568291361669257871873087190,265862475865002155865823887885035116253,334986226591490000208712833665045632734,2700651025271695116663889076865795320354527,180786690887019922300471196623978010336,364510647805635218402685554790994403334725067544437932435101234709712573427942853753480013266860312634633032663406307,24015403025095965428340726094665445,36348613544294975410161736666748647,2901971893276794588750624522022908462208744,112497825749077833014131803464053098886557636612058702289573611,329669314529122176121204561909292472044,24015403025095670316473141196265198,24014927624687332720740317417150193,904041075565377933208449875214025093337189220350170867,116933333969600480352173641170382078465030152787700,957909102869360940312429130533429382574964507863979767,14274088619335996136739944808491782799710492410,329669071219445972048621238625622300412,40242806545342525758679089252144895,40242766921589419978316412020594433,181244044981035924937849545678570439377933604230918,265862475835275876673440246468148991752,289792231296310772607553017854593472265,24015403025097441221909818387502859,354244615838900884223001227105633670924,5659251084710401658222426548387474846082606403306563385266046645371307338340595461472866757342582965455321786049768822545,25962762000337853134059480454010671,351586728002387962581041538487933835057,124843250391354032689911925359978493635278882464918537651859595521161425957388894748120882,25962128094038380849515685307488051,108524213413721979672592350405842613943800015460156,81210061246281147559883114866015850946912279800396741923415962003460249339212146607404456163332429638,5568291553706675205537249463278092222907464475151272929217861698945576515326918438383666587339951993753183235331447691097,337648008937869462200861801966371215194,1236420307810151960827454028204948100839795119553351527206504755621049767514308742781292511777080742090591,36348613616838051020773140957501283,10147103149961805902541009318117174427277757046945928162101353990978155161854400331213711607399233852599801708,36348613616830967290882857672152942,359057019408000589192337266,1236420307810151960827454028204948100839795119553351527206504755621049767514308742781292511792476589234035,10128652132228098075870884986113953829751823902746909175059870025697479463959862108341967400556814664854509435,36997581374121425610610668426499964,81210061246281147134827951149932116865355119890888106235576883763458723489609476858673624243742283649,627197161112512485749034057050580348632921168693166324188546106276850195139310664497652503012566783596425,233962301564954213651421278147269629834,343610791803286033674377261040223229837,42090488986285689104433864665975637737479292632550756579349045017551979684607076262123141061244804181517198792591,36672854822355668758200520307480464,23059329904700641910780984190823566856069158801,359054658098656165780101013,43832941087319783905175,81210128004036600596036721114612194481385400954301516093306820258822643917300607343871152831718332326,1022715907205742492530025413870077712244234494335270174574205021042492185690375356782531942311,7283140247967277666434286821871759640904937922588190021556,82974762283669625758572214486487991857817916605367808351971983791362897830363470487364345159733996899919464601530,2941636919736170488195247740861,42269383501496202284133504157652929,8440637150859805965346448210320103013278445466677334568740996545089233588824523847585152702628927620406941654,44645740016807802410139345832291161618870415644130997246429995606158468010667185592622651776107800225922207029244,5449914955608352090329031864219685297180568331193317086063855503316614636984136568200415734894301767434082302,8440641630896536874519780660882339539211416983987561451772466461820042727629059088195417833861487347764402175]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4595231745378623688043641499131845873994823365231278343606261954004835540560847231644296415793647937002795969778671461726801893206334846729686700701791491799291318115095329026434436333206618540372754049736809097538851969384130984791064162940435577571713819743596612554966429055115802885547937819411685394550913767553114275162128708958486334999220240268612053315003554473509057861405601862677714840948574859088133315188293379691896860629176464178658385731229364108378828082516002561647025135504462626702556201167293738898067205359123459484955246004509784644314270619506231085623270748113650665992519095561428338033841708851764206002012957647736416456923817796243954454896252710453373419191378609537931223466944042886517802689920322942194684646729095705025289075165235571384440160007623409159838101764656349383003395437764390797337010874882607694862880901746809157850852689573782959337738306502308319234194194916006132302733833779208154721420904845441383588777644092497405877536383430085689951772432685993338100753642505413454926256245806370010893940949604720674522971873813753284467803655309538013514911136079354140278357469809543401178531546071483262674328464261042380662159275500895954506508845093436837178710320028710455406538363458097290976387233738768025000824663712307486332817528059682357581819110183967902031240300125523127832602638709934394601996377346763174289705058536222949406867143814583030491334884158954658940682655282658253699468800247205339598123098308816578941633592050052957913500786487237126018993174089548003645113311887688664569117517019975946243843199893306343824679659207759098861591116541828756340044041733829401925342135917032380982518823149401323144113838628245550487637990073866946063348842446868831709013573514102115504548409498871782237656796906807862175689772703580254815803749892720147588703893043594914908107934668583029118878627943629999181910331961132750193641758962441188105271355688781555506404080390398066772768044288556559288369637497413431360992448399779972451470350574171711189051942302458002143586932097353563458933400326583591330374206392533495337682470129568687741097215476604807814942576489997702209462112678779821649513406684574093816247656675499524125391813443896011738873659981868193136805193537523289329683027262112621278843305255570080492224581764516395812455243779552356664671377548700807500669719574450596646802428708213816753629204254433803678696884273560309752334975485876996243593692379663685654661643817783017208606468932281092396324782925942072890547662094017998367528776486768404625377000102658029497240286477736430999233366166741193126432552487406277000631978716792720097590175712481134059891127965784719868774540561419012319516742475738802706673266346652504902273690767267905021032618350604585333463135221203001444185658582426787596867627764761997477630366213663983261809375880367209711926933721543706539737069689900215021857389573840313092441120500081357587664746536801356863451773721666743918500010013308547432889455294715390269380117225590794882090211420488544868931426076683907321467022252831888902776403658468220652674325095039441300270339145973401849134344027787592493845568)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [877146333777121417525396601715293208506673229153810952042366376025,44867631694705819732042758803790006,303082807254484881893733984622384093372,27422946905149826026989546490665149,21905774902143333542426947486849214,23853123972658047252902510973786303,203386325559850936588295129537867520192,36672854840491326993900825301063873,4437086614293694133112160032962,24016086405474351366305971874011332,3169281252668745956693143197893,2931508511770089520916028692678,40242806535670677038394628600502471,4437082994599965161911707769032,36672854840491326993900826643241161,5159836853209985630387390552266,5137999143833702283256086995358354216000890213934418527752570067995366131971576512378435420273689521639495883,5137999143833702283256086995358354216000890213934418527752570067995366131971576512378435420237656323889666252,5137999143833702283256086995358354216000890213934418527752570067995366131971576512372390053269820229634070733,5137999143833702283256086995358354216000890213934418527752566414151960926251665225783478553352197697651710158,5137999143833702283256086995358354216000890213934418527752570067995366129977734518701061610917974530488113359,32453905642403350847595833983244496,5546266388730122256313482352849,5437269626206829298261298419922,5159816296010221388152397011155,22068687852418981315028874801879252,40891843652658051298917663467378901,2931508511032147689380639906006,24015403025097441167866622859057367,13247584645229733836846057142770467518093039832,5137999143833702283256086995358354216000890213934418527752568971869138133795036936347090063983522091274180825,627197161112512485749034057050580348632921168693166324188546150878340592281686585982957770170140287146202,35374988619123491063346348387080411,42090488986285689104433864665975637737479292632550756579349045017551979684607740876121033519181256085047338965212,1742442458415038590910637794005344580049117,44495928687211330371421576512572559000820931096733146049206693690150460623528180389829103181989784241761236916447,82372728066486658815572189475858506923762817107032806588115776122149530340932970481254397861862883110553657645280,14274088619335996136739946431877354068587583713,110356576607101798487359603907814437536325272082658,116932263533857536659232071598319016421005533419747,690804152687741395296704285753453409231375677602325880532654678343871692914907644884172908125810517054908940941367524,13731926382360396385415947527518626607452636124319827106022,330041766593454182076881127,43893452080509369971880380652951784,10794834846150292915268020629002363706244438249,110355506171332270396523925940045996997198638979306,44045386042591001025549294715449066120521073501499856864627228183926594927371555524476796779847305714720744602031908228012267,665273368609067826612177218863250033482304477613981189346657996450511101463610545641706263165405476526346,81210128004036599928244289412017826352820370483716891934979469334649683486990091496122804792427911444,135576197397,2901984522646476960621228546986305709513001,206045106198705684326987515821158078762,212690516010896621932307325074059073835,81210128004036599928244282175012249020558156510530328891985228505275641884454839030023804297857308979,43833805848825572038964,665273368609067826612177070637615123474227187088966254736821599005649582951012091138651394554428704004408,2766012489462455210824415181690031185729849,25962752096817538832985289760184656,44645740016807801942892193662292594284304061845165031303616044967359700871465278250101216604145726202898079128051,1022715907205742492530025413870077712244234494335270174574205021240581936560289687279914555892,60853795711129451473611305731096032414638840795745550133058545724709781180900810799686503184045469281258914132826374728115873612217988393938486251096376310015039999]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2157112044245019503441787826831152664039340831717954140195164046352242688340663975671126583747448470541745557333686698817063083651583954338832581898738721473590419976855195905325933804311064540504796983467034604766418105470161518932747600887668721914463435959447907784192777833773504716329975318731990415306853514045784849496289804784106790752956900789870019383615379618511988764438046728777849563362203904553108201678271032175885240679542865971805298870543798786061198158538512061276610482156831738716707143209530148075464820455536130135316518052332305018636207394332495801865642810357091485683148183761734106067773492358769387369956676015857002414152615579999390333285291429047427178358993569327141091914561651476120891867010051991206435497462713631796958401374989400920986848381234307758420897156403626893108608775055010023149271325559692141326570454501036778858805350480124126488546411316361351337286173458891893104235184661846937886080774367352224445640483906152227490587735003527628313476707494744624474341613120041089017438005627835667269669034611298756531356077631878840593824525774806899116829428482705779340015405495972620389977518800199913439429030048909228950700095296546955841396767118421670811133776403595721312728429332253680076795100113089616487178354867092344229986740350505287061967138657493304429861520228739275188695425738666366414586362026337756117511051148925199720013960349172352694656811353102403176315845078047158936699561084645834218720866259002224301235979906616028096889921036372109334562193981283851103946321631899015743822683279473899809484457092576640662568185813801221752832863110533702373572471032146018733553384538141400651400603276597411480489821755756526230728111846390963127201485548318478851300920825747572425988183459449300518736600812956037347805996214995067170999211226344745206460737076103250226500354234637660160748687953850570853155246474264197350507221742029304581408790427790060084724830843561584024052668405306953673317801178884119221972388862047542086778252474255450301854602888825568286919756146037144900614330545139232225750109113546834554310063057432661041639024119394388210069261335011409458821855907171722161989967034124111593367968659711597688700965596790258448167141565881330980336127474906761914388293852344264796257554799039416582391946140558511515914180133541553947481697361263839008374431305597059120951488685891761418888823021926593294552349385121974123828121629684416777782954350426593374121578397778470688380300393551619581774678590837632914075394266916031091700499811809686582819235069544528846580064939022358596007969125962455326141565344626496946858769617692137548977626550257996173576459362560454286467881098585752375165550560616103904230588072529639697313146644107827424445518766731052080072567047631711196347330331257233995184650709032960984730723692993373172952661861699129012403050973340554788609793018541015245494233067259223320069051558402041413030574035714274468981855876289568067296698874361084739547426515283868389863778662143844234247896966503262055960468)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3169280043742926342063968492223,2373971973440353332822661843203198518172353,9913345703617749014678255776131378464016723440423104982626759991133951886756912635233089299258056,388070205934956382462778059,8444846467282053767721595494411386518610900946222264124868646921399292398402242545583272994380502,344805285775652365143522219343672424345430365245855797898027450343571778336128648439889580831391892616318411906063063,25962752021863399894898354881600217,1137860329494364062626814307013467619645818356340880960291706034940834367766811827819031893158846238137053,8378088711831628349628610707771667328463222058165941408843639880194115051522740746951238002776798,656327397265896216415603380135432870991842053852973235616493399865609359290472050434092663331637580365805728269703904,8378088711831871138797689109138754942217123452642873924110943097517893840590923573257061936503521,10385623761770341198625959405951715,1022715907205742492530025413893117588359960306818806887428290515569551076186264104975680510692,8378088711831871109133201812023167187705737526080525270292788073112566639037799854248296431327973,344805285775652365143522219343672424345430365245855797898027450343571778380741027872692297145294157149052952037661421,8378088711831628349653941662922975183237015349397221736032150378704515222817651518760300352477934,8378088720287034009490360566625939110379359126626799378692047333326183715558348406620309199887087,8444846467282053767727023248594385715271380836144546370549268951930494299841592119833643922332400,8444846467282053767685409030921045155103041267285829277412676495350157794065697718054106175740657,1022715908238259683820492459417753990986406120876681134599201520886132645028574403991047346930,1030865047275737670795282820665753273978171922024248184060215843924457058981347847183834127091,8378088720287034009459601857291632058945085945473236805822914804284581642824088060560875922234100,8378088720287034009484932812442939913718879236704517133011425302794981814118998832369938271935221,8440637150859805965352416453407437745308510851054203948231997014350084083709969650022697442637631496889932535,1022715907205742492530025413886533963192631223659911468735968772387017610520736002729450773240,1022715907995366786742586819660764384289141809337559405485535272760867891528199316818020637433,8378088711831142608298617163621572389490678706490534367728143520792097209384147765141344478141178,8378088714319155113278324914283794747981698237769313005448605857680644035572568806667768104590075,7339757815184171048484447994172694236912859191022327160536053822246097723184472535946073987046156133875161852,895966530173918275603396806438496993782594157274850976111699691864080749049017724479048284520516878965501,1030351214704586528239271990653305827821831556445781516025384987607391449155880914210884781510039041055487,895966530173849007925827928094496763365729012412929476600778087168766526257411799831757376063132821199616,1030351214704517267026480086023129041535455897879656498919572086688469379660571139249532500487010701646593,1030351761584049911440402868220393619487749441261507538590412045481619261534768652061021441457409499437826,8440641630896536874519780721627795889821391632755284418932550555986089116793710881180605688213664216389884675,138898865870188539251362309375259918863732466485374356160854825848369502766432439918979117255156144901,8367245195147990177788638815319129713183997503752817223229083199191767030895081707024468209906957087364193030,895966530173849007925827928094496763365729011408495110244462179049667724260386686248492123540093067696903,1110983392521472665105955329493572407415734398207641595443644616691631280941404997571087867866639522437896,9101175951535904072547986059463323223729061700004733216633690747820066856241305145231464266315349580287417097,562244016342814848800709640902773645259113856677119506326245902405515372349112260364318383932900674476810,68544472638654796460544957693530970370991610835308628692965692610117329398380602525586146549017015839712472046347,40888035183905486491754450600419571290018889135850456399578870373044541575445834459570765532960489961617279261452,122767891774913826308966873482094122588515299011954978002861530558444216642364079148994585885617003277,8440637150859805965352416392699034863254477384821019359997031181774870363330609610903559638296872584227166990,9101175951535904072545002120044864503876129406515852291593088010915282769936662361370105309333274380034218767,1110983392521472665105105285873241247772164515356555051370935415247617686559115586436371646689832190712592,82372728066486658815572183507433227682330537222143162203461340117645969948018947218929430062246359433303996603153,7339757815184738513744519397299690382902062155008195690585943485609116629520111038372272717859746687460940562,360819802460905480401299822308958749659308634124286827435026253282726665816697215352490664120730648763663492764177280477903821588,10073608165444336290323053985287926571929637755188219061955717052243415657378764228016887634784134286012422943,9101164752265113467278079045795427476601695389364487376009604741740059626286281888709270093628039652882619168,24015403004543193477223899436587811,343610791872621557239770770623390915364,116933333969616434252208668891460359412122296523566,7847263242607742227210763747446380634049648053007063194429,1644360053834293268934271925358578165553982,343610791872621556206735088097146542912,850780496270947030184113091622970377538553910440664842034571483970,9101175951535904072545002119815130283516571930260132330252629430764209201655401090067190508449142214012017476,233962301564954213651421284744609405765,110464539690253933991034224379553576044001492610821072406942775923680050124262367311945733806829443910,21905774902142890748511584419683143,107066489577455947733575308234805715739897082639289666769099592,334986226591506929302600382357087984457,334986226591489999765774803113902611274,8367245195147990177787643440093474877429490471252161024128285054656500795146681921702835094765132953837214539,204715715834702798374653448307358866252,1530005232583052626827539876662878144666447,24015403003334267657609265698478943,15386804334025193682909956871610232861042091733223436874011969625250975167554421064825156661255056,135617923025267026345045330227409884367491141277104864323715673961197031360851971489579134896755022739,29207858387111308275094699200650132,126048701104341349358211269491340146756841515451480077775105634455594921219342154357485381044318346174,1032590959446764333942466719673058482232044049073967475927623202491051037278345954223725893269329782348799]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 495709933812231999653343127938811003487084217733661565939382545927210107682147321092737507895099886263099889916807730499372889683593580390385100094750625516623244483900149142530815854429551234883901367607052434780674867912459523473340727962355817363336000895986815019378206353768576918066537121014009720505077437901613980348408432384920328004148602613286923241010723112389798037158615742427909756295180395904015276748091362173652250380854602952791719650589321168269911318516148604673774659137935199112284405424580187904480551079090429999400365090700164479689027975328560111016631617344892417939532504028136321869695718309643059893347997012388817726899401845793510397441898617407548165713567989013456205182040825977953491914794285653451400687911533525151404465932424100416645549543855358665410572734001404948405437985295129153476588314366449164492853181978925137667070128998096591348868077173007807062118183663091587194475570218815191051514534559899448369430299738653880369150994703781406426620359076241528469103134094557162360547852527557216782061221394349684022091778903381774167470698923700764028218714904241087912653385508241846272968202031566739086240404643839651889656535195632239242178697821586063699042466982818418451776434853041215362401128837441259602959060910090365579760822013172638179448528215296377624274476715339308801841090898076469051909038812334421994070173357160883543399760277613886741849376618264768265444067862605572416053533410733956470447716974464564476547901644347063882157685719974618425024820235701195561893995303499309731848086914313574973947164687808764204185155492033231448502619939295560270956421582463538202400799337793282155465585394284905654242260190697792359576703778280904086312704361962405161547511916424670583045812196211508411448380163900952994838555428327432664277299167640621858922078121503735266130268785814735673706396716337220272014790841618143971180895070031532243405926335422991915122296014509451947323303364307686283648555030840046700122775917527921332470116079620551312841625250983566485535436718143169219193230611953499145539767591308845007190746868411741039908844332555731147965447685230161906827300250199184385244106115400166563288480654467147568574784477690020259024801449544914665054912214761061481181960907245398286434845439353511344697544503293379340806845987975678574843628238190603787094399694765109867954499101798116621106759325839232869283946874763352430297418894147622409643580409825845486433592272180220459001286900242397372945084189861954478414201984564052505586009353211926812254023728067224683279938278753528787416204468293510102750345653145728868678836985928851488142152012732050281728813522822812569083151814140081755885191307112589816765975174583650798209832526802621230027786214323793359810976576432425211663389943541032409302549028216687607134761183620615916915681043254798857961946154687137722492853026168461444982646345527551247476169444392041972763078201872676241037013748961881408797951496799875029535153287931796071330045200812089553479607999541576374856986588121300763598875608530029280296307051434323340117936427076776454940106679866816664707846097653365947892872)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2923790510432951489693832591331900789169178,2814900152450046574232880324222248418614300,40891873363220765341770689896258590,25962742118342052648240021454494752,42090488986285689104433864665975637737479292632550756579349053997018039445675270481819922557237492242674624863268,311559843047457976816199971527731137755156686251948657467280643884039754890839459977429148864989457116876718058085413,4605902981880339241381382046492134324414533133908827109518752061429296069164007067259811882266958914050432039,562244016509688835982334334979150964538596832317534533518573916604909332680618088383327137357335502101544,566724053073724019646544065554528634583138968821156580630038494883589701288009577315364390468602936007722,4642603442779947168944489410189029933482822642523929371321170429487030959252260540864183126513360848768048171,4605902981880339241381381985783731442360499667675642521283786228854082348784647028140674077926200001387666476,196739779833645886687998519554444139565,135891329365856447976211330840941387665847524149292319854891422886651370365963130946435256571060657199,20445897042735962354718315838479409,5538024655782653654452267035673758152809667803503344757942825648540816711895659800223404911124631814647976212673991908402,9119512741192466508903858680520975469244295402621832779843495365894018380086954015202531499126279201974492215,40288013329350044785720,1137860329494364062626814358881991218083308176663455705941226133245061795687382299150121692078495567551550,190364379786527528689797573576860951731489330011200,25151990502771689855203334876339268,5137999143833702283256086995358354216000890213934418527752568971869138133794387859614810883061420378959223880,573443287300314469283550188033505209898244485175599495872927490403665730446109456665265026970077414661194,42269215117471162128203851665415243,20446451664059604868956127637314641,289791500822561956476607513468725763154,5890266689878445739064436249017438732582163530381614736338498842251088837711212596013205940432825991915740261,42090488986285689104433864665975637737479292632550756579349045017551979592043625346033861441606104875923583114345,555406625929409567760572181243700776639597,1210124213193098339449794158880707466720295580405824481326010193506657360506756412925003537520,47371563053654512606321,153115928823525153861188419749136624704945413914389513776820909395806307382921382262254589170577153139,309096916863266275730520177395483700720263854527876135642028358762128070893212192014598318275795180385600426249133172,388068877769407265973050492,388071239078751689385286784,5137999143833702283256086995358354216000890213934418527752570068307587467079919129887448034083459679903652995,26123742508572972948613,9101169232301677539128390829680144893905150579997751671713155762152157840440235298350520663398327556962884744,5137999143833702283256086995358354216000890213934418527752570068307587467079675740972204214038372316109446282,344805285775652365143522219343672424345430365245855797898027450364524597496370770018615085428793440473260815240240276,44375914026986125325025252369465451640435275842981997474269552582969917681508842728174674137880240344258875110093451419557013,9101169232301677539132370447673574014913017453593914022422593620695085966869281249683528944902131974393666712,25963197755236404044468907309571226,1110983392521472665105591079076280083214936999100112185648649165409309004781170282744261823313163545844891,186768216868048416360783676347496111260,1110982025422987483798593633519044796411557882672361842391113237924003994882681258256542928305779671932061,895966530173918275603396806438496993782604031306629269704268529798274895149072734477507338522736724122783,886037200932087470627067274175925021106451420717096097,76360514103032466645322591770552621562808510447307485630928014401899784579629708936161147520755167433127698209954,84326678794890307043054722382013355619064413769815170561601700358288976115722673768165610691899793123775271247011,4549891071638355204385110300131858758770990244,110356576607101797107680383093341082296983585299622,2060145019929749903983484869800,234620424716309014562779574406723247273,4549891071638355204385111628441567045143862442,44045386042591001025549294715449066120521073501499856864735082782145106648011397749785226428908887449021324463300541516192939,132938378182530959275584872833445010605,122074745653668823447218987984877507361229384895661580660172217180040102250581209541444312868277680142118467516130962608248430250280691539119,204715715834671364975213941032007900337,980554908393378670689491459252,13470592097883467783105317977890454580750654645,48253064723484227494415861751950858097313083640886187920084985506318555835011887345052889135086419495799283096760,3179240392720226253803887205564,135891329365856446519113310892712853619526037976237120433512130916288235914876506006561501420661611711,194755084605172463030075587484423256098856353045700,44045386042591001025549294715449066120521073501499856864627228183926594948327296795958333022550128022908141206549214122843333,196734181541972067974628985725641661638,1708164923426277182611028942464638625262783373152303618554168780664679229416015828795924492214896761186314231786642040513583497977054,24015393153007870083274670648597728,353595012795028115630153512276848647398,14318020388172696730525442357800960131483147499,82522998091324925072409741979211334915394406434461531049255979919413540076315475183526342459456427396581709421804,334986226631124637632339300220736904429,1110982025422987483798593633535328058960555472653801512157959974965870086476286962574591651056892455787758,233962301564954213651403263748223278319,1742442458415266419026415990804232861687024,40242806535669791162333526314458353,35339273541604490807566324430217932508003237424806448085807211201796611318,5538208121675077818082032164560226701570622101696406953662725034122589057361657233233220889515647797010067102909010648315,212686783750385253642010752775200611582,3169243775968500065764688534784,25962742157029449853411226125114625,233962301564954213651403263748224851202,3169243775968500050368572726533,233962301555014424677034017337763699974,25513157709174282682218376104739414928141933905928956340706575,36348613544294680118145767288315152,25962742157029449979536206826609938,233962301564917944548541147577282632979,25962752060549764190503218990456085,290370052970161854091564477485846026588871671232437527,1022715907205742492530025413870077712244234494335270174574205021319795591374170617591898414360,37731557200679419186631064168233818575993114703126944528685761450838426311460704362366836735860917645037241736474,4549891071639085450359005602841166739734109467,25962742157029449853411226125376796,1017796326450663813898155357799849828476367701811502367,5137999143833702283256086995358354216000890213934418527752566414152053496348072286586085942561517581440752931,37731557227563739065347389876095728650984611655945916122260168503438080971751491634094065614422727780849695169828,76562153456117246795536383917307171463979634850240029808172132113873314836341633849721004775125916970,37881900677959629570013714008526818795957313873693872890044117770425914346664990757267537202813658781721729015108,8411471669845789191922927993456481528960393291273655551841050535821230737690132072010807150484880,2933674095090336599629335836043008850926579309923713301093759910010874258400730772987405276719673917019907561966559902477784786771348,14274088619337862504664399796668290998189956504,289791500535351403258168309819045748129,24015403000916268444427422236155298,38483145931620336099585254865223819172073627519284585370116809596058604266463392064174123076567670654784399056298,12721069723931487244294312486327007013029635445604306971127583703791899335609708529560220260194671020490817542664862141946407943537794494,68906775919378200126255686094003671613039121634346913971643811452227213654382054587606895917764025810,68906775919378200126374257193382683397152858322995810389285559916524829591958459153630998962515320278,233962301564954213651421275933482196439,233962302485982816232872464770445123032,564484308331570661360340005375571131099296417379012923632919429793578533566114136685770135285519601475056,7339757815184171072928382386950117485492052061458391943122634170774877997141087733747648361646307330396102135,8411471669845789191922927993456504566827738373067954258221079511605307989640887591517237429771771,1372184007564893585562168417822567085121023]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5367099319912306666082237088649073542171963631840907801305823018785056682424650134456772116067927681328034712382771340190839806179998575736046795820385109111166766043641893774036285709625371059349723919861062912355589092445909304350147114080465046823367192724338938597270942870085050601234787223638257924064597791290275590670248518286778654142827764516503565409684777723573166756697003660862334036138556152598815522173539271742732784344322595724054898910434857637879873153025097678058732331470379830876918643208215023081923257259215202645373256172531520924663364155681587677371072215956728291270845136391221529169335484482359112422900686851610015349391689809494320520346241493424351711870541383582555023261735428450374093973280241315693336939831730330791016824421982638508453304056059907235828842794914685132500972087668790525284486887289160564840275441305408591961513527036602297420069455187281803435782986173138435344556143939769047341264112490432691869426000488346288521417412908287539847762058754951389615966387528897033443526982825574554389723686477460169743215852474769487797886439644692027208565213442005583855552966554077063389978318043891971825587638884522899665727480386999582983780926082801360944308884650259713510803561797562201025654956391264812196128738176614189629138741729114724322461060763489933510069883912917414613644093355112299014337450422888693100403849137445507035760167174118053251663121970518182135358466064648296496820983590377401662129092897590184296365927389681689737953782872974443328580274250888513170226443413108189942900611000174505393690963491213105341892077283016421802143944092412868494185478925132621792791284775973195837496152604976166150797778695332346840700752567253358267997593289579578808264777234613647122075555464328490210900206512286758611531277621249562332268538387648943325381667064988785432229198512104125997178015606130377181036508664563567235101913768817501094588268121009097463794199336655281693039435768072447002977952816111378335183350789367413141282770837559159117659754391555815960557003294756924167100061011281261719889749395184433277466973808470265775742453672742396620088635902322157444761606998786357904709313249357641980299087921889692035033558506344310988096022586444065276436203152469077775833598170560848953537571508415576181712742939555995844199660816631336293174163436524301274851556940905481530810230923051704105572634914300345408280907034188083319451282771019190658668087462206083590069124368270182221854765247603150046325268148576487862739892638688188782676780016249564091723543962005419113563657926241766826330844578474636505880679619122651688772756341887785570705239097915976180868588964734080553200373073459494437382669475709246267371270512917637778503057312351498658183666863066559844816476632285084716198060213537036959847673162463140679351738971655549545028368025487976452138925885465478059930120273532617929022502265760539759937619344635678743228409767819262913706156429334763782201202126792410843350319654702536585875530256402436672099810314514599521746419771441036045102242977311064608728646386319336234909063195008614162817288278034778698773734830827910374584217883840178647147545179842208046199957363034795708152013588596994922558560011116082888624038841547105282521426197314929822237211399124665957545383748203985542794491693244968606486433666357578770702076547947180631016724031831325840130405428915960)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8411471669845971695088714112400289236792634777402492672153663205476017611893155026143420956647116,5659434550301753620016258956368931556048917116263002457851130825059616984884097622096478716788826594577983496570565402318,329668746621658106478640128922217881296,74556741650555809523954254215027011235749768170215512917671876716735354940985384151276585290075604355148012429009,575683032042492274988748642662730759503284263188953734214299088267393032067811314656900258871581612285650,2674044787859239593324167929555,24989711405599531839307121832533717,4398203420533721177819583195756746249845509694448513543121473648681540760194246597943145969936632004261354473357641359062,5648980705232122585579987589126593660377164719143359039042333251827866685431458657694633944234749358074408051903337438935,46360584885947610384158121839306755090478644003200626375826162333822600430561706646782384202566904613150860337978496830775003,42090488986285689104433864665975637737479292632550756579349053999575756530318697512037970668434368983261352402652,627197161112512485749034057050580348632921168693166324188545704852534292755330221711405280475458689933023,334985983202591685039833437221043314400,334986226631124635565997719190605930209,4605902979419581843800672640739327784274072138435166902790041803265123725782190243567075013218072263479369442,562244016042429424292074296965249973666268571586324084815796000117186126498397084087642134421957769273059,4605902979419581843800672640739327784274072138435166902790041803265123730434650527708817816335801236766957284,562244016042429424292074296965249973666268571586324084813237524812636509349066381458555322401190232301285,562244016042429424292074296965249973666268571586324084813237524812643155489025494161145275035807519973094,4605902979419581843800672640739327784274072138435166902790041803265216287903148150501752692672676556697607911,562244016042429424292074296965249973666268571586324084813237524812648472563347146070952705570496005119721,562244016042429424292074296965249973666268571586324084815796000117186127228643062817762534337938087583466,562244016042429424292074296965249973666268571586324084815796000117186126417346681090137904641038117609195,4605902979419581843800672640739327784274072138435166902790041803265118284587551796908485201236673166504468204,562244016042429424292074296965249973666268571586324084815796000117186126417267445671412103218885036187373,4605902979419581843800672640739327784274072138435166902790041803265118280599705510656782482931618462591721198,562244016042429424292074296965249973666268571586324084813237524812636509349046569580157280390233800679152,4605902979419581843800672640739327784274072138435166902790041803265118281264319508549240419383521992463458033,4605902979419581843800672640739327784274072138435166902811000832959988747610417213848043676813301559127547634,562244016042429424292074296965249973666268571586324084815796000117186126255008168842198739827309710253811,4605902979419581843800672640739327784274072138435166902811000832959988759574118213019604714602733520214400756,42090488986286511025623292967105658858356505348575527249977465210690591744608357702138682988788839892917227200245,4605902979419581843800672640739327784274072138435166902811000832959988759574929509403750781419706803697065718,4605902979419581843800672640739327784274072138435166902790041803265123725117576245672197896925337370614669047,371894165035680302780381283818236739238210243899638763989728403991080437877198175786136827383197034050254848022126328,3046556999972293040376883477038995367839418318025840754603855085494930947090007494157639673348197969616304579553676861177,4605902979419581843800672640739327784274072138435166902811000832959988747610417213848043676813301561543466746,4605902979419581843800672640739327784274072138435166902811000832959988748275112341378916219946900877467557628,5871918700950625499147993566270307818412872640842386000853043224830639748913749672489064974882098535351820029,4605902979419581843800672640739327784274072138435166902811000832959988759573955973554652570953663199102213886,4605902979419581843800672640739327784274072138435166902811000832959988756915662251165170352792467459092356863,37731557207405214464415110272936573208773198958060887267803204888207302200712597264506814854471412713811481829120,48102757998187524089020363294886361648438252673780826118988130097812600823101437317030426319158523282917202960129,4605902979419581843800672640739327784274072138435166902811000832959988746281270347701542410591190287852347138,4605902979419581843800672640739327784274072138435166902811000832959988746281189218063127803909494498847203075,4605902979419581843800672640739327784274072138435166902811000832959988759574118232831481784317054777112502020,9101164752265113491728479672918759356120009661472066739608407282874663806226759593081096683479206753883758341,562244016042429424292074296965249973666268571586324084813237524812648473374643527798577533445573473050375,68633302739554374296911584746617290199906214269396163696548650189722355339010965066809083351588249353,4605902979419581843800672640739327784274072138435166902811000832959988759573955983458172885236705398295207690,5871918700950625499147993566270307818412872640842386000853043224830639748913749672489064974882098532935900939,4605902979419581843800672640739327784274072138435166902811003026059883964502323890311869911391388391943806732,1137858962329064093338691787813932235998266510935408221433646926651319654519627548075780896869342446198544,68633302796597848900695594658210515574271786456166883870303821986410290146132322869407202499532791571,4642603442780414428336283826418992425425597898400805649660180489810913805209459646896999216384631039269642005,70273807622367582579047785535641690858438908633313472273262688508557130893387757398391311177850396438,4642603442779947168944489349480627051428789176290744783086204596911817238872900501745045322172601936105283351,206045106109543777319896060175864536875,40242836246231324739578647055736689,68633302739554373082528600703766041172294132577210199428586073552077247818655658431146035287437713277,562244016042429444187492931274606332826894506313714076395539167234933079050684593058854602097549383933822,8378088718297923300189507118594049369727473232161621499310065526506430288434719500052086934052735,44047383253947467915253450492157224792009870053198942014324216424296267495386361489204778795454697406814537606861354392723331,76360422354124746244384174545164937350691742165862847252953627493790131471281637320038686227486070089378336710532,68633302812889163296563517006193332690560122420728819837985498355387086151604440988331717144487239557,4605902979419581843800672640739327784274072138435166902811000832959988748275680248847818466592648621241507726,334954784226560478518836255961493654012729194077447407845747811065487319605467772744374648867398955465254161696792470,7339757815184738525990606770654276659336073295513151771855967253125534556993904849033751678184693078840942487,40888035183906308412943878901549518312100731698907154278045387092954995069026827727584796004321161555814742335384,7339757815184271266595828840061019163624032421255265745805171142638678191751214511658461642150769101316923289,37731557207405214464415110272936669551410278491111168187317144365192823053930632882059247654811235877880716173210,1747805223165612392653747998189517231202203,2743949592383983440026306608836556013672277557882449165072366068248472122207991994323911290123101004193327679003670192028,492562809012138395369120599466440903642048534634633419506823621722061899755149820640331041907800733646555682378456989,4035074531427437734863835950829083882635661597536610146105608547455003366931129630776877189211669351763342214595984072606,492562809012138395369120599466440903642048534855543222497455964199563421378188674380113803306098184556718664760532895,2743949592383983440026306608836556013672277557882449165072366068248472121477151820229171161346892052348305868711344054176,4035074531427437734863836985455959016237458284734331578411292495491913263984365881873697421115526493494080206229278400417,60127296021989550215928585923387091565159494469450921887256364299229219319421017947105955113936140362925108993954,5890266689878445739064436249017438732582163530381614736338499207314276835328599529425401505657777551495503779,25962742157029449907472015451135908,297767842154862019380240144239126159269,2743949592383983440026306608836556013672277557882449165072366068371077757999440782915710744635891011547285159204245053350,5659067618818032590077129468351111531514218193964917597500360108145753974885644521974658833770819713281896841926833971111,627197161112512485749034057050580348632921168693166324188546017073869401097947736769386094114908959514536,216637298288249470496904303639918003397835649811489842958753990058348381155939629670415638084415345275632542517919946027879735209,371662855641188249934315942519831401214822749312953719199322424564968397728935799683092098651276439696769484053568294831123439530,44045386042591001025549294715449066120521073501499856864735086074962100170953626352086340924687098436675127937615300084735915,2332246036804215900374415359562191453559487294068923375087175944216492,358114513560832104446940409673218853872873450918422033824921864014999299121182955686939120693319569948719184810371066450122219437,5467049107285401552826802380718,5376634038402276963073942952167751712883246534022333701736705376558449881875285195475868514229813124942614760618566197167,334985983202585639082263545993420873648,337644682622688423273093164504631353274,492562809012138395369120599466440903642048534634619939533490046402164566247606310824994223335589463360315130573332412,1005714022540573644914588376977118032911687474993156675563365851647148055545223410120750099877102438424509,40891873363220765341768491141439422,9321351818670950880618654759710683861519127153372516364566288407736847706958892807638056405475350792686903231,122767825017158375762235760631619568554206396512235850225250157776782244804571505022183109491851108291,8238809272652379299140307984196550925612543795143939486215093056693436871026470453040397271993501713803878396,46278921477354077882765716357830295635685709051591253963040574937887537673812201201047576497206031281906731199691227136106495]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 44973875182667524630987337681890171801625625378461780119107249178678396105883479092147847906658037680302583622050757143635049017840307201817608314180948709114233904001582852072874328029441738709984855036512768534874948110411684046904393101990972555548030538916747594257027036658548571237837975434252893562518836846824631415194288516683259691865180199537294579775459872440965692780748278990511604566733032420566634651118311324612702836832456593706350836551318623776510266289904655881425085087204066612292967161679626408055058488495655149981200955604817469058639756299691722180224448605707348630682805348950462622069825417758430353850678832266320869271130815647563331829498215052027101333632516464997419516919101966969751535043784524434851630616842363325971530340621953294804908985307442666245358041477791485013132499767781000099160057500510300269118977853824777848302312628363280399193232569693588012542633956148385492507633310227349441258231743421598182064437473658883264016030453574554852951747310046037545653851432701209505534332268666372313914727196101273792009730839009572382372594137777385926490184414438756060027953849163086457288334001904852236735025589072000926839481147632455733803681417019815944368031970410731381105166419420893648186440045394106343260347817674204314247141963065118266739400585796154400763987857499318975003027095657894445173508819201027489946040177959866174947825207994680670491241529417464704182714332208048439582963287877087025367633543600784762350884667785443800693667705205204970395822361909474295387172648583317454251298992755588850103315425443361674037341471235101369739105187521138682536046725457266956307121684513701280976309893141117478491713654144072628456733947953955788970745832073758076714332617823653486506506223084229386746336100578982749850736156724207282198524466542621237529051414675253176147816126262182082494105960672306352401746011965171576603128080380442811307418447630243694863283872939896429618274117706360747667449845307358141220751477283606812802355557183447380220322727714194976394544476023275408762031065736800185718227812539108941367806142504276176553228933566326957221061704643432215991980684776861788778305578641832386393059613070323303767626698877118441655470694470108605808337550067465125309232411733613006279347777314224025483413376818179177750198156191059266411414047017960185758996937796620646906447550819288342954930924886661641808358077946267628158192498750565703001243347542641738124963400105842361981026151043641001495773379411491466528681602738621301108577131282707024235695798072204385484752682934183763889477119110235421847570710845127747458922005655321300566394415478302573448778758622948544553688110335013153698219117500551689910485700693703068165131458318170007209496413903267388587396083370821206781774443131476366030315696226456717190957955823232391248603379012041040090817302886097255634518499147581159249053444329748956349179395167090460020264419104865923439508756560071463328680527487547188293505313022685645582172586597474453824771242458365481118309874377165643440688912620170216069709314965283371076231296775920287553625373348953400232914507503447020269569800474745110355060775031867090035242298893945917980318037820297705483671626906814225559436912506562964050597197012125429207966595818109695552)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [38841738977255227255939488315936900202610950221547897847071292709759055905294451287995113981046085663404737518806667804909594,4605902979419581843800672640739327784274072138435166902811000832959988759574118292252603670015292578839240731,627197161112512485749034057050580348632921168693166324188545704852532298913336544338038682651433512312896,4605902979419581843800672640739327784274072138435166902811000832959988759574199441698058905263072763546017865,37731557207405214464415110272936573208773198958060887267656022452348294975021276026518026151211481775711178563669,343611360027686931152521571837562429608,9321351818670950880618654334803738543119210545289984048205419762428616617433579506493768772725583486126235817,336456419487353290936850682190575868416840430624820676089321097948798177451998955663761884193667908619639328169550981217365631202,70273807622374545286712462699840801940332882724037012966280380187316008385475958891043463032301789411,41070634183035334186294284310206477107437669606902376539529799426749805089972807538659502295641270118823885634566761289457894,5659067618817977510274156425453441698355776864177377340031722065843711783907549823550870879831599896578080702982315417832,5890266689878546071240880133432724513939245160755732249842941377382651918077615768823709343629234011648401650,48253064723486416547640469805743656652139174578608971712896399524733661580976379211863703840326551184317907837220,1307901940057131393372199801076724841615775647514577858818384371246870520544840091333103296809,48253064723485049415605290053080879229950872172283645392583451579680002560895874593452036950394870007897836855608,388068582621497687231537465,42269215117471162128214846781694266,5890266689878445739064436249017438732582163530381614736338499207314276846627848908839294365460120852578279744,43893620448823244052956347889721666,38483127579145903187666546136301957680010734440880981348032331638867047612732729319290137689788854317425134510403,4697647409563708885213201554070850617156030144481055978181540197472275365267479131245057004942265532350046532,315253781128363238913364354098719321287698326434177068365725905066143000381565832007985832817442187144916441751462213,38483127579145903187666547131191264111112234885510410380026951703109650062309681640374568027325211378142536638790,4642603442780414428336282612124952991254728553114460749882925583516391575788643803183780230797625548559458631,4697647409563708885213201129045334199377101752284786973171775134522295811444549892524364806168395181038084424,38483127579145903187666543649503650422431361563571041060163426239088567984833004036852895810578346978020268548425,38483164279609263552910184639284749510369926279175568601959980124657004454111228951700807960078414270231415464266,38483164279609263552910184639648999927662250479972967709489389919652455736433505111935522786904458823707392057675,38483127579145903187666543649503643011737650375334533951620385683062465375553985435856797285292970471579971592524,4697647409563708885213201007635939128980223056325526339742399495474477649704430810384614482863383796009509197,4642603442779947168934541488273897688563205895285041357477594861054832661816387292348347450611017517520494926,38483127579145903187666546136241241866434969219178241054901056117008369789733331358254920026699137052072174788943,311559843047482613734857336082658828491712278182329423313904810913841409872613650831003334989775098438436187160027472,38483164279609263552910184639224041107487872245709335417371745158824429240390849591661688822274073511318752698705,4642603442780414428336282612117542297543540316607352206842369557413782296770042807085254945421119108262502738,315253781128363238913364345944109545965411287727053942182885247426042829958857625717996123007277890477922096836092243,9321340619400160312022358452687035910426825746160120377885255389062160813540550605733798309827940881495335345,960890200833932440919113173768178728362338214308061635,5890266689878546071250330064170804111594786750410095102167417963525984262994670614953827805300595368669585872,24214367868053939177124389781121968914098562226029573923086673391840763646053386538293555081908174327538477024336100373137105167216386513,395289106214816402571465940681570940900938772370840308529060944987320478647565278129162904150916172662203784471093753,395289857785161269329150806611998069261044505124425955880458579988803913449131137799351294503947736149709759587656191]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1422275297116240001129721835090059522291214816696908647231145372814417904244484788883674953595643483892951352937296979764985996897648148589923951448297478532226405074773538812657213483317883989797037090676275761850990851630586473992256830709985131625122931602503681966034110477268416924729606195291714870151524608157223730044486983191765522199049058994707963087071824636861313982716196077951447344943661447201963422167297713724933556498205915806369672178663088354911888039938888260216432395403408874213371337166787805847142256347585391537540252772103573992039827041743321810857457722629376822740073470471937410763745674053232571144047349069299734598999212349469437007657167418649332882223539518281840954213728902709473062851841039797679011753863700536811805752336730789251887510893231560817563382240475774511360047123093489571302013371330281404731317134670482214217044661835822863681012955680122139999436770236266190449335905192070906922770970449379996407278621851085570819038433086906686854385511887093467690538090177142045814227986852989891559471933853850650921808301124169172490059153113437671776247732331213312979227583791844208601724248096063554739535647078743125333941221679960658153773698071847581820803652455614060766154862920220153362467169821059748264774940832690730795505024858593338170200151933829551557535778711688645631152719463330064117151525539789104641641352400121517473239919555299563142218775744639384976883556957235757386556183170641140715249626149902104474532785357099998346830986407758982022240245009464101121654701518177033969791207235764305439714399279279648155450101336618668836630944606289361616340991034300066242906600516542795867944875595867912875458427152033460319639674596163702756857516455826211753975133059314841575224321480425327428565611578691072498645374274788647385148950309503254038630015854018745604605748756197370935537026513630572070056579906514102263503581882176847615629227014089509915211485824378982183573355799877836425404586433966763280384547449023844510714779975409878892553406349188862202713189946661448923238712359800687206353578705590303455522376410057979748209336843284060610865382372938522756494077400963359934740400207645597061311042457548748037871333600198075937924841554306716461498442988737604728101018730904901181753820648247269644758607079249913878995883985133019708940566561054594050666496573389622854793754830815074558081821765855513591656355363003925415454399921512666354514689612755200493278854877557645385798592513278216868889988120415836103298311038953901092213396827220086602484656569272613127844022412744582816101898004755732582872379066590638532133598472848366705295199970562250904633685989546294882401688228975409256180918789423044935933613111842280022446398917180854312743389480805367910925766896247282734440394190238577977915331725133016311017570797372877301360096250892455221162034931368504901259884208010836374722373511320033840192503838618536302688232922608289719542636)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [74556741650555809523954254215451844074131056204458524364557832025119637079284723454616744324854589058051603538482,10128652132228665484109366193687544953640112007204989197863238087329911095392299464087264609837046190798119598,10714332692948202877670846889364337610348675590568258939752817438909348253750408119136926956626809,4605902979419581843800672640739327784274072138435166902790041803265123730434650527708816488008076352056042362,5137999143833702283256086995358354216000890213934418527752570067995366143270825812559328734241538423348372359,76360514098552429914413420923078855086028796366180369030782027304771150996104663801687061609012966717511644062600,74556741650555809523954254215451970055924146404479145209789521477563381437028039671550419254705989667536651789197,75759195452933551312682073518594241785671182917585651052951727907614183503054694966956930070629139226609953383310,4605902983247370944357335132566792287342182848114631194600613705495028200667196058540547055760479048310039469,44375914026986125325025252369465451640435275842981997474269547645050125859371584732438284911025849433794085966006196321231826,4642603442779947168934541852502071139067598659054947821134642068743068955760374226278397368408393232169411549,736944653479237139647695303308904719537113053192343813169665865900621673987361896389757362608225141236716,397742645509565734193308662,6037050601301910647993919924706547462447841405542389607427007770881990909981524839197385733135029858182734841,405139908414083992728451792788997377854100511510168391755900903889826625346229226499713821880955124495401586033533951]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 90587675684248153392840732580569022731354706778711420181730713279873511609652599418607630663324265349339056315567781440382061702267229058277632432844990228704096661171620380231313077424550255497065777864014988544346645598064870569331788058438361429619270815531895388481380155366335780463028745010912537026950465273346497779735646133406158284549872619131334693993935318551874753613369309551055058372261076557184876047911656198974423513769116402262382725309267095713750527772486435494400884219897509552408567230542782036341070373059767447876464805771347000064851727632801012996293086874634751980466158486663713763067734562145866818410248289413053652226216786428746457459327537587858874047697884255249341450920850618976334857505108819172533470111004456633671603032552218373752966696629843590604511473474048280843587223047849022178585267111913366920793777161575043477187694078360862546436153700894759100685769271555938039372235096835091095595709110143301664409984307627595989420532851793642478363605066579919153373372297175579668171108134646899836769625339779072141286484743067380391092859302811359353149908963602618911042135649432559370010505471557412351142805535880245649433930240138288040508089922664133210540557641935996353815922220791063065238811255449138869950739409140342501860701599206851551868732393695091102156645790381758849548049058766759501750449178341312735670219800862125060435648147848313354674063241212811886383489475258176278900859655105277545278730721167130621667212292347527945944670715981108652106675261403909793897817450262004588339274394838872619363678748946771309865181696802716350809370882503051033141773272636720314891461177057819691792677350776577752186732878855234360469179671126785827786211713995266322586695566136170197917377628429982419086189609390268349768423506272635532993074201877297978678671248333189125893403460907936088512339873502922280880959626970865236135432872122980039329636884965536529614240797521578646114913872509934132802640544461233360089692887932042901959493425556632567986595212400314544930187290980369635211765115047978248644773272936896208902403137868169451232839161653863126394982140483945064978191705569651652016129449527677791279497426153887221830901375640958272853032096223357692016504521913917947734231357060796802955580707406752675655325528388477346364983398967107805040262925781301993633744180805204080780285857665274132134707580905186292435020782344159788890947932590925330271110009762824561777827572095604515271222034308301868507692647715368911277959334597377524206689732101619774719929471591340881636229858316007948932510390726433540729356243185698219509116114300877513088194097592458907110969134181821384890143173423725550302753022317484926680612570709378879697358648812321263115105746464579711747557735750449174788662300604496410971113339807461329059390673853429563128477920392256643998717451569940)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [329669314608361218967845431165408781427,37731557207405214464415110272936573208773198958060887267705119180338956766209689635489274138978547674770829321490,68633302739554374054018687668711650442916607572131852157426921076056107213746211566433996178561541395,4605902979419581843800672640739327784274072138435166902796035056193720308374881646643218161352321966350116139,2532121941590970019195269521997017602777257627298629077303029693372533714334210630731943809336458396779542812817140852113,309096916643063516892488583355896407733683453563182919237776647857799182472537301289272070943052707434104985221178770,309096916643063516892488583355896407726270045864434788497040336325336733828800669188774662169889664183591092057384339,37731557207405214464415110272936573209678155952536977446017657209204001766667151036248476888915564736825148941716,68633302812897120650789942068211013375035692669619233756536096077804056524828732224495971349253170581,68633302739554375996969186255465874349648639031191887791732912730902466317302582149645526115054364054,68633302739554375996628282584285868480749601283101277364757947326596349661986455210267552894974797207,562244016509688835981120033529023082481015037859755438045772597259674585550551650062679302731158972900760,8378088713324508773829525978998645653162784923479431752649032121016692669463284625117813705647513,68633302812890158125480205055220838023561637177857827370424933209759890029152227991537795881995707802,76360422354126933962368345870364301752668415541740806640093448944758975970740741108974318442991367302837558158747,620620080720792194863714501815245048175276906015186283967736233447885535836811367062727106518658607863258797339420060,4605902979419581843800672640739327784274072138435166902796035056193720308374881725871380675616659559894066589,80118090486560418651609762790318604005623557180499042596469905655962907985004604608049150545088288927926169216414,37731557207405214464415110272936573209678155952536977446017657209204001766667150792859565272463436433290948617631,74556741650555809523954254215391135671249002170992291179969597059287061865564344094577625187050248299138940773792,4697647409563708885213201189738903933322515421395879038694549205437072782510337626957250987638482772670129569,76360514098552429914413420925446542095739279420602665840849228294458566792751525788287364364410200342316397471138,8378088713324508536687327220975077425689407625686596469152103525784817516654152576911724203058595,562244016042429424292074296965249973666268571586324084813969123070522498580908263817495836739552998958500,562244016042429434239996182473720390958357208440363032715050135700760613294040814629899116123127933937061,655096084572265622118603456775160516082659438570446111743314472539511017468186129694705078567437767694621783944701350,360819802460909182005262259520784154885648839530176165352465151914743465614701666805976549730579651428335157197402784295811130791,620620080720792198691403270178056006572606121784659473380395836674534624744735992139177856345031276708459943834002856,37731557238762462776175290898381845300589575211985595438616186523672116713829434509292412091234153308784611665321,75759195452937379001450436826936583927555648579623545043964029622991817438747868218209852474261822199202486265258,620620080720792198691403270185020353156661677529403521371314604606584066420138308619948513891245496018922111865300395,22478435060809592340695503739589066864003297754173023560272822831091483625127870417637607529440736773854161560291978741130668,4697647409563708885213201129030501051268481955162694450459583372861859062130977587838113183297723860007364013,562244016509688835981120026118329371292778530751212397489746494650395566949555551537393926224718675944878,9101164752265113446907718918177903669086204696237006550231328951302359149458557313452019541510551900820448687,8378088717303276827369933834283284873433831551960709197715370091625502334648400506027020182988208,37731557207405214464415110272936573209678155952536977446017657209204001766667150873880256498475647965702803006897,674797087670462861726345101560971214083506360009566808478180187440942208501004032839776886005843026450815052941469106,562244016042429424292074296965249973666268571586324084813969123070522498580908263817495746663162405037491,37731557207405214464415110272936573208773198958060887267705119180338956766205036688437204218595547548935847519668,43053802089406079983073867702109065472196948582264535855700120546681025958279209238087891674029918468840671482807627297170869,562244016042429424292074296965249973666268571586324084813969123070522498580888456776867270655154612970934,4605902979419581843800672640739327784384540521549924004640827296045410371907611141141609427023943515441833399,363527487709074040266569304622486385064785985111597861226655073380187431907251092273715383284975948303718391108352405174942279096,76360514098552429614028016311926601714058252970309557796650346453205766251555910699940384166010016859087108679097,2532121941139976330383266474851503372093604215721449787372691351049517841152278209858172650704032679075219206043095639482,20743142941818686098499718961983515624190805735190116658116644335381738763890223228504096744403328009236161777980772813219259,37731557207405214464415110272936573208773198958060887267705119180338956766211019188082844503160359386413489300924,1392048758615070118042908243857972920299082912282921200823367054447633790605639187469747880857608763693366224981116849871826909767101,4605902979419581843800672640739327784274072138435166902796035056193720308374881706066758489147744365148480958,101233871763740065200086903992957993093278492886097008557089508886632546055096661543378487025704507065994290863690444040608514737991462266304,20743142941818686098499718961983515624190805735190116658157089193704407871629024970115189569939569952459986524239955421668801,562244016042429424292074296965249973666268571586324084813969123070522498580977598131692832891926038554050,2933674095090336603330939798480220676331805650129119190431677348909494756266991082684309271878119564959749481632603292069508694517187,20743142941818686098499718961983515624190805735190116658116644335984512175980809605100993965894179825858613241455453791167940,37731557207405214464415110272936573208773198958060887267705119180338956766209689635489274138978457598380235400645,562244016042429424292074296965249973666268571586324084813969123070522498580888456776867180563370587825607,309096916643063516892488583355896407726270045864434788497642987188661845843832967142076314428796831703633629810894280,620620080720792194863714501814747664230464237318997435486404824372819247110800298965926603422627644025487351301121481,104211003178448778483558068603158014559100842048882273062740231536984285691369069317943871165167409544332888302673984402249754206989638018506,37731557207405214464415110272936573209678155952536977446017657209204001766667150792780333482581255311864589559243,562244016042429424292074296965249973666268571586324084813969123070522498580888456776867180578764019049932,4605902983247370944367282811440801819446151775884535523743161481477357621484280294762710096100830891005289933,4605902979419582006786927732351658037589100250265916549732646852078286192391763209956408711158417768579179982,37731557207405214464415110272936573209678155952536977446017657209204001766667150549391418238761156181302045681103,625545331495341508046425854405403893929628903255237417018491147761747607133679798166723157661218465072495013943944656,74556741650555809357068036362867084550204936404103585768934385654374849439672375511339209184381528964072967611857,562244016042429434240360410647170895351120978346826689762257823937054557280974744679816913498842582853074,349989061468249748960034079113975234169100754709858413696981600345356086357754111836329409952420117706444515335336383794649343443,536890065983082184482100170013555869887356260618855055137682839976322435503638718091886513859586051005095925174609364,285799435537612702230394084892914165205,37731557207405214464415110272936573208773198958060887267827724816861156422457630634109244634052287933229031335382,38483127579145903187666544146341101021778046143348831794075688195937924332481362896138537166312777660792981005784,36997581353568505977331716269057497,329669314529127008577261581697711351258,898206274916039042807831206807143083311087693737019535210383357262438113890614761860515671833743666030045,898206274916039042806616883108649921392705902566336934696655414821543155921460480799091487029043986015734,7358105804112191838672800942145173380787865958836676759578050731654506227694563855901464877989497448960206335]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 27529189170697710796590748233041031473063296901219340445524755185815018020489584550325278967690302153403325818010297679710938649582688381873096404605313468139877941713878356467010404332882188418745759318073469631596890869156283022216944641851710399129930794329621779200176488381820051721430597164410475805136146426506186139606739047032190995199928581494310505659278508383361045003568227084590889579850467064522732878965998306108882589244741588058109944227870830926826682759687812533480937653984620815430377166911523147133415834902641687697823809196401627131409892569314937981347454660101681278940978266187762443118863676206919013149356666143429382864501439166023789036351986813874024572893670565400136968289416750272742351048219659093680722457663762225136333455370373293274618925804933181899336717740845638767629306448158807085961675316406909193631257290081223412686530699021891460452966625905524685147346864581537993396032672093826016475022030645107941976703158097205418083134456532549918222598171084399263446427734525506473143458388567302073678976647997346055497933526673992831232084064342700325043839019869368333444366854834625235448469231917755579822603323008566977818037620570150350477378307367651116625270657465108637804106250915885795992641948233292807731151488666052926111447661488359071535121356513049691966192335385375305738469188672284434770940894141926142023726646706578035751175103556284850902525653916634836933151686761106091357591265678253101628329313061230431353847952897284686934036543859554861214667464806009274222627235059984966399310039303704036806690677205729688157129269770510130577751398408702941318957603019078305728612714101750637406637083434753028598665406908497630953050594440032685003366807863321976706323217187112888223754116120254433789642595300545719245862218961692108273247510397185548907273496153714768126814881251609184237491437245500882743449817340822519890683097622520814189751830684483661649729890137845885371540639916048483932804492982641830614730962185461043438785114230138865361012749323388233182008880075727787108044857667794771132903020877199810892686709344689774093115389506384193486156846999442867922209060298219706311229588833763310713779787791490473493120709266141263182672619527714565139355403940914019438729975119443477982200990170346993962093275071587249733023025584922003055098242866955128114255311297314315994949992548272825780091579790571245302608562960578460686816195914756210801786292039003768603700318552460249049049264012560727199408591361504945633410513473411902104473918682079080972931496562046343540889619080457711226043642177141542322994375459521338898626414083234521534370211096091194172403145254935116287790666532726844088125716784520173012923681979396437359485441473262619210819584231107581868266282244865359481952223895527337763501097773105725343875887419835566250882589301981095603573963530771113963289144381952832292141015492669776671075400997879884579513131130550787302158454709080895317178888039166393986601894589531850357389898077210768500935242425010848496648303633238290098609867242464948382744627796017146674297094785352546802300055290586369309464801437915585557692205601895257150261459761)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [562244016509688835981120011296941948916305516534126316377694289431837529747563354486823173211838082033174,5457329347092841515339726581524370077232628390369150674200594621077188019172467208987021624906468989057299593959395403288,1022715907205742492530025413870077712244234494335270174574205021042492185690375356782531946013,10128652132228665484109366193665312872506547297683663568741570009022083258336496475791688753707526869907252996,4605902979419581843800672640739327784274072138435166902796035056193720308374638237916095943301234847735981831,1392048758615070118042908243857976474681635076986090966251752763059030498421053366387462680107532331804365364429852874435458469308182,309096916643063516892488583355897196965153001399182689790501924034023815098225029913102262954558292680558782625982279,37731557207405215632598214645731078551793753815336157469954168990377611434687997652713721739288136472832499623752,37731557207405215632598214645731078551793974725139148102296646491899234473541737435475120036739046635814881699658,37731557207405214464415110272936669551410278491111168187317129398684547741482547353385700877172518397823779186507,562244016509688835979905687598448787065330174652175895682967087381353510753463209692308232290881866147661,4605902979419581982326579972841087590600531604585916768562964193388252220922899943641431078160463160064190286,309096916643063516892488583355897196965153001399182689790502046639659606547013621712556775744565646638038983200843599,4605902979419581843800672640739339544849887511121968772865860522300359831723943768723840439107973434818275152,309096916643063526463279201252962597292983438669839613387250897151354583051515264876556615311131875481500021860443985,562244016042429441201975094340953075024455916766149844886856600524988268063125834402272198366904342128466,2532121941139976330383266474851509837538533387462104594763791761686723093284659581174374490417089036060351441184558786387,4605902983247370944347387392806492464633184559206082636115614145360857424749092958293308121150368869641201492,4605902979419581957882645580063664342021217397933197149715428004668276487041794435260755286061565307573610325,11403663436667194625873211242929621052982431338346210048057787939996235272413149279816539102937871740259054715391036872751976784070813526,37731557207405215599219343137514189542199554837361380879335622853235554183545411425782490369301417159291369006935,37731557207405215632598214645731078551793753801856184136378849093044103891178182315895149528017850232280694499160,788458782549314388909169901251508336657679644494061090701345544608141704809859317104842934832853464229778,8378088713324508677490507733551571060751725396251092418728404879203743388634574730534089845221308,75759195452932184180818014237935066962758608335899721086913379611044129417468696672750355333908484181605593753533,76562153456117246795536383917307171463979634850240029808172121224837573346503762393167482560157165504,37731557238762462776106026203234430766842790215322327818493175934991903863733367972652715638121532902592066201539,23222123025698622014516408461125934283810253022507839931968052725775190140268720681690939408523511555821291505435901929039816,16588297041730523101091370462386809737612039761466160335706241111347067100234430116323597630941129,5013505149296562321231748857474345528901974752827538414787668748959864177737857441041117143165080787310213127312861407184,1113221770165096000435434751047157495993269212392985192012621165500309890013999578229056327639653664532434,68633302739554373082528600703765865926058175242471201759517715218569640940052278298034148760713537491,346036598469296425797289735989659045299065233667732764440188656575213083262726091035568733633435238450843742587955169,457973681930923901177527486275067612879614257628382687560859270027944232024889722925451765350580746024592077335040996118513272913589754588955424514816434341705374869503]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5469039264826127813632371940721381542106850853425522842250910293554579881913786611739618522373184594924600866663207991254434471124426850320239503026346811404102542515493764274563749773273881546115629489717998362830733735497213041969082062785722506535088086452108074234487705777868564582617720145331817367174043358419364283153550420238276606328023837056531204522279292639098960097310765536459849153818781965307651435509500458402884172372012046877722778135243449479296409746397946689380324451187969927864075327732732468763061978910532499446260053910835145648560895204484332235715072400450969491459051091982260012052705017051348058500056363625681814061757515339824095710033892904030783776181880491145609705216676002698113996270287087297163929641927355327796102179367945040246250827820609630176597544538981934644662891649831569506934608857048907288891627681482625257489625176455123756968452567024427511572899761638269990560877284400096499070505628988601302684815559172405432851968871325366633020641920126241758812152030596770141885855337506414811323727677445546060002582700826036923958495125074667437813204623007623119593251700942903900714183778340532538825803472549558824131962583807415073581286871394822435366523291420570525302578894672781241441064307067889024894579615509896775416491145468826724514450766383855710940056252096141789349726536231067872554370864336999089943089884538415796455026446442612922350082535159772376478113660662945327059186647929943311628894829488397327947454142314449777826605988763479113962420188269750766524516837072387534770248817120428238100500347550873501964824497647627915855722482546494062990919134626772691771974031276539323987309909795124769696727730097041891425787802736043025578815423690966875591849258289984448896735112595117358760449639087398812553559289613239677879700778999575769479103298846102349158635203846327834878641575400087676086688889177494060173571952868278588037557846513459458910127175569200500875285287505348738471069116440507155697303020232953099736154451604985995134781841818892330427378141334301821669244048946350361799437924093642439230909760999267217178959005955765938821680602546744853831866045156491561984259847857955862849788920226749935073192617344400297453747044059307597124425739907015791494979738494156868212479240204914925735406953950517628151425741855182366596729117006558793798812507910581894683160490268129076390717925180949199894971456528757694137267711156951521855120369189537453025986027908972273488781325967648157653860036226428426460861692724259872778274114973366124226814466862952040215846524521582325357012515191135081084020031828935601217547707339587800091910066718480239427400158222850897285241929290387247584437570911988266259753938086345326346859614385847297017953244007580509169626442435501213353058920786293015754911104984217854526794207854165548815605520269860170778205910353003550489895676566320443619857908887378789939405452967843337962178195710173695962753259017379113303256184923876678213160208810193619911492110830)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [309096916643063516892488583355897196965153001399182689790501924034023815098225046530074931795781025144096017055066222,562244016509688835979905687598448786997923725363443715863966079371098525841212400075002930488339916237140,42090488986285689104433864665975637737479292632550756579349053997018039445674605705562753270087676947566474406315,4605902979419581843800672640739327784274072138435166902808007677606735070397718295160655957638817413966440876,315254232085284388378856221969626345905571045794057900309847516535515067651188405641084273647653201075708511750564271,37731557207405215098625900595332054489510651312226589276148706073614223823985872474509463948870402821477506329009,37731557238762462776126397061110258331142356507340872221000542758416784002475894033795835653068107273340599773618,315254232085284388378922991936351578978735118167045994117186256184626200751529533888648100646115609094156523680147891,2582562669242649709599590337261396382012727206309481186523318586717569075533892914121177909301763717339333465173802461620,38483182627598191940786495552306732109419961977206233981497987454720294849064968680611740090731861679174278293941,38483182627598191940741679267825636170315319756785641176015052621299073663010685720973673931607655003843880659382,312791155741119944218111438770005720994688725893714631004685203677403916956283833235533160158591174270547930441165239,38483182627598191940762051120590718276384740628945321443565369833996303614057334995219487515134701638700077525432,4660951431708335000429169665021288986614062931457260592117557189756680232999640959488170382337135818026625465,38182514128554680490401978731953759355755196852723454760157354149644501560010328578910815203092306682589403523514,312791155741119943670998372167153271415939689536497247233365609604704884467869312213093755735567850637836533073291707,38182514128554680490401978732318009773047521053520853867686763944639952842332604739145530029918351236065380116924,38182514128554680323515760879793832670210365086611527611419863087283996058697319938973439097398231291514358704573,38182514128554680490401978732317883791254430853500233022455074492196208484589288522211855100066950626580331866558,4660951431708335000429169664873063351704054877207214294675356958249276461351250725028463622689348571650697663,38182514128554680490401978732378718175929575086987087052274998910472528056052984099184649167722691994978042882496,38182514128554680490401978732378592194136484886966466207043309458028783698309667882250974237871291385492994632129,315254232085284388378622598387572496372719784006133842054421388768938334857084726983829714463671228892056190569261506,2582562669242649709599590170375178528335201597358280163979060575983181128041090990792687913015397844765269039446206032323,562244016042429425287510016078474712674219540980055126142951873590248053931036634769593049267941513734596,9321340619399693052634044388485898694168636172522503021902461033165653595915034160752167271324374734680992231,4605902979419581982326579972841087590600410276597588261492948272508714146958039363536437723724593248398846442,562244016042429437721076689889738904137577578845933373978658996225876522140112743618569441459363991628277,6975063524517802764155840274983949789875364739504068790237713428315580991118171070799285869239409513918091848034120107075419784198023736936097446739629612050943]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1522168855528260458103967022447007430602922633271092663288845589021542908125667510848447065811163284393802323039199110591382782026570761013362388468990015318954907295800172296327557346824081934703328500955787017774253619420419114098118878906283797370422481568552153876471586485830851433294293116445263576324242791787361016801922649718539434374839063869289192300518569959743780176985415683903023263265561009112111095141965232425069033237198696569914291578552556024497724185689855262661602821807039678575033285789577666118374216267605778286437468059872719974282045277911946950664353338531043097273496215456653520036066330297048085009967989443741944096696770037857942744217830508769109724002132126812889549089496979068637056061889519140210213696685281951181078806408259379107887006699188544146475173976228733173139165900670658984507178716934141648497612353144510836703917521323483477851642755292265511064992005844054641349357834079454918314787678797011501604922651961385117849931638794615655334506923312846258209344215030103842241285152290177402062606838462521080508624578381313375027730528643139907990959657099751409935788142581185863154404724164493147248445214674254033211343852406894878235426050509442432915474162124255274736075974079533799113991474159041472557060939059415732034795545745823702001161720730853569711617570072146977419322465246100282622348670551508484662079280348158739344579185181080106206138005738759498875059954412609969725539704587100287007611833222813755050575649381497973258133891658929298162301347826465923306120240475641707931620978787270349167940104043793739113512827823150903742864874193564127180814787831404116024117863832535288316724941798540861244669831605401985052061280013324425988825780575456677156905046548249007488068720146392938851849295036642251991623924306501740755693006201799832319842788609026512785278150328119163575493719978358089314178480065496812382721081859538737201786401591257888175482754841854601689163428471563517445987282887233700259854897502925864946489261980305882640707839200923461240720906915514078325717108930825141617936389938781483487969045065120406810007653927982309600864455594466810042964539803196821918174826996447319246652432967686485127993109052236840326320178373554787135907391133918403807160365541941036509305490597431413513568284989945247122413508212701143257360232130912136668809306418776972957102758071511226659492685349202441188016833580371203309554065336152107416681077101581496649573345551190013918545691989087457936202055860269227600235814585110062269381253168829837360603564961526641430877708075157006287455383255619396415855435927339232910954490764724301681597749655421520409265334726328492973570872859993395906798341628782754970692341297692049599022056600259635177500821008904926225089594053880013206053877625771153682213756052914425063306784195694926936910665341001912503219551478071921843163491933747540293923966093233253262958575458339936)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [68633302796592875486095127739959037805484136337452641419531068162818790447528098580767203823334828562,4697654129345482414641318269761102593376645760015383216470183072338415529550853227985763617618813247509604888,568963797815901823855097923028804696242905571632752961702044499180843708984583485443093844157408242412141,1952129392488123825743602950651784412492862143236770339412877286681024373295168828732456826988937539618703613912500876135757514910320,20743142941818686098499718961983515624190805735190116658116644335381738763890223228504096744403328009237194939772886059166324,562244016042429424292074296965249973666268571586324084814699873889187950689047213550707341723908981238390,37731557207405214464415110272936669551410278491111168187317129398684458527610723890857966735809670345129245911673,4660951431708335020801022794220419861557747631408681897114556412590946579590257510243125598651208224854878845,4660951431708335020801022794242663703377555665037882962867304200353992607922430811027902506898385986182556391,568963797815958862357076167595390516660842038783607261615068907191601365080278580862356702014938665823020,38182514128554680623901168475432072804875738610144149077234835485056836721198917316547990774709833540048926124845,4398207114772507318418181807370455899598296872657280637460323313496695410024538149168222126696677590355514492139096615727,4605902979419581843800672640739327784274072138435166902790041803265172724448860316761801380389090731625655088,36030112684216379952481745366112318737527836150461484121588585055434475941568256121522681957518041988936462232973908407069489,37731557207405214464415110272936573209678155952536977446017657209204001766667150549361702840639253037095938272062,4660951431708335024875094746889392034094638985189570874135698901216449952219554651184815073293584638966606655,4660951431708335000429170150540286408136322584034823655473289320144617095743147280214492932531122874697755457,568963797815901823856858466712384263213426333985811775711189180378734710425717964617936118458458956737347,4660951431708335000429169179205840295271787124303870243713835998941197569673386654308288063078980272093506373,625545331550389955686403243877253642797432828511201472857126556121821006956774827504327516698915631871124029415992134,4660951431708335020801022794368645496467755685658728194556756644098350351238647744702832358298995471230806857,4660951431707867741037373852253491030813131383346980383445871925303968432923502957092329608807179574279514955,4660951431708335000429169179220673443380406944463830111507822059308003447629942716761612810833948591379295052,620619780107341603640750100320560910170085250076233983461297516913232737282713002902891263893662138786440902349007693,4660951431708335000429167964941439112485806707924601597209539490289500226060585960390513028405857960492903246,38182514128554680323515743968800269209482182506211825149138079643349797951386766069026347801103854144214179883919,562244016042429434239814035021232409049924879685532575069764647013571143040622672439577846668628617964432,38483127579145903187662472063681377688752077873501005625036945660975195649374948223649404489991078931972264930265,37731557207405215098593307521598220008692259517389274127802179628005941454204706732972398622162183286089148640222,568963797815901823855219339834568804309861075869274513428008355977413110688419514970343802264815317134328,20991059131033637434112734789436702527810913584907450801066117044164262662985505687925951238869878479105052649751378319748095]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 114977552106557363614497466400710386209356775877975386961827519151675925500808354551450715110090498698866066609964435643975245757894507597158895455122105125185642868179903640462171283870981718580565652481682974463591803256454480392342099027628948965179295613923615939706477174912830666926121924865996777503888871832067947384372649710557977159038968722825533472528986053156806281113246977530255690914436138442006332523167049478092516218080759079535552996383391455623167775136251820205520064656102529039800793793550495516296892702158201510818055402130568772171732074091257858467369408184453888601193716250170306483189029043909439904165464961334226656259150081234617147451061573176280807733871189138926237025955301739272289789877674847389064011926169100106711118740577270687247714174209730348216413746219824570769350669953408842751714323673547201662935576809949114115733466411667898751007605045855336093534274044547775906243775189766827305392421055440329326720257928336972079767883562293315667424657399669622628243310832787943327101012447577051269398999061663296368014281637887208807401326831124228209193544938118874432387090304056822443772489428662250000904652737681101124283399283498346375242052496564052865174418600432711677741374302467612152210378132818304818537897313933440805255753696056315399751542120637251588104879094927360279363306282485457477061259675354925398461044962304750470791872110292826738952208219845230557219005839357658502190960201094060340867629029961122163616089203516932484414653111897891975560086340953590479658770188842882599540025100280996029981749456485123186773437372826744619988592780367769724819620113365590646167142268933521755959717108085231794384226057588906211254784800005089983879532731284479662528954595390252121270524536512071770021594524065286459216611798893714328688945944996711089449176233083795589940749126309670232965110088682472872592804501626699358717306948301358928904621977309063374837206034434202673735151169447269746113341840684595991873543921528904334981185383340733199253395802208663797704838022708551087086255887037862311398564013784345908140180167111679261075412480242941144987813687888098027623201228467864637512963451225478333290176144401112201600167195988645511494238180337385470441039794747096890373354376254751959292235672634005402215062421688577099947951575981037466424512595260797356921438046027229420789146082493660123405083892604097271884133581223151770162385082167225907586322606738946155761685439916542313435971693145866455966980647860479123939167160080952314830629259088402681128479480815131803294912764761068530767452233481046127528483382408589868979768975233910373816405910795952102370007617825526425828058880838510817164009653310809909729684738406598671757791716477821620245240958940403112992048639710638953557667251683876505790411578677210659289291664678804524964923751241094894821641896518431189446934508757316593623331302341972419630953712201913106696455998442257734714993641989427852853862868623470249436232206362824766527930396282428419046040562640)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8478221264718500135163558540718087740373969293726138071214508255720461978323800043331638521867576]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 313 s14 11264 (Replay.Compact.unpack 313 11264 884098076135225640497614116612340411228772444401892878497428588398512465284246760054685555569981093659652094435025096942928106020788664761528081954177834066556728596828641883164548966906747530200184996642081619731868544064109011744614882827754694608902572844347901841721579489460262949024026372731467272465632532129679738425200381516564215394060054091575969714953351587188598367653620943258142979890179266377677884013140449858874909090320860874328632655893251215573691467524284631415263979318367603413337814963545070619001314642643685259252244174677316361858315202779768675031472221877300343322493279114125997336816026172600569899956853048244183161578435993047475931295648134911968352633170109171209061944188956451135121767067979903434745887834094000722132885763024760359755975768036208298906107731449914960096349586558419376575040342892507368000815330510218376462389484031537141389421077191945467150749134239766225386277252275672613630030305101509464195658875518599109427928587376243138158519934294078305368441448530698225613141722663180818039091116388123065524835534124598169515221466915458025827836449958708805300431766535857410269747461499063072428472438360820432276445374723935980061517663363816258897126716129919974851319196817695342742915244656449208904270091844060460888255055438806289971554174716388103114424256378915205248822728415354197900360927586345193475279455188180073731873537118427696378229796443303561197113731567660008212108761182961710271368234483683682914081998889922574509796394981936624770611526584079416888717352452661892147934410206795190446735849095388771615345261277130569645331045193327422908074794575429903416694966307710762520302301449472721387370830393824852092737649469671877093930708317186792127558310950504969449653996580576866651017263727169285297)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151037801232743981757980211279718963190415465698458948691986248938815496 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11576
  rw [show get s15 11576 = 33471151037801232743981757980211279718963190415465698458948691986248938815496 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151037801232743981757980211279718963190415465698458948691986248938815496)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151037801232743981757980211279718963190415465698458948691986248938815496 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151037801232743981757980211279718963190415465698458948691986248938815496 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=76 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b39,b48,b49,b56,b60,b61,b62,b63,b65,b76,b77,b80,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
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
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b39 b48 b49 b56 b60 b61 b62 b63 b65 b76 b77 b80 b86 b112 b113 b124 b125 b127
