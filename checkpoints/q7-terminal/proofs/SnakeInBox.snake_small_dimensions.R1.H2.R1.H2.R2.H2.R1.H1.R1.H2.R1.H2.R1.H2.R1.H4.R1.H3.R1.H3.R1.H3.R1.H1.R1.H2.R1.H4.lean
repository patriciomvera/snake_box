import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 11545744547843) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4276485))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 21441483431939) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 653673446877058986332691415044)) (.fork (leaf 653673446876986924340606976004) (.fork (leaf 4227337) (leaf 14844279480323)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 43432789811215)))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 44535522664463)) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46731190509573) (leaf 683387635040142859982382211090))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4325653)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 84114854322197)) (.fork (leaf 48932092846089) (leaf 35737953378329))) (.fork (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 34636831121435) (leaf 34636696870927))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 53330676293663))) (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 70925010083873))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 723006552590849304252500951044))) (.fork (.fork (leaf 4358437) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (leaf 4260135))) (.fork (.fork (leaf 57727112224777) (leaf 57728185999369)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)))) (.fork (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 95111044505643) (leaf 95110776053773))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95111849811981)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))) (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 34637770743847) (leaf 61027123585067)))) (.fork (.fork (.fork (leaf 61026049810447) (leaf 61026049777679)) (.fork (leaf 96210421866511) (leaf 61027123585039))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4210995) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 4276533) (leaf 4358453)) (.fork (leaf 4374837) (leaf 34638307680295)))) (.fork (.fork (.fork (leaf 100609542250547) (leaf 35738356228151)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 772530199529254877038446444568) (leaf 4276537))) (.fork (.fork (leaf 4374841) (leaf 67624193450011)) (.fork (leaf 32439015923739) (leaf 67623924949019)))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244527)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326))) (.fork (.fork (leaf 4211007) (leaf 4358463)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888)))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 802244386511778662864833232900) (leaf 802244386511814693861076803650)) (.fork (leaf 4243781) (leaf 4342085)))) (.fork (.fork (.fork (leaf 47834057990151) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4292939))) (.fork (.fork (leaf 61029271330831) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 4211023) (leaf 62128917192783))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 62128917192721) (leaf 841863304062557166928214392852)))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 4342101)) (.fork (leaf 53332690018391) (leaf 53332287348821))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332377)) (.fork (leaf 851768033450220264447797690392) (.fork (leaf 4276569) (leaf 52233044189211)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 67626341195803))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057693)) (.fork (leaf 68725718556701) (leaf 70926889394269))) (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332689936415) (.fork (leaf 53332690051161) (leaf 53332690051105)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555735073)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4325729) (leaf 4342113))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801751228515) (leaf 124802288099427))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264549)) (.fork (leaf 61029942616163) (leaf 57731273482279))) (.fork (.fork (leaf 61029808365607) (leaf 62129454243881)) (.fork (leaf 62129454227497) (.fork (leaf 891386950410702958152473182248) (leaf 4260201)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4391273)) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574799) (leaf 62129856700463)) (.fork (leaf 70926084202601) (.fork (leaf 62129856716849) (leaf 70926084186193)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 40, 24] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 67627817787491)) (.fork (leaf 68727329415221) (.fork (leaf 68727329300565) (leaf 68727329300533)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076)) (.fork (leaf 4243829) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (leaf 4243837))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (leaf 4358525))) (.fork (.fork (leaf 4391293) (leaf 70927023824959)) (.fork (leaf 69827243663423) (leaf 4235779)))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023743073)) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523)))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4538757))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4473223)) (.fork (leaf 4571527) (leaf 84122371432583)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 88520954880137) (leaf 119310501748873)))) (.fork (.fork (.fork (leaf 128106594902153) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 985462537371051437238592258062))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823)) (.fork (leaf 4407695) (leaf 4456847))) (.fork (.fork (leaf 4489615) (leaf 79724190736521)) (.fork (leaf 114908697059465) (leaf 88520417992721)))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)) (.fork (leaf 4522389) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (.fork (leaf 119311441272983) (leaf 88520954929177)) (.fork (leaf 101715631349897) (leaf 88520954814489)))) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (.fork (leaf 106115288539289) (leaf 4424089)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 12] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 4571545) (leaf 87421711769627)) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)))) (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 88521357615247) (leaf 122606352326811))) (.fork (.fork (leaf 87421577519247) (leaf 88521357598865)) (.fork (leaf 106113677910169) (leaf 106113677910161))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88521223381137) (leaf 106113677893777)) (.fork (leaf 106113677861009) (leaf 1030033819615609698666218127392))) (.fork (.fork (leaf 4522401) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806583574659)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (leaf 101717107876007))) (.fork (.fork (leaf 97318121824393) (leaf 128104447402121)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 129204361732267)) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (.fork (leaf 103915460059181) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (leaf 106114751783085)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 106114751766673))) (.fork (.fork (leaf 133602945179827) (leaf 134702322573461)) (.fork (leaf 99517816021045) (leaf 134702322327605))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4473269) (leaf 4571573)) (.fork (leaf 135801968418967) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 4407735) (leaf 4522423)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 101717107875993)))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 106115288604825)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (leaf 106115557138605))) (.fork (.fork (leaf 139101174472877) (leaf 140200686117047)) (.fork (leaf 140200686117039) (leaf 105015911309487)))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 125908377247941) (leaf 117111747289221))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912724066501) (leaf 127008023060679)) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 119311441666247)) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (.fork (leaf 4587975) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 136904835801289) (leaf 4424137)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4538825))) (.fork (.fork (leaf 4587977) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (.fork (leaf 4489675) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 4424141) (leaf 4489677)) (.fork (leaf 4587981) (.fork (leaf 114912858317001) (leaf 114912724066449)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669)) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (.fork (leaf 4522453) (leaf 4538837)) (.fork (leaf 4587989) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 4407767)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 121510733373595) (leaf 138003676356763)))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 121510330736797) (leaf 1183538385630951721292142985310))) (.fork (.fork (leaf 4407775) (leaf 4563499)) (.fork (leaf 127008962797667) (leaf 133606166782051))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 131407143526599) (leaf 136904835915977))) (.fork (.fork (leaf 136904835915945) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 136904835670185) (leaf 131407411962059)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 130307497500845) (leaf 4530727))) (.fork (.fork (leaf 134706483716275) (leaf 136905641320661)) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (leaf 4588021))) (.fork (.fork (leaf 136905775538359) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775308983)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 140204310192311)) (.fork (leaf 141304358969591) (leaf 136905775554793))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204578857179)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (leaf 140204578791611))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 4465183)))) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 141304358969537))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1892455)))) (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 2007157) (leaf 2072701)) (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 84122370514961)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 138000722780211) (leaf 138000856997941))) (.fork (.fork (leaf 138000991215671) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 11274616843)))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13422362635) (.fork (leaf 13691347020) (leaf 14228217940)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (leaf 9664225296)))) (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 11275493416)) (.fork (leaf 11678146606) (leaf 12080799796))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 13691412556) (leaf 14228283476))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13691543628))) (.fork (.fork (leaf 14228414548) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 105564391079976) (leaf 11274838056)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (leaf 116559507521576))) (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 116560312827956)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩,⟨(jointC h 19 0 37 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (leaf 112163071557696))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (.fork (leaf 13691805772) (leaf 14227767363)) (.fork (leaf 14362001475) (leaf 112163608428616))) (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 116561923440716) (.fork (leaf 2236427) (leaf 2236555)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (leaf 2531339))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2891787) (leaf 3022859)))) (.fork (.fork (.fork (leaf 3022987) (leaf 3121163)) (.fork (leaf 3121291) (leaf 3285131))) (.fork (.fork (leaf 3350667) (leaf 3481739)) (.fork (leaf 3530891) (leaf 3596427))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩,⟨(endpointC h 4 1 61 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3743883) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 4137099)) (.fork (leaf 19932512272) (leaf 20737818640)))) (.fork (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 24764350480) (leaf 25569656848))) (.fork (.fork (leaf 27448705040) (leaf 28522446864)) (.fork (leaf 28925100048) (.fork (leaf 29327753232) (leaf 30133059600)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩,⟨(endpointC h 7 0 22 1 (by decide)),⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30669930512) (leaf 30938365968)) (.fork (leaf 31475236880) (leaf 33891155984))) (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2629779) (leaf 2891923)))) (.fork (.fork (.fork (leaf 3022995) (leaf 3121299)) (.fork (leaf 3350675) (leaf 3481747))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 4137107)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩,⟨(endpointC h 7 0 41 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2891811)))) (.fork (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3121187) (leaf 3285155))) (.fork (.fork (leaf 3350691) (leaf 3481763)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3596451)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3743907) (leaf 3776547))) (.fork (.fork (leaf 3776675) (leaf 4136995)) (.fork (leaf 4137123) (leaf 18322096168)))) (.fork (.fork (.fork (leaf 19932708904) (leaf 21543321640)) (.fork (leaf 22482845736) (leaf 23690805288))) (.fork (.fork (leaf 24764547112) (leaf 25569853480)) (.fork (leaf 26912030760) (leaf 28925296680))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩,⟨(endpointC h 19 0 38 0 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩,⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133256232) (leaf 30670127144)) (.fork (leaf 30938562600) (leaf 33891352616))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 21543370798) (leaf 22482894894)))) (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25569902638) (leaf 26912079918))) (.fork (.fork (leaf 27448950830) (leaf 28522692654)) (.fork (leaf 30133305390) (.fork (leaf 30670176302) (leaf 30938611758)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 35 1 (by decide))⟩,⟨(endpointC h 19 0 37 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891401774) (leaf 34294054958)) (.fork (leaf 18322194484) (leaf 19932807220))) (.fork (.fork (leaf 21543419956) (leaf 23690903604)) (.fork (leaf 24764645428) (leaf 25569951796)))) (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (leaf 30133354548))) (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 33891450932) (.fork (leaf 18322292800) (leaf 19932905536)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 62 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 59 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543518272) (leaf 22483042368)) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 27449098304) (leaf 28522840128)))) (.fork (.fork (.fork (leaf 28925493312) (leaf 29462364224)) (.fork (leaf 30133452864) (leaf 30670323776))) (.fork (.fork (leaf 30938759232) (leaf 33891549248)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433219) (leaf 2531395)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2744387) (leaf 2891843)) (.fork (leaf 3022915) (leaf 3121219)))) (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350723) (leaf 3481667))) (.fork (.fork (leaf 3481795) (leaf 3530819)) (.fork (leaf 3530947) (.fork (leaf 3596483) (leaf 3678275)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 26 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4186179) (leaf 18322358344)))) (.fork (.fork (.fork (leaf 19932971080) (leaf 20738277448)) (.fork (leaf 21543583816) (leaf 23691067464))) (.fork (.fork (leaf 24764809288) (leaf 25570115656)) (.fork (leaf 26912292936) (.fork (leaf 28522905672) (leaf 28925558856)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 0 62 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33891614792) (leaf 18322391116))) (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 24764842060) (leaf 25570148428)))) (.fork (.fork (.fork (leaf 27449196620) (leaf 28522938444)) (.fork (leaf 28925591628) (leaf 30133551180))) (.fork (.fork (leaf 33891647564) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 24764907604)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩,⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912391252) (leaf 27449262164)) (.fork (leaf 28523003988) (leaf 29462528084))) (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 30938923092) (leaf 33891713108)))) (.fork (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 24764923990) (leaf 25570230358))) (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 33891729494)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 11 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 35 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 11545744547843) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4276485))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 21441483431939) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 653673446877058986332691415044)) (.fork (leaf 653673446876986924340606976004) (.fork (leaf 4227337) (leaf 14844279480323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 43432789811215)))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 44535522664463)) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46731190509573) (leaf 683387635040142859982382211090))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4325653)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 84114854322197)) (.fork (leaf 48932092846089) (leaf 35737953378329))) (.fork (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 34636831121435) (leaf 34636696870927))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 53330676293663))) (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 70925010083873))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 723006552590849304252500951044))) (.fork (.fork (leaf 4358437) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (leaf 4260135))) (.fork (.fork (leaf 57727112224777) (leaf 57728185999369)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))))) (.fork (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)))) (.fork (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 95111044505643) (leaf 95110776053773))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95111849811981))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))) (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 34637770743847) (leaf 61027123585067)))) (.fork (.fork (.fork (leaf 61026049810447) (leaf 61026049777679)) (.fork (leaf 96210421866511) (leaf 61027123585039))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))))) (.fork (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4210995) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 4276533) (leaf 4358453)) (.fork (leaf 4374837) (leaf 34638307680295)))) (.fork (.fork (.fork (leaf 100609542250547) (leaf 35738356228151)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 772530199529254877038446444568) (leaf 4276537))) (.fork (.fork (leaf 4374841) (leaf 67624193450011)) (.fork (leaf 32439015923739) (leaf 67623924949019)))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244527)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326))) (.fork (.fork (leaf 4211007) (leaf 4358463)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888)))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849))))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 802244386511778662864833232900) (leaf 802244386511814693861076803650)) (.fork (leaf 4243781) (leaf 4342085)))) (.fork (.fork (.fork (leaf 47834057990151) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4292939))) (.fork (.fork (leaf 61029271330831) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 4211023) (leaf 62128917192783))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 62128917192721) (leaf 841863304062557166928214392852)))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 4342101)) (.fork (leaf 53332690018391) (leaf 53332287348821))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332377)) (.fork (leaf 851768033450220264447797690392) (.fork (leaf 4276569) (leaf 52233044189211)))))) (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 67626341195803))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057693)) (.fork (leaf 68725718556701) (leaf 70926889394269))) (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332689936415) (.fork (leaf 53332690051161) (leaf 53332690051105)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555735073)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4325729) (leaf 4342113))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801751228515) (leaf 124802288099427))))) (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264549)) (.fork (leaf 61029942616163) (leaf 57731273482279))) (.fork (.fork (leaf 61029808365607) (leaf 62129454243881)) (.fork (leaf 62129454227497) (.fork (leaf 891386950410702958152473182248) (leaf 4260201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4391273)) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574799) (leaf 62129856700463)) (.fork (leaf 70926084202601) (.fork (leaf 62129856716849) (leaf 70926084186193)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 67627817787491)) (.fork (leaf 68727329415221) (.fork (leaf 68727329300565) (leaf 68727329300533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076)) (.fork (leaf 4243829) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (leaf 4358525))) (.fork (.fork (leaf 4391293) (leaf 70927023824959)) (.fork (leaf 69827243663423) (leaf 4235779)))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023743073)) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523)))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4538757))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691)))))) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4473223)) (.fork (leaf 4571527) (leaf 84122371432583)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 88520954880137) (leaf 119310501748873)))) (.fork (.fork (.fork (leaf 128106594902153) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823)) (.fork (leaf 4407695) (leaf 4456847))) (.fork (.fork (leaf 4489615) (leaf 79724190736521)) (.fork (leaf 114908697059465) (leaf 88520417992721)))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)) (.fork (leaf 4522389) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (.fork (leaf 119311441272983) (leaf 88520954929177)) (.fork (leaf 101715631349897) (leaf 88520954814489)))) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (.fork (leaf 106115288539289) (leaf 4424089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 4571545) (leaf 87421711769627)) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)))) (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 88521357615247) (leaf 122606352326811))) (.fork (.fork (leaf 87421577519247) (leaf 88521357598865)) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (.fork (leaf 88521223381137) (leaf 106113677893777)) (.fork (leaf 106113677861009) (leaf 1030033819615609698666218127392))) (.fork (.fork (leaf 4522401) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806583574659)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (leaf 101717107876007))) (.fork (.fork (leaf 97318121824393) (leaf 128104447402121)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 129204361732267)) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (.fork (leaf 103915460059181) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (leaf 106114751783085)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 106114751766673))) (.fork (.fork (leaf 133602945179827) (leaf 134702322573461)) (.fork (leaf 99517816021045) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4473269) (leaf 4571573)) (.fork (leaf 135801968418967) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 4407735) (leaf 4522423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 101717107875993)))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 106115288604825)))))) (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (leaf 106115557138605))) (.fork (.fork (leaf 139101174472877) (leaf 140200686117047)) (.fork (leaf 140200686117039) (leaf 105015911309487)))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (.fork (leaf 114912724066501) (leaf 127008023060679)) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 119311441666247)) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (.fork (leaf 4587975) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 136904835801289) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4538825))) (.fork (.fork (leaf 4587977) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (.fork (leaf 4489675) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 4424141) (leaf 4489677)) (.fork (leaf 4587981) (.fork (leaf 114912858317001) (leaf 114912724066449)))))) (.fork (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669)) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (.fork (leaf 4522453) (leaf 4538837)) (.fork (leaf 4587989) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 4407767)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 121510733373595) (leaf 138003676356763)))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 121510330736797) (leaf 1183538385630951721292142985310))) (.fork (.fork (leaf 4407775) (leaf 4563499)) (.fork (leaf 127008962797667) (leaf 133606166782051))))) (.fork (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 131407143526599) (leaf 136904835915977))) (.fork (.fork (leaf 136904835915945) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 136904835670185) (leaf 131407411962059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 130307497500845) (leaf 4530727))) (.fork (.fork (leaf 134706483716275) (leaf 136905641320661)) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (leaf 4588021))) (.fork (.fork (leaf 136905775538359) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775308983)))))) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 140204310192311)) (.fork (leaf 141304358969591) (leaf 136905775554793))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204578857179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (leaf 140204578791611))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 4465183)))) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 141304358969537))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1892455)))) (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 2007157) (leaf 2072701)) (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 84122370514961)))))) (.fork (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 138000722780211) (leaf 138000856997941))) (.fork (.fork (leaf 138000991215671) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 11274616843)))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13422362635) (.fork (leaf 13691347020) (leaf 14228217940)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (leaf 9664225296)))) (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 11275493416)) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 13691412556) (leaf 14228283476))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13691543628))) (.fork (.fork (leaf 14228414548) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 105564391079976) (leaf 11274838056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (leaf 116559507521576))) (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 116560312827956)))))) (.fork (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (leaf 112163071557696))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (.fork (leaf 13691805772) (leaf 14227767363)) (.fork (leaf 14362001475) (leaf 112163608428616))) (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 116561923440716) (.fork (leaf 2236427) (leaf 2236555)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (leaf 2531339))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2891787) (leaf 3022859)))) (.fork (.fork (.fork (leaf 3022987) (leaf 3121163)) (.fork (leaf 3121291) (leaf 3285131))) (.fork (.fork (leaf 3350667) (leaf 3481739)) (.fork (leaf 3530891) (leaf 3596427))))) (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3743883) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 4137099)) (.fork (leaf 19932512272) (leaf 20737818640)))) (.fork (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 24764350480) (leaf 25569656848))) (.fork (.fork (leaf 27448705040) (leaf 28522446864)) (.fork (leaf 28925100048) (.fork (leaf 29327753232) (leaf 30133059600))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30669930512) (leaf 30938365968)) (.fork (leaf 31475236880) (leaf 33891155984))) (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2629779) (leaf 2891923)))) (.fork (.fork (.fork (leaf 3022995) (leaf 3121299)) (.fork (leaf 3350675) (leaf 3481747))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 4137107)))))) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2891811)))) (.fork (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3121187) (leaf 3285155))) (.fork (.fork (leaf 3350691) (leaf 3481763)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3596451))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3743907) (leaf 3776547))) (.fork (.fork (leaf 3776675) (leaf 4136995)) (.fork (leaf 4137123) (leaf 18322096168)))) (.fork (.fork (.fork (leaf 19932708904) (leaf 21543321640)) (.fork (leaf 22482845736) (leaf 23690805288))) (.fork (.fork (leaf 24764547112) (leaf 25569853480)) (.fork (leaf 26912030760) (leaf 28925296680))))) (.fork (.fork (.fork (.fork (leaf 30133256232) (leaf 30670127144)) (.fork (leaf 30938562600) (leaf 33891352616))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 21543370798) (leaf 22482894894)))) (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25569902638) (leaf 26912079918))) (.fork (.fork (leaf 27448950830) (leaf 28522692654)) (.fork (leaf 30133305390) (.fork (leaf 30670176302) (leaf 30938611758))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33891401774) (leaf 34294054958)) (.fork (leaf 18322194484) (leaf 19932807220))) (.fork (.fork (leaf 21543419956) (leaf 23690903604)) (.fork (leaf 24764645428) (leaf 25569951796)))) (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (leaf 30133354548))) (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 33891450932) (.fork (leaf 18322292800) (leaf 19932905536)))))) (.fork (.fork (.fork (.fork (leaf 21543518272) (leaf 22483042368)) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 27449098304) (leaf 28522840128)))) (.fork (.fork (.fork (leaf 28925493312) (leaf 29462364224)) (.fork (leaf 30133452864) (leaf 30670323776))) (.fork (.fork (leaf 30938759232) (leaf 33891549248)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2433219) (leaf 2531395)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2744387) (leaf 2891843)) (.fork (leaf 3022915) (leaf 3121219)))) (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350723) (leaf 3481667))) (.fork (.fork (leaf 3481795) (leaf 3530819)) (.fork (leaf 3530947) (.fork (leaf 3596483) (leaf 3678275)))))) (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4186179) (leaf 18322358344)))) (.fork (.fork (.fork (leaf 19932971080) (leaf 20738277448)) (.fork (leaf 21543583816) (leaf 23691067464))) (.fork (.fork (leaf 24764809288) (leaf 25570115656)) (.fork (leaf 26912292936) (.fork (leaf 28522905672) (leaf 28925558856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33891614792) (leaf 18322391116))) (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 24764842060) (leaf 25570148428)))) (.fork (.fork (.fork (leaf 27449196620) (leaf 28522938444)) (.fork (leaf 28925591628) (leaf 30133551180))) (.fork (.fork (leaf 33891647564) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 24764907604)))))) (.fork (.fork (.fork (.fork (leaf 26912391252) (leaf 27449262164)) (.fork (leaf 28523003988) (leaf 29462528084))) (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 30938923092) (leaf 33891713108)))) (.fork (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 24764923990) (leaf 25570230358))) (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 33891729494))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [256322381096642822933975040,43893531317140859200334999466348546,244597423605445758851319034609527066627,1862084285640941804983915515911,244597423575720689470342858365197520904,43974660955555465882030788471492638,204715715923834479875035254791665913889,252573765106094788093570493781053444131,2795589178279578608743152335584827031729545696354209435710,42512821916204311943080085215842367,3763488851832612090560235606090,180786690887057399296261375476134842444,4536095224758256227553485590605,32886730854116157514563312765433374896712696565841,244597423605445758850886686846007808084,334986226591506927531424742891830644833,252573765581478272060221599536183152754,230707052354756283585285663745841437838102214782721141213213593548469369737376,17525824332698954829484502415052979,244597423595527730689204753130610757814,180786691055417244786286724495748370616,3169205089899514502266808701123,139864740036,145237708998,281815159004971260743622292214492958920,271179793743935201530920368754601496777,24989711405599679413259709092335819,147387617484,42269670743487100654289191162679503,244597423605445758851427121000583958736,2951377208353343733151826251986,149531234515,129667010772,139865002197,149533528278,244597423456874818921487508091920978135,140938744024,129667797210,146311647451,117319700700,146312696029,281811264772426257750606996552715342047,139864215776,285803329829589708031888176537700602084,42918648374063510722972253082226918,28337441763843861025000,85176740397914989917835510178734941568115401516723877990109419,233962301564917945434128989302559871212,3169281252668872079474821173490,25962752094399687139706233443356923,212692057335377215059369014069516308733,36749823655796004884740,24016036828635119678110564402598150,265862232723678546680097515606527971591,265862232723678548598829126245079847176,334986226650931676194581820187061522785,281815159004983351034998308820271501666,169496772555090559712900302500565553516,93181836147403726727344904115032060814447050789233,34401264525765547754731697400451443,43162096766047774152942870219264395,271180036964453118732863071963556090252,165503814863920949866211989878175699345,24990355211791360284353322327609764,2308641084901010426155525582032168899842469,43242750948432238402841872903016903,3437802978909108546710420725920857672758440402909692740132456654868936,230707052570473703527309169842147122825458079233432899518447745742956731470282,1889952174657320562838662032214780797743422208196224985852599137384230994840949210,15482488214792770050774321577492352973311845750837115035156348581883844512125568848357,15482488214793654027002073897889261199774067285039861890233351619028596536427442246141,1742373334665124263066954892271298680754687]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 25956075227460887437649365851534964637616042550759853700798060868783750609530180144749256411706900306069963123088054127720878744270888628269911839147682533731057757600379998643519600718737753331844421719475707952069035477030121593737757973666459007829754484070498703376935635523932404046598708594122621119991822407289367122753592461646386036226170540972202090770282420201701017207374014411571702928135056230066219490795816258146851552130874771067855571505774903382201511795079716680755780851789714093620113230492066632929581216623007736446860958952139757233129025420397572496990549597852154620304674023352423475398576091644784501415790105158714407102442193648998250529544801849739801771001610620590649540891173558905169499375261985469770639872048219126923449820852119967083470561123648265724425638724917533419422288095967787367562142403786181511976418825678395759651631393212072098505405356508551005138904409691484596668644119521167180904311002056241324310721147733734993368247137338230636264410893570977609507488636976863053258067320695702181930495958213747736535844091585626221507473114817427372987285086393498750813916073593033601168173323570016042030627434920442782104512471940444929872521024484402559542413938727207343791579360269667326213217259662266871169085029044373727922731622813469253678520343565559111898241091293669458996320782609379818804366821935249971733211922839996689174035999475005381920336202566559480035691656044229656725520869527152653468316659069473319864762809536010154856496971561676385455567261088649473868954681584400544311745458294859876925084582147917509868447512743879210700754421661355047371467780949531711931657327263107554544238209910911464557278129181728013972196223643036701113522699547375304211163863980539073605405059722966628254432106027981172329332424955585607062909509440842047947907264577922120928347011575992571763363593635116187466099098399339003182362258163289593780973402867830755233630593305497913773483561486354668678552751291181973545745727211321739802925286748216402591288612794983055146847705138505290680240187354138351369141098273511218538014397387184418251349783441673870664482439222710044320005381622992740225834577206166858275662459289161580872702826270599441767320126964966043763666722921345527836903762416211372788560112737554835332960209097638576847660436791571541378471984478876969844597975361394821524378287551980505356820415296674189520707196854992639731538045171739953690574462391778837739271495449843666202763680856145935584079448645541825817054280450413167866840006515893173171967154497400727545356246563112625056754072194390768271039094838393333847059580479771586490136787516893760614271279516168515837327331034603817114537396485033642957089134281911930222400788580351831579135631096665320599099188969373111423733301981145259585055047808396810468893686731941579164706826488064471846846963973176811522752529903769336863345750164131299943042337809745842396811340566939555218459468062763714889372279666662960686937902007185475154687955467011657600759223606937239099857019156117265637260778523717572414972702947001512077848926516256917086742477586957808867344819349771664573463751464651851726)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [271179793743935201531046476141237637686,4199373111202938668743448072760,244597423575720690355786573903255999038,25962722349988821341376621411570242,265862475835286759219624245176182510151,265862232723678548598829143839681811017,289791500535351403257753963260164870732,4679294939232893486452552666733319143225760154542492141700419704537390161140628209744000030819209231132430926,271179956122054274810828167504234025552,2221506200552036980309000792616955120718417,40891863459700451058728490971697747,289791500822561956476607493682885169748,311059148824479106845913790120268010069,34887794776707811614253449079099993,42594189297145527381072347183256158,2269384910180073082476519282298698501767775639260513225618904899444588334499996214906257314403,44542568424457712653901311507501669,41945152189828673927506035142103654,2733473160643470340087429075559,30830530399281991810323858977591914,3268289863133308068728265839215,2236792334558721305096224151284148451190952144961858245608726652254918233703782827607322956401,265862475864968302991017218532130722420,2384862337841872064374718752991332957622908,42837340469862738669863241236419203,43162591934802553608735312398389893,43486615319706200879726026239840904,45434994447018386152554990564086415,138791064208,138791195281,138791588498,138791981715,138792112788,41944676733798531495709248820712085,41944914447302065171209562179834518,5120248157181329974775091892887,139867361944,139863954074,139865526939,139867099804,42269195287456958222492404841288349,5159862238438462143571863868062,145238495903,145239020192,145240330913,145236660898,145237971619,145238626980,145238889125,145239282342,2204199758937369527715929020269598400614128650663203265598548405065248132907569440308388598439,2204199758937369527718579331323143233021054977087870681834905006712642460320160849878423343784,2220496046748045416406076585776873425902540397812530755603637528660083183305676133957855777450,44218049870799285927118155486925483,140938351277,140938875566,140939924143,140940448432,42593713841115384949275560861864625,142011306674,142014452403,143087669941,143085048502,143085179576,143086752441,143087276730,43242988661935772078342186262139579,144159969980,144158790333,144159576766,144160101055,144160363200,147384472257,147385389762,147384996547,147386045124,148457951943,148458738376,148459786953,2253088622369397193786371716791423476479363892111185735613815775849753284101889521256790135498,149531955915,149531693772,149533921997,150607008463,150605697744,150606615249,150605435602,150606222035,2285681197990748971166666847805973527056187386409840715623994023039423384898102908555724493526,42269848960903835281478738002481879,42594367514562262008261894023058136,43243404621879115461828206064210649,42270086674409139736314939791774426,43162037289307330768059620097659611,8762595218031459531729805416698588,42269611266746657269405941041074909,44217594224227918884573400583508702,44542112777886345611356556604084959,45191149885203199064922868645237472,45515668438861625791706024665813729,44542132587345121000604190248211170,45515688248320401180953658309939939,45435014256477161523720047385776868,34401264526974030852492955592594149,1646051901421720340080362604604825208322392739339647062189258640645134294256242611383740830438,26286993318058866233089087030530791,37159692081219635016118158491751144,15553694617495236203648945135368606247376418725231598121557230263104096296811069601229274468487913,15553694617495236203648945135368602956367304082819513811618865148403086331339338334069547771269866,30830976061325863755319075576124139,2931508511770125558515583161068,29858083932583091976360202806530797,2931520601028285667213412930286,32291636424574613711617968346075887,3169281252668908119266956415728,3169281252668872081673844429553,4437086614293784211702045217524,4437010451524426632295009489653,4437086614293820249297304687350,30830500677841897104213320446415607,3763492480381300689683561190136,3941850147122770305940413682425,3307889435804919377075756274426,3307908778618033211142551573243,3307908780684086572792720855804,4952064842608042356492755145469,2931567749578026538715247284990,2931509719957967308410813944575,3684254645279851767947855532800,3565412399737351657696087249666,215350837716757361802056456785755214595,4199315081582879438439014732548,4199373110022220940639400628997,4199373111202938668743985861382,4120135278462438794664872514311,3406956072347351475513652417288,3090043417567351111140193866505,2733473164185317266431576445706,4437086614293820240499064181515,4437086614293820249297305211660,4437086614293820249295157203725,3169281252668908119269104423694,3307908780684086572791647113999,3149471793893482829642153792272,4734153542523806885168571945745,2931567749578026538715785073426,2931567748397308810611199841043,4496476307207549781085215986452,244597423456874818921487508091920880405,28559851265248772635984480359682838,25962603507745050016945417319617303,281816538684205374286563181400411247384,34400789156790314666822143133881113,4437085405367964597072870511386,4199373111055364716153771660059,34401264525766285732600836907078428,29858083935000943687647064321692445,244597423605431251003163463579737821982,40891863459698679883016460899717919,571202995445013024219470021314291880163597527620167850877913240323913262610492757046612415528831025615648,10397551318104857167704530050837796929468401166233147544353,4549711394572603867728902718383357571207631651,3211666669366701461346791100682493295813825317,354244615838900883189965544579389297447,2341300877963929563555027906908830953804585,4679299420636222209948826697564449362237003474138549761315891122339258050314452378502310259237556914423763757,2003742094175692808218062955834783149036334,1481023850745019859579198114395175669470000,244597423605448178474007822330749293363,252563705030931376126233574522846286645,18056804425214931171055224128770890699105641072934155388522308682491330076791208360579813258728247,81323718504469635450058385834620505801426222535161757089986698479720108066744121375263710535729580334245700080443,2232718262727535849408520013879343136052529743924714236570313931324528672677827666792387351357,30830530399283615249872336041448255,2003742097826675095729135023214598039180096,163707363415856724000925370810305104239307542401859,3746884554131760994724474461358798584930210629,25962752094399687247816819930993478,18323802804705044931354601842042084712024736704012309804332295759004848986206967696441043664147271,36348613619248818930129712503493450,2880193821469335973430541766318724724396875,25962752094399687139712835882324812,41378641290188386404907991969534800,55660805509654696436816868863805648613869297501200990381335310990289408852,1287211731689061390534399006215223190654449637381280598,233962301564917945138872997732151694168,334986226650931676194563843172215821146,34401264526975211570229864594412380,3211666673355196804509224523548354820213674846,18724300373940215571797334817226546653582308191396984122668332344019728211400730857615681471812448,2068999877609126981555367684919829447742305,334986145461851585159093107308522804067,2945653665003042088581688901435088437089124,28559851265248772599960081387230054,24015403003335005581424214561461097,174443973988401363246565036099699655027577094983116954663274222442,233962301564917944991317059540984763244,32453885830526723783090145503744878,34401432944849288871359028661457776,37159860451945310204367207345001330,18457301994450101811497957103955352639256970126102402526424952143041950745678150788862811210945396,233962301564951795799709984695933473655,571202995445037477604218629049701060006543199016790402951154198158929390747304190254835234681071330562937,281815159470450015765102546134716814202,34401264526974473646414915732411259,3027317444893302139413638432028284020659068,334986226650931676194581820187061523325,303084186616800300898129499820508058494,233962301564937288689946671139265155967,751327671079381300143742187551609514912241527158018947,2373971972710146969380657909356829996651396,34401264547527393225536329593557893,180786690887019922300633359198328099719,5268825141150053860269454463881,40891873363221060705815666282468236,5797086282011421563807322980385777983700895193552650077653144172893075,2931567749430452586125570872213,334986226650931676047007904981048890263,24015403004543931401038843735184280,36348603708474949747400941826479002,334986226591506925169971285479365809051,41378651200962255605637966211027868,233962301564917944548577176378059789213,2901980534962489597410538748409165874566046,134470283546630348015702813886870229444198434116514,244597423605431250855607595758121292708,36348613619257083251618719209001894,297767842768954025997386648549674226599,36348613619257083251634114519372714,3049099504547007381474554782094345973371819,2931567750906282192812317610927,36348613611995263976402144514282417,36348613619257083251623117523522483,697754600885477211883748728502318361937412927596475701243161383861,200727545010072261828227523482348884919,334985658634503496390561780943600489400,4437086614293658086717048525756,99064255421,22150768283195457215260247317844928,2236792334558721305096224151284149857433386363946844977515108822030132360594160785078565114818,233962301535226727747097546739365712835,245260739499398512666779906751748641733,2814859607507293618933214021940750292456390,271182714529760371142857923549102609352,446096283949101959950209995,271182714529760371142984030935738749901,353583896776798888393265819896591225807,52093929536524157817812,2204272368494202484578732593914774819437899925391475898074662897517188379067242394236430488533,2236792334558721305096224151284148451190952147519664544121984357771576053773427893438709666775,2204199758937369527715929020269598400614128653221009564111806110581905952977214506139775308761,19148843016445345784024781799429084,28559851247114885305742838762869727,7847311080477194340112942255050740625309284784678437131233,334986226591506924726925142144591860707,271182714559505990934475874395163988965,291120891097433160043116039172976743398,289791500535351403848500148974770361320,2814898825899734948486219871193763530478569,7405832655303098032851550218666524904986062293192180732907,34888101785837554388561591849423852,289791500574969112473386972039515608045,289791500574969112473386983034631885806,289791500535351403996074101564446774256,2232718262606052332926337638360741597254685015822113718389414028903189689487524601546289878002,7258713083013303670230472422430194903333420135508447859701,128983942544662694295178733459481759675131256476666,362234832558000212017263669949102101500,281815158995070158871328370235706610686,2341300877963939467075342189900452611920895]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 22043482392850318033367159306646939182058178334008055157731878447469451703723837339602909600432975909388745436558137888189245786345014023856099459542232169478070865265958017387599165494283783421219046526553616168054645056383139364972640661624684856979838497524896669097927205034502322419822358960995057659424151644462824077374062880252070436463144510956217983273610053005414438666616768503022012345817013124918661937129841333559506802955685336915104588891618064468779833285430304912119992808132327013087016419041309962230175933972091114455687126748305531502357960570792386148774069639034849950624181417587738953320177721722144966472770645588569131700351242025082034977068010398288212744683062470331192921097761847083922137111820175590392498315183086001796085239498138716974089226147954765216265537933207200906359190902041694093490566273063967390963160865125551729021462616712350735843183908151830006687291397000104678096186385631934421635556784755512543964756891748873022306778911438908885971346240812999938682735525396343932248037940401254557939430725095714545848904561848065332837455697967287200111852461318218140072940492989126817863391963222814494595967117788467776757778988034895337237967459412719430684294896993592484921948113565868670810391373004448560334633311099426329720474132106042138158081979770291221168726722393978306564596769446203157120730165482763167619360901183383342322095208567182729593743566523757001626741816668677204432891494240671449823805760267997381876099735661682462746685142085947294884633904689318231357878466361936464533083519486914658260004733152772327132381919344846064742659613191621988447565874793812875841039103461599550514591855272405279838429860167992389138798526180916003343832294897635441857749243022742234362686661617383504821797188281619407905220278344793518549458084300746139198487707651093358182049642822507596902653053837409808923970416657899384081083561440540994255977976458837110813270905705890069846765797646829055481294323756407521170474791618998948848612968272385786223318983012656101192262437405158383523700998551757946070319063571981406656723751390020336142328435051834420296338065730472253739346972449224340605424409962872759182148037296108997411686280840644906198450246430620981312444042226303562886014865888327547015385113916343353285223923376763575537655853914771513615210465508215348989346495441772554527180680542733383122358352394344830206426252390584689323791078882321704204000412056737935044479943324555420368158774339002936861213280341848582895259101819648985430060800491648946060598024449523661281319402760958014266281686235068676740052475919830533300529068918276679717361986146631544782688301468774051694189500418671006653392189870749771688850273288795789949484348582979716669897701329187928189935711937275504483330240098275146007096999525573236624080966765367781916520471299749870390705206786788014447986864442079794104261607586498383066146611016364507310085024550359548922508727375834218762983651289170692639481285788696831522691928650089736445192467978918717236480344771344997769444754042865801546730038670700836951826596707497829400897469995936837915353287543927377152179729635540407489733074028044824172026078022437646398347043087619680694473219025100700586256064796839026767990942688322333848564881800990612184058765082802675721552837678693901354106537329399843183871156077659210437027406692950066465142663723653210808657166889497482361390148776876771048181949594397201026270109497328100100305242679627828495867017951070217705773297920553279309868391649952525205630102199757095122035693477205611211318057440372845250722346611012028474277435354058396557128957710809952388594822454862179079005462811485071323253901055118446550862430295992133908162089119411053475903541258051623175698418088313646718149090566433261289463174926455662909428848657979834529699178800192606473614729851959740081286753323647547679182655571360792306998233391945640274740570449462967986342588456888160460741239412893740698195991900718489646835263299780123394493913193311465673087773449992636292003920882023156116177945558335438834221493250610854492867086635357262136264167638084845483137300447949)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [285803329829580036330057194135986017280,36347989618887069809970807240135682,4437085413632196007489959269379,82526172306849838062737803383260627422253198680467967168078327605946394023902551408923294263125775648041224016903,2285681197990748971167439991692977994813567358636672915795639097654943538813640404839792284681,244597423575720690355480296143245972490,353583409474005653651944407841330336779,24015403000916416018380011912565774,34401264547528721391100839246730256,25962752021863695313034909334672403,354244615769565360657607717522465985557,36348613544293647100473243922863127,1101598100833398757870815965617958307343295824754349080,24015403015424706445376282910921753,289786957275600183955413390601866613786,676029001591030495984483256538802480897720698203335181637745566231873290724475222817518882140916809328784983759983649,291120891097433160043116065561255810082,291121621264178891503251327662302106659,244597423595539820685468820750049219621,24014927634359181999515119844037671,25962752021862366931282223063634985,1377018814961397298710094143134070100016189727008232490,34401432907372293315395946845312045,27098388727737259745465289083917359,29858083936209869507277086659187761,244597423605431251003613893911219835954,311059148814575586531792921486783288372,353584951580955029456525739244800513078,24014927625896258540359344638301240,244597423605445758851427173776336655418,4152127990820226573958276153550868164364326363594021326639509989856316,252563705030939839788697532302248219709,157130338433510667773913501818234581623533955617857,1625681541658375479215690444761335002875511626862077370417884517448603843774781815752303744066,1898644362487211450640740372969800165572180674172303932082380999560923624431017524189426259011,85175122178402979966277920959755659419814730821667806757033029,24989711416483701102559725712348231,180789044280397931634582743388680098892,334985658654325046490110490913550373965,24014897915335315691232747059418191,4437085413632196022885269640272,334986226591504509679515244874985903186,37321971167507476194809173950993492,271182714549567412066571908728794911830,2285681197990748971166666847805974933298621605394827447530376192814637511788480866026966651992,163707095806951563424863613256766459896982276576347,11280538133259982205459231384879482356524236259778277807196,351586159847331051444157930458828608605,10294171510061052488007436645326032372615598845563516575176888809737161656230780823672356455491824474373133408,157130338433517982908890793244296364134971775292513,4679299420636222209948826697564449362237003474138549761315891122339258050314452378502310259237556914423764066,34401432944848993723449451261203555,180786691055417244786286724494137726052,233962301564917944991317048532981879911,2703702151933648721566110946408,3194239696574700408265300441841001593494528486161994894126899264601861692058932333,162184233775764140360870569237741704305,25962752021862366931282220647486579,312388539099347892855931011531362997366,2931567749135250637747737105527,36348613619248819020206098801792127,271180037271510610378578591138880164993,204715715834672573900997489475398571138,244597424051107799771622916636940866691,22068687851210498055109441380160645,334985658654325046490164494525854913670,334986226591490000208712833665045632135,4437085413632196011888273790088,1269244030291975666557491694302178089672386945078531211,334985658654323837564344945868183180428,334986226591506927531406708697816896656,36348613544294975410161736666748050,61873882743089940253562598620828544181005100395953135930479770,4437086614293820249295156974748,28559851261621995177147189905331358,69726928154908816433040774086217270527782901320821270859120268594227693189757416631666554629984261286,334986226650931676194563869560494888104,180786691213873569667601768049503638699,40891873363221060489669272447751341,24989701541982181408923888724874415,69726928154908816433077837506649745514191516682987249236692942614239794342461489185694334656236131505,291121621264178891503251301274023040178,666178500078648016662082859800116453076719819927117269676908370325268886121712246144008908178509933550087063148598585,25962603507745050016945417319388491,4199373110760162767775937893709,2896650335486922270927977336381814061733200,271180036964461581656322212317681587538,29858083932583091976322824780813651,87588128288391682860859815896511048622956386165696843072935295,281815159173343196230200044816904394113,30830530399281401352353118770599302,25962722349988821341376621411341703,3169277630613869768457377846665,34401432907372293261343950929171850,271182714549567412066698020513477563812,38332784142195863441019311445879350421305427186023616165604372234071323122715858256466899367420047592141859755468,15482503044323591142013664213007637355655174398355305214985377028230045737216286037456,265862475835275876673440246468148991442,271180036974392908297564157524103140819,271179956003212031039557772898600752596,372204529363633854591404245344308794837,5620277838513471104152997434859958932336874966,1287211732179710479923571814735222447685150040179250647,244597423605431250855589513189084665304,334985658634503496242735626774791329241,34401264547527393171484336630306266,28559851265248772599962280142050780,108524213413721979672592350405842613943800015459813,18056804425214931171067888888531222156573851715205245700439140727623506407348207756873981343733222,850780496270947030184693008998123726528879874283497432058440029672,3049095516132774056459739129932759820211689,138080115355778394187555433645650109472942965611719672953478251602058579610313878269079539490053592559,36997412994931793837440328041502193,271182714549567408672370972777689912819,54455112777958980425204,25802961177047621543730044671276528554116227139002209813681697721704087508998386259445,1898644362487211450640740372969800567306691738919872817572904084851574254981765969887635084790,32291636405231357677767748917237239,26286993318060046896774012997834232,203386325559850936588295129537867519481,36835133924361464179372770690438650,26773830558788059699021958279697915,4199373111055454801342875604476,71783180026113715598324720848911570429,29858083935002714665110541439636990,41945072953197184699051411765302783]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2813328195702997836959671838179417798425127549264337817672358908674084120640244728481224508217503541703771434248243389498784842856226952979226505243599037534536915524966877888807637139855306354448187720073991649098348315848273941072219596289467425055883542961233164856332186878116116429994002007693211909342503201198633545616277330270034403493354377382418985479680310280265728921499516015306826202169208305893597798221525814729500363694605012900631565338983870539768217805776849430232822720277801511144758498840984275687986433895554863879383846177957534219173653190888178447703174583507351918722951921141350862409430045512615613982448785024339418050411945752577942721965844117964976296685738629524085858685188882297627705538147579777097137901435388724450659554816074659382349464849937440007315907131257674405049768004435883041566581526593909985046450226463968877775673146525980896038167440095298692386234558620827469205541519747858052333314889720852948627826006410948152192408363651230047092973636168557612491193517160050732039389399748518429013628853930023334484974127630713021211457448210475883388048266865051985320205923965306867204394628821753283567311630278665349153414505913414280588001998956785359510069685021786627965033469050062077846421166669372351023502938006817839666576412350999080807516224153781099656551574800473086018496349223634209709060866961218727250075731840753223840382544739063065416715267358779682872967102811641803306030733875543828515819481975501965312772119136312579777549727118482683453941090048790198451836939806065624992532769982599110467951521070792355845960748687654081906557351140388611772742315478351779265980722994136522807913292765692003590770913118468850975405017708184357795016146283643684673782351405614576418561950535561061401194181944080094314643226562771372656966819782513943745286559657383848417294183534266329624245870293659601768647027316431901192469880170774552212773512590993878844184110444744533776402851927147221085019931525022788634260503865164662627688184221298983570819212290951056061657916313369183137342747543755077463260354670380038541387961853021896206617586920425866729607771110888260179218212698885246782503860895016557420037010178595574019106461218027243623737103295082252168920474071571840373198544903323081051311212246628841012578230274536124407959513561754985305950709965360619593334683790104179065299244056361786475657521523624277479422699056834033588875658095253435146342923533363063352128946886415945692238516744931606391870770303777628406369739864370817207548592306852824134130474790638715738030022733865166220023734789706400798475027561738140118061237730682554088568776613782696823886714230455087683972480797738130427230950320020974050910736055167679580309175333743219874997422615068777398042735217323699879429383728797947096862955442988888656195353145850893073078794774430846245162902911961265027701125404708051985329835577312341988674496881125233886017177070502621393334107770923648700030042288975084028105824290375479587171691910639628108237344604391085410951844257732261169263297915965487141941104190163446193484794350101689087425785304353513172774799277554050256512736280415443520072096484003778287681472465914748218203695469215587426922670819116022234620587335370592493179910862239589615852293649904843250729459405834213611364434732021819143104066168496814302613340802243367060022553068118575296788912726089721)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [29858083932583092084409215837705729,3169281252668745956693143197188,29858083936209869489207703440496133,5199430377267353556949168985606,5546266388730122256313482352135,5159845313771883211573554451976,5397655544949697129464526444041,5556111869978225804651614344714,5516497788721093635854842369547,5556114288125048972284382123533,5159816296010221388152397010447,5278658539781617894542712935952,22068687852418981315028874801878545,36348603708474949819458535864702482,34401264547528721337057643718284819,25962752021863695313028312264906260,24502874146737336648951355551454741,2931508511032147689380639905303,34401432944849288853340232105465368,571202995445037479096795481599764148333117804853809130382188825685170383852176092491472394986691113686554,22068687872975737888951016173573659,19983776343622017019636671540078572498660529692,4536115777825355249546074101279,1269232338635846822229556890971410757991748189237450272,9927211731502641046149705302077698462088148447296591595378874595435275774128106194442815142969079997689927201,1256566527289903074918836802704059186717839609392038828871397075483827832012687103630369350158603290842659,154937015416500935859068806712253161830527730718244,3149775534307570989222649183597665436388229195093361533344884680375964555688711719,330041766593454182076880424,26773830569670458128924066040616489,8762595218031459423623622881809962,41945072953197184699051416328705579,42269591506855611425834572349281836,15745110173908939150254142969809128699843417646,82526172306849838062737803383442974951710696427961879977962603691858791513721502180453348270196849513577970046511,110355506171332270396523925940045996997198638978608,6669938462343471475432667843990904493600036108279608350257,108524213413721982187621044777635611778373124199993,233962301564937288689874613543615075898,135573313086,122688411200,24989711405600417246976269611570755,36348603708474949585266953704740420,388070205934956382462776903,33103021952493062383989320865027657,9927211731502641046149705302129582364433973554446753798950306361227980649269353891399210701775499109695133261,271180036964489387983281088936362645070,34401264581377316174745946485429845,3495972896744041673226151106134,18056804425214931171048890534156407986455794872165559555362525833593602712178195926489718976845399,1481023850745346749501718801246537436632667,23059569502703561583224357057891538744301950565,2703710616775713404783830341223,666201497081010493201385906967459884721904792065017826081350286912063157738177315703435803241910149249990066063545962,1039013191181097849940999799161780471972394165511933955715662955526774416316818356840451970668,3416560507910347503478556733057682376572806856720024777082657825897054900967609968,18056804425214931171066079637136889091020358418563754201071156968395473961949561078051846317577841,126832664939098858635375902675353747552171562932820699045938957958492604464956174725715571,1039013191181097849940999799155195641356278724043788248335867087463062491473762617364749653622,271179956122054274810954279288916678264,1039013191181097849940999745251760968484063941925971367752791881863683247530971765209740777081,1039013191181097849940999907031189436482823570919334833004402641490246396466500284380838532730,1039013191181097849940999907021310382875983186428677459187053036411942606470485774580669912699,1039013191181097849940999745241884325284283958878913168911599877164101447093695535287067121276,1039013191181097849940999745241887137671114576177903781676401608252485571235673394633231472253,1030352308396731115151952229893002943989576385039961882553817277514749724993551704583086299265899181807230,126832664939098858635375902675353747552170101074371444966530784009088395819562734697485951,1030352308396731115151952229893002943908696545038509963169816232253690832972640271315464581822588351059584,126832664939098859739722790440957268924305155532679901468019175893780179616385652412028545,126832664939098859739803670280958720843689156577940960360040087327047801333828963242776194,1039013191181097849940999637395515638452439956041697726218083045640195956230327730743088158339,1039013191181097851750582625599198641856006545222654791752692824162366731961139554196693358212,1039013191181097851750582625618944696543861017728514421943381030222159562348742512556876666501,7339766774710786969747122546115102229596630904343820164725024835324203540030477144765310818018663215592380038,895967623866062862517959295180066190136307483440407734951785035178166142943031052588580112695602553820807,1021393329428019898309479627159200177747642257292312757888441041669113564052009482560633234766873731962504,895967623866062862517959295180066190095860981421452490435615892670906467530555405011306719654493744010889,69149497586994180409217447789436021788540218827027769297712201664503334510566616668000485873424397003764639635082,70348226738662489197495601628809958312736624614161839307616650559755400667990422114165157158978125648228196456075,1030352308396731115151952229893002943976096411706386562656483769971239909656733132371816013025347376682636,69149497586994180409217449281527147823664253360106980107351191897536937330050527709470654828511569559190091765389,150108592584296348863649682004976121538553775414045623380291602546071499594820589317403705838593808014,1021393329428019898309479627159200508937102153390675351857261413254218902295995193052698978144583792629391,8367254154674339006951257105688170570538010968514627628502872746332555333596819846385322136326937622095500944,102285481617,34401264526974473574346326309705363,180786691213895330036846605238414874261,37404526903163830356009870354192022,1481004571746467187767210688394810408146584,13202983128245516506623520665225158532456879770,343610791852814515578132974900399412895,10073617124970952211587221053404118187228990056883839897299254757855665277866291027779719783565422046920218272,1229689590450555689891018194984764387535977931982243332617261807494613711612444760617846351544913235449505,229281494473126435687658218470185339720716359950808154963703897629696404227714088682559141,9809162813379557668365207738423880430771185112591521814182,350924061353539424318362089001740211880,24015403004543193477223899436586666,5159888844695209639769773315755,877108569188086326858592593098039994441630826592665193215326000813,82523071487762040517322514868758116881874195704325182170167989752954211305756309871695228229545277877091248281262,271179956122074826550266030353585804975,5120677323338031513768032310964,188919649393116098157382657616725556586112186685114,1287202231928277182200142455520274339261030427176408765,10073617124970952211587221053315202529773734471893269206305107526449382864226459238118809931567125218129778368,213346448285699800662161996189672773313,2836665593832969145147174658110594685703874,8367254154674339006951257105688169665360079704804179605918749774191174173288390438473303295217109133092624067,4437085405367838472092169279173,244597423605431251003613896115611932358,4565831178013690097371721864906,26773998929515800940641452321511115,25962752021863252519119547878774477,180786690877116401986188154424785016526,42919955717334767729382232634726095,1032592053072122649882017483199952012688261134513225688730609803533139949412748905430088055657959818106775,37403289007864836591444994522912667,87695807911264842593827229884736475957039354353597,126048834611683217695589213691655404500232725573544585384297127835263806632682870070578069934764890059,334986145461866095072833575474259826637,69296079661579811777848960146547663841916832152998128126730289969797792068509199378699867704205445868945785591807]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 28116103266443845372568030224144483159555901760925294822704183588788267130633029220957041194114768971842240460049078965881354579515459272780435754593975702682193657720741336600605698146814767541844453832009957272633405057922835677665935403453387505183465238662213280261353307574013713841822928895837754106271945789734568395090543071389652442885206071330283856693262917690603187756154674652746931567316278419762670645144423293622427336693381385294173846331940921361881489683255304256427350039231746483791375509308325620508204839199790837667220526287218924265231457180599493052410358495936631144608983295037574212102977353200653519175219117412190570489329529772622335452377486904151729105744950911529066450984821498516127283113996519303965580249726346993464132181794585352283833981080962932093337603982559694963792490095467620433039522152212927269368161653489391432532881705390833370497028400102941298667361708385381090916363687877817070884387158201084248511356876460606280564509200776367166461506231471145356519962222104856435712838411450900547157947981779778787812001943311327818952359078895664254297058955168335237979991337253169132896042939144941995163819866825444797952019130412285270906402071713929530074318523019996321493922719678992366764393931547048207733519336314102683228280457870321997987506367626695138701330944701185713097483070060380524448205356512161540257720039829391603654954902108940191357081466788443524383068037174631737686176669469994039906174243543089681095004306861757432875712016368063390722846553298978259885765125250083845465463001065399704577635259295505131475507725972526707768222977744924928170426561278351163968852806208967009278176836452678947443943008262718887561891375699204522267941494765267781704346529834507834502450693731863096172591251650770522411369924090922048712752558489489636094565414799540027227021155722034290073088150505651661928085307043115472161145516983504753113734339939852656351183837296024526082593870550919026141297508881774994745191327370488473621570285262171557809793360016996970975496814352288619319916944505464395611470077780051927789664633454380803391277213375236304574775197743482169920257335580695807725183806095227425419952281354648749609487259717954741415447737510454581314781503891127111755918761490606940317460848234542486241062038583089254514138291273767482401888068818967565501634294463893427119514787426770148254811401155617809888641007511119050377441778095751479543487832794514309646830271365977948861386173330114918660649901973139159779040441008895009664418104088926895115793942067702593903656082818601467392833683153804578942840497652799452652525309618168750077932122105992949406850987337804661339030579563291088917910234343637799598606408809920037807460523718980227544674777047448381863392685082049305886079896132117094955714704238450820827658285341695459676868505253549785871614580586309765530531485929671178486297698283116461328794799705189498304811892707886367496232821803392775655566571447306711888990195983442415235950746207041764900454947467239940668803345282035491335168589434712196772516640318466780605589931536845597138614429879383806656335127227837855893307025535419036826464532599051527775285071107995871386667815216603942101121731853586658898299953543478134639733844628080539076332059960909886147660518963384030933352702247875183042008492307112418171980757945506386053974650)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [334986226591489999765774803113902610451,25962722369331634455210688206870637,334986145461851585602031137876040489143,334986145461851585159093107324897466552,30912175020749988866352323087866130,45369565804848620843755542927788594951670307668062236475298223497633787193602655476398445066090646387124669062255473231042855,1021393329428019898309479627159200177653252822866139816869606769218558846216216801167196072999779338459432,334986226650931676194527776991533078864,126048834611683217695552157504694448729272757126215998191626190169634005153271957666902264821229656546,1053716383477539874763052580695270873411886997142510051,43244315818292581986897891318307300,101247788222589927490035047334935830264785653693106221386996204,33103358707245695955364507380619757,1481023850745019897055898432343699773168110,34753566459996380427636555832741417969961038425321494710163958,42269215117469833962630544577698295,81320617685381837904655325009931569706930101151047462223678503916102687465967265018377332913551579124900304427513,29858083932583091850219831359347195,314022468434755031401639914372040141606021800331807097763984796265238717905226677999274407673184076753901982431943164,314022468434755031401639914372039777355604508007606300364877266855443722453944355723114172958357250709348506455349757,37848026685303149803214395532999202656748848972610710516235257275072405983773469988734540207592157397008935008066304389257726,314022468434755031401639914372040080897618918277773631530800208030272885330012957619914368554046272413143069769177599]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 879510856557273976094267528656027075629710185029678675014042821481330717750198550411355819555796323280540743337891190768751734589275216191431645891144449327793231714270832596259736167568684773522326473065470889201358163550435308086268614279632743062109231478012290214401626856611314223171166811045471544254269986577524814354626143654254025540770445031526550065289017846825429050596193876212874337384490934215865998254421565859331622460736818815041062283634542437256517921037613110661550632174077529142837229595460786206994950186556589428523761569938640148075085798543952045263839599464396625976415329918680603047003516803150498576555104703672157728602521989637714954388562957348225563497400063542055908408565524526203819604513125197803630052487194023560140848581249861486540937405007138825567161431364552595607550835597999809084714500309736144586214899772482896763744867283983463003806301466030807511374012776254003429442665189071992856860332262010791118755423573221999665914577497335269072525057664998766901610311874298013703430446473745677232479316836122839531781580947031215936414679067777931640730015056911926287191247716410336748163101646432004397878712798512952936442106679046477384503905584939643492248543033524605493369498037046492660012980367950185654608162503598804921642316706913422688254861667839758055162771940715688598216392360227429114183815192041614529524044441243537130874035809944273666135616733686574613374338891058489588690681584049315382187719119714962617744686375597131406859270621770423848101619453610918874373278657481598199009600258190535504698592397269877854111114393031824547070457297206086295224682403915502453202298193130444652204957233893390364574882124564006716635806782782009261188639865172781196896803600617067978329005440232163867706901564534076917457821839480106076434347835074454880452687318704653218687116475513864216297966853975716849960115008937725816347462411978124323390406674327603386290398388940356620710608493209024493656706230882421566239029712300868208520050830420084010656583635076653194542246714850903253663315591088946315123538867168055933226926422916266784471699648150601474810915834444024260373385021655046073727385313147092009962340722491585052689595878308554283246054074327727653492719784874827506114722989962997854317196739094117054113653622212561214736878466178280386326207214770142554544736499398603499272420346417669918471720225631803279064134838058141272730323154219074200634075037370042226038714030053740282640824623535459311112735907454742682056630377656039778089079521180094835486837084704608035508931212695332059567487599892970460349216611812849783317843257913123987121148199601527392998868307980900641078983386400481421214084853275352883591048357660426133900922811966907133300312260338286599444757069958135351129641986694644672185320668345555963445299655267354378895770169280656639466705439550865549529938564085480282585969180569174995524278)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37848026685303149803221115314038417265133502392577972628474963549856467655681279062480083185693947679689058446424413466368512,671146738650028855922032073327863372066819893924923132748207677883480306366084715480366351591411998231860103964170766,19960139378827648578792758921861649,40288013329350044785170,281815159004983350592168292084633475605,281815159173344406336611280158658566678,34401264525765547826800286557706780,10293792991558885989736604878838960424106867351552868363465546477054264300671230047962413758531835190014548512,2236792334558721305096997295171152918948332117188690445780371726870438387619320323891390749218,1306795954513762578073499360570786982697513,36348603708474949729382141777058348,334985658654310536576153805993287621165,45600675622578395650610,42269215117471162128203851665414708,1211817838318193487078335610338519760950700154534688903717511816039911401011457300161085812449548583737917,271180037053621070811828468729099590207,289791500822561956476607513468725762626,10073617124970952211587221053315199814681908655313132589131834686550699053949124820921679682498914665666878025,38676474989983216549243145034518880542902984108024333538913995723069114571695820927023744684143292217954185253245398180862538,718420501150006117939008458196370673240250451904010829,5620457525548188950950143414262557164762896974,61332557080120208602788672710291921473289505690987205743679811671588186992612411138142856786541497521199064554073,676029001627746635917906041812326767082799826178433647952057951282586165741515106422363985454660404332422857017268826,47371563053654512605787,159521477319061271096778319979743746652,26044990930723355467575003417418334,18690925577499144318808190511609180198603329959855393701186465632566681603004834913483317617007200,135575280233,312389269266093624316066273632409295466,291120890938976835014587295810262342252,114098477678,33103031854804450847416890883316346,676059213352927876170807226416298671836714933496171224292074269192262480564363324085124282316236647719077975690746491,18418567331989838239479334831397506,159522937652552734017048844186131372679,1306811905249711997063974512504684396714632,159522937652552734017048844186131372681,18724300373940215571797334817226546654586816114548663734189012356045021039999930873467081661520522,33103031852386599208192030580415116,135573838477,1861977714913175865222830144616822869557481960527325975491676809573712074547328873669577841294,30912769235599756369322343726062223,29938936276057447151195979118975634,122688936612,388071239078751689385286312,4199393665450719392253900004010,159520990541230783456688145245712685746,159524560245321026150682770965377063603,69726928154908816433040774086217270527782901320821273782524956669607080813674724993140264448956996282,233962301564917944400967194991364414139,877118411683607419385992169095189061104055598009443464970898610879,330042799611146500409760448,180786690877116401986188172019386981058,42270255077785405874425325301439171,1247607548387978123575477733224788813382973030093860091942055838669147930049387310707147340693262619286213,685905055393542272688752853711830545235899195163284042491653194612815134378331126943257925687690167896779665226242759,11374643312998890359298734724256485501526514382,1306811905006323076987107808373175211170511,2703769857682865580741826779857,426754503997075399563647698,951961242420507967782198916461577852891774069206762686503949523202530148552860195359856774612756075027168,87700089654342960473470415625929112378066974284514,426767639664309891006307049,138253748573827632040485981406441773815,2416733410593332912086616513272,446118420186129790085995257,18824324472457735318339504377699066,18323802805700237898394736572873061711249240162847366001474138049153258372235617927332679650810619,3169277632975053034082530237180,3169281252668854067275066940157,2009142084206316353665429595411869469874942,16855482831515917259223075396197523128820441799531955888901719618749298627553047688400666302520063,13247584645229734153762334567582472138498611968,16458891953818143886143477998843836195359791873,124681802908693835242856399799707079896134755879416627780534714959707720380139055974212159745098685186,69726928154910309495590198122655617541346923268262429676088847095709579412810858931266453075477830403,1747849757902287845664035322620993076206340,16458891953818143886143477998843851591206935301,14318020414761881342623731065165569923802569478,14318020414761881342623731065165554527955426055,10073617124423839124623955548131244779510954508321281914965704942482130170708395720890281502726489534457355016,35537188440981190927180290747734795,1219691643706588112381437673259745670077196,571203542558132592495681259600708750991089853018699467862531367351583326846281877722307618633399088454414,38332820853852479490354404345939333283363012119077306968760258337889226106330841997637767034884619283530497039119,4549891071638355204385110300131858758770989840,9927211731502641046149705484425243299437576465518199662551399512733238808600716809597229975933112694315850515,147926982216576353403117139933901324515184997648667692930311053086729968599448216500226027383277656852,38332820853851932277147117868600894686249953956280105163766439078383346387771720519147091939161013253613863475990,82523071487762040517342886721887627296263546661094667716799114038152125293543217138700150404054490598672312998679,82523071487762040517342886721887627296263546661094667716799114039979091543187639908947322587822934966688252599064,1101598100833398757870815965617958307325277028198357786,3031204434928559205108912494948769018746480730795745595768480114351861510937418523,16458891953820091007365321505732923084446472988,234622372461494951896500310352523795229,2009142086154061569830041111404025210837790,14317862480538446400941813670589425821788773151,4549891071638355204385111628441567045143862048,7798466497908801272071773523653253009441318734298191951055767808212058925477547441271681951071956244033346337,8385602143602259579041656874461793961256024311418341803583658090335705697048417361052887335340710804810275619,69726994941178295285947219989586924171910553312611878952466225275143030196269738999248964037928983344,38332820853851932243760096227549950278374751178244265182613467206520337018884917324923936375387754673556213046066,285804709508811731431063030512051755827,21294430418506025786934206514259845263562551551954648928951092,271179956122053063819099328404272192309,1229735796255615920763281008511300113531965484108553773605623453467269678183768258539082000284125595343672,2297891165050778758643886168891,124955209241139091433233050911838175197901208409143365450038514029576465859210886556521908386978503487,8032388858218151860399957738625857,9927175895586766201278357311442707112563607685438884522421208454648264442672821129529142458021542722756418371,15253321440568736687925327524880864705180669664067278822013693796985816244112963687043900340181832,14986323061078622927625951909875363139531590820323898743359514409214362005772330517263638862764877,18823977806930198898093036393470799,30830500677841897104213321788595024,271180037271510610378452472757127748433,22392612131991309025996220290669394,7798466497361688152505985021370494958329211142760264138963994339651384403780036672365427358722475294511078231,1021393329428019898309479627159200177747642257292312757888441041669113564052009482560633234766873731963736,271180037271496099726842235054797364058,571203542558132594982479626154696082816291252736573227384927269883664743269101297279777464491107639630684,28641139356363991750923367729371997,15578673360393458889242213577300831,38332820853852479490366626561797340193546696787042517422208037797760582424967681120500977482355017833690548312929,25962752094399687247816819125558115,372204042496676520563914927684375878500,24015393153007870083274670648597350,26309973458911816350915357375796114938979361594216,4040897443360881755720910543722,311059148824475478297567515156626938731,271182714549587963953205421798855547756,10000225169259269923215674784754451405123499977230454901339651914995283745831459513921479189865898024950471537,5051103673118555361937637219187,8511596062155553631183547713418903933900436840329535669312542776762077647083013469198333594999679,22342886072019090701120872376674187463290312107376903758983187647006999258578366339977,8511596062155553586716667041531060390391804702600706305801704247956091450864488322493855502343080,25962722369331634527283676212894633,334986226650931676194563805780498979758,8511596062155553586716667041531060390391804702595590782451212675223371200328341869414741454396347,233962301535226727747097546726480321468,21073691127132268202256426677647592859004688622467509295840460908693430107043740542923166517663481477207346837029886487534584,2371654504546916459176174133995289217852018824235104868920080342017405083149736959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 498171043390730107079620517240481049800364571822648644541849046344455950767789807355531488577571315521697679935840020867616412022204037658064077170058370968389365607285328032450841794927078695711532374729450346846609036704713455039574716395890100956666570022591179500839746546932724029217803369483252641578861340005411475030573754611004144375374216672635005685910354320841296251841856504448938510525629845981764922216649580701136408839824613263686391446625020419098892850614650185118690084672376058141405225549107090612977665638110046379659670964541969638816695798248253363241535813862419355863290749412336638856533510476612059258417020143405849023123898549442757464599028595439320626400876596623414560742175583218131281621465045199506473395191238525589603583881434890928889824811146003916387256477322035559942553004542023688481143854165134220652276677577917853427995081104240224688400490607023482489303099078543609394755868267578348296614141409141351177058765574061922074886746594862011235560001504324459034417864901912002765240113020545024104710330401983068196083465257066012676517934774440110305891632231241086442104050136152908705214892749478381094894699409908572461611982954828602507706866365388486273092824375442934624251734549769727345933661327989483937645984211420267024846764547601646566996541729163334635302173156573765280022941996635963881356025872184405589191182604865137375516368053480430994679422173490620435661549577712864431639163635012252991651908414743066820836332751963855994511899797355972990422793163209921186506212406052287823733697809813817897997628329179361934811614817416674702017779744499425716610715074093793132711437757954775611109323303024953514273040508762596442957683908841961196812868050863512595292312141585926192206737170023310750212398020472911740205396547805541084536316860609750645449057077423050736952308638241683681136061382253846330538449294670355292955560630306571418873967698836706480245289340414292916625895606740279344218404643473428755818332068467098871449925026640962935702761870674187767837801549748222188732583684780441878291697499177614592397845857009014227447852312429988716858360646841633272184106815863638637943034127477745193599992711750155624151344077767535786126402653505148618044853285196567689198842194831459231359497625890886811509003671008052006328573587350878668400141939801498809895220561208310655665412803074064563249422226212654013771036428771218455777149518211078311037716790188664865612294323915195554677424498625103661601833853180046790620924469817267246333425764637319441536503239205279224279440476018284348910201997943649760087520087957298146124462369560957998269144208702452792620997864869791862953689194453829403593075270889779962619006758471143638164485892532604906470376123107754273679093006719832366442291501646639045323931273846353160899124174241072552716533864128851344014469076694463224136323032982688065897069803130612151388799122297311803572339754383614221121145378622213558747474112892834632372445137123986174726994080302443529802429316798025431438981305895265479562948584667588034188175980737004889165582160325235177660360159347507506992326703584631695357627632983042051482386986054888505898098767761019501315202677502269511673222144807895226353426612883385078319702361062085682773385841652385261509718613664644766820012692387148357832131165696924850401742159365339575611190389033175902142416476826151584521684930463220495511490107285590106177708272565809242722628156358301628656989770654224407082549291727049682183529628342169939356680425321745635894)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4679299420636222197724618875071613202551525609480584796726657171920017147434683937909439582737861307806096414,2572472061417513217242234178535755327381346873371069013240273838128090915222559072479075646700270701872715696405104139295,6794624082068899688024753666735433501049681583687819186017691314691104,8367254154674339006951257105688170569212713880629745675059884507035498068933771036847529516462547005502561314,3169243775968500050368572726314,271179793743935201531046476143653559339,1229689590383769423895006606456908710985971501421861790335386960530021449709349883272636658208532346608684,281816538674303064078691374547804265517,82523071487762040517322514869486617716457960561067831190884138618193174519554610418849070172285730015976309038127,3763492480381030438511077399605,334985658654310537019091834345407388726,40891863459700450500231559374445625,4679294939232893486452552606002657040052404819454789089233949336818821777321030776933664970272259258055040058,578787013622827500559122600222048633743191477302658730288977900020568986456685692046104387616897792967908132352597051,33103358709663842742498945082858556,334985658654310536871517881755730975805,25963197756447100751516811624717376,34400779250852296318503275804761153,311059554472667551330975994101652659266,32453915510861569230414072198470724,289791906708468739755433353964437281866,233962301564937288689856581540302855243,334985658624599976076242709947388533836,34401432941222658986463332766325843,22068687892321207279888501615795286,334986145461851585454096897308658244695,40891873363221060147331911912823896,343615579333458902830439810956124036185,24345959507878324740522345681914436076372159282675916041358593193660690986508280568923,30830530399281401442425111318010972,199442100288539236274359055829055250999852619230272616447435349682839720576703921112128662,41945241321511058780127383565474978,11107034378591728606936492443453446292455038177,30830530399283615249898735058951525,244597423605431250855913840532782488934,109371047835212751772211828024910558411875339631500930459536446810254941782007888073650002989876256104,233962301564917945138836955728106528116,38332820853851932410646307614386342383052331078533162665169848413794021003695728193552596333426869155300443069814,81927092120364303596864742916434840404560378145706946050537927895332891111904701139470096402171725824776039996792,180786690887019920381739585985157635449,334986226650931676194527796782742379898,80356661767205336419247791762621884832238187176470805066390908,204715715834672573900997509266607873405,84776730046938696971980846140639459486599932550530,69726994941178294982382952688478847202782527592676475620252285389719058491026858955722345850897702275,353595011656118440685056017081438379396,314022468434755028940882557538515464623665857706063801096644177519315658170131054812821916802422564590577174221790598,289791906470745565996116862691509181833,2572472061417513197083709911355518686197070706328074658583709102238233871729713601026637385873978600980644311277500472714,2572472061417513197083709911355518686197070706328074658583708097852862474660419656350317386331053705417192666365746584971,2572472061417513197083709911355518686197070706328074658583709102238233871729713601026637385873978601275954365837332290956,2572472061417513197083709911355518686197070706328074658583709102238233871729713601021320230462305985634392982985067568525,314022468434755028940882557538515464623665857706063801096644054913679501301320758167617522935106825635386370176425358,314022468434755028940882557538515464623665857706063801096644054913679501301320764813757482047809415588020987464097167,2572472061417513197083709911355518686197070706328074658583709102238233871729713601025973177553993613461796412932543847824,314022468434755028940882557538515464623665857706063801096644177519315658170131054813552162781152684828343774061108625,2572472061417513197083709911355518686197070706328074658583709102238233871729713601032619560892118039557475063920634994066,2572472061417513197083709911355518686197070706328074658583708097852862474660419640016763774126007457847009907536765754771,2572472061417513197083709911355518686197070706328074658583708097852862474660419656350317386331053704088991064260834598292,2572472061417513197083709911355518686197070706328074658583708097852862474660419650905799515596035870823358116094730673557,314022468434755028940882557538515464623665857706063801096644177519315658170131054812578527887177121033833145683778966,2572472061417513197083709911355518686197070706328074658583709102238233871729713601026637385873978599652442709172588486039,2572472061417513197083709911355518686197070706328074658583708901370978339355929158281375843228653285705270088428396060056,2572472061417513197083709911355518686197070706328074658583709102238233871729713601024643543880301225843086998582973275545,16718799163748237919385598600036163184277979879041680626384437587531930396333364805860851407275739703055437648780148778646533702244474266,2572472061417513197083709911355518686197070706328074658583709102238233871729713601026637142445443229946041259282688744859,25962752094399687247810222055792028,3356895159907207659100320531535161398466124271103778514478915197083049,4679299420636222197724618875064186224694216527085327807057248378167864880563807774101110566673651487170108858,244597423595542238536909889421744446907,38332820853851932243760082798365409911349936390376331086830909918162903706023067090652187011714390972400205405693,244597423575720690355786571704232746494,2069044408450807221775836602670048843668991]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 145488093932915165845802723201835254168351219497990851353146348280850189064538802352387156733630078823894792416397703258383311761779632681338111811246595090766985340298551742508823514676852330746812982679652940592256993776758693553149487113400645609747531317886827625156320699234222958635189830011896339855415521529775336496654397705237410402012077945247866755894249671592956855321798496356277949551649853107355911471740895398693580218146867276825037366242425312936427664256469722167155341863228952938980506709624006600357311067801021627117283247711492639665866924094049329246224844194946281641001339955134052304631409945435290879781909351424925609147090438258900280631080175621151817856405366105240393625748370795488478463942300886615753662414158851534340782853885774639325363532550266343820239339177875364929477732459391173028131392938624945108825674409506514308563453659417606174781043025448073402501318237037836073760947696466242036498158631029821405466138726452110778991983917242112912068353472721382404850752826246654491220853812364804862614171516837733417675867809090541114857504272838846084412016705580468356721011855384937051549886720076295761843172495991720084181299368392431889479808364436005434860479773664735686595508049241708929745182939326404327869153615201114150914913917772961841597156706484636971173868358915044716160830716858549385568555424440411819357964939900551503253266029240991852860876141989322748139834739011896503418232414614451691590365388290706163347980164936474021045893675133142015891882056957406311949626140580112445316959839590757905061321370121023995631326043685910114435823800263859143104837898903969157722471575048329193831561785961776370406650239015955654969957644534769867188781831858349310931157542905022930530523248199430279945046190009095867113025434423899926829951142594568651089789744018904885680036028013631173398996401336553662135062610338157031639007601929830735140484071522648935190495472155528141984002201460304382741278996551101851610794618651355757438186954980745613382603288277287800714402232550065414690830921120614134776828417401687235747504910122652988970088387501801242686916308657473349783310151819775352693536990269093315015031813082912619597797378500456429294843619055903129317624980580148520102666927597406655480454489373400608080186611170233782039291030184246927178847166390329498895712714515872855726419762124559390952159335336812894496626330888230231557174060239990768219584938694122614048561060753557086684408107353263490914645231828509019006083365341256411166147416755764426102796877361944544359516303062973152832742396515096707605104765976107412461742883851042399848410851576603918130249430733781623014172766878714200291069707693292834904054886489977805348839791097741864766062529356806450812926841648234270761043902121883035338208661695027368469154749114216651842529810343865057392804530224202320326490344548316572155700547740554963762053170243543983353632642666167817487363931539368362259972606672281658673711210389088464253574473204616435512472143115977780930342485883420684829562851632163149683161089519585074012158639979341586220165105308)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [36348603708474949729399737456827910,25962752060549764136460023461879308,271179956122074826550049872969198214669,1305154585060237022967179129531308917505660347863670416,3169277632975053031883506982546,571203542558132592495681015022483670006618228403970679572418014891290041256900137733371515334855877566107,3169263123504034410500541161116,153395109028533883214107701857775918650878654743136540978804796219354028673523709431331488270101421729,25962603507745050016921226989837986,289791906470754029510015992413751484067,281815159173343195934980046854309715629,34400779250852296318503267751665326,37105317155957540550242053860215330726262291711940171769319782182631494105158011564793835202349473838720154185218347454176952,40891863459698679865002054337175228,122767958524508699809030460350979161201450732627385066899108180583069623968670316406844552945323122370,4446988934242293590981405941453,8511587909534767630986422617946444156223425130616312270417819956460316791921924368385154164891342,2971918885239053313052044150624320809925606498646937626980277831339809988561772239,571203542558132592495681015022483670006618228403970679572418014891290041419189129963215827310434345656016,24345959507878324740522345682257721069317946677934381708381346242244565242781439008465,4035079456979229426366314588914101342246680517780271531395673188892906660832454764020871051902539411522333053226489847506,2743954517935775131538355002810738631939936082499552703962774789446050812853411843354325056938514271513362292036612497107,2743954517935775131538355002810738631939936082499552703962774789446050812853411843354325056938525152583770725029439971028,492563410275784842085731761338572123849861378581453061019744262034829275943432663567986798486217887762344200860966613,40888108580347525053297802847783843158780576027923117637079578480810684157213080309744383943335802826917031288534,29858083935002714665163317998558935,22478475410929869877562204183025570872851956387836335750863051075142048258895149820758630866683826579291326956712730470489816,33055370911573847460792849112384318197177565757178090036191363297548576495987703911570520061003208212108024690709668990918361,33055370911573847460792849112384318197177565720122811014148490661313141408049780889207437993092647983680447574823080474812122,22478475410929869877562204183025570872851956387836335750863051075142048258895149820758630866683826573245369621008683471314651,22478475410929869877562204183025570872851956387836335750863051075142048258895149820758630866683826579291326956717129590742748,4035079456979229426366314588914101342246747218547021715526287035112514873994045368203073779380345391687481652796681461469,334955385490206925236615600929045243156730478820746179682955906914801124615889553897426013092609223257078346746535646,2743954517935775131538355002810738631939936082499552703962774789446050812853367225527713980384293171528667521133995728607,334955385490206925236615600929045243156730478820746179682955906914801124615889553897426022996128799634328800270065376,492563410275784842085731761338572123872097078217806436672176877749778875748380915310810588049419976941363769037135586,334955385490206925236615600929045243156730478820746179682955906914804778459283865264684004991531866954386257400143587,38332820853851932243760077824525813552695021789886296806335712932485817459787044392575078426094521744064782638820,3238213283663347478777183281826940123510856331908271266965518181908909146755028235437294536285580434397354300035546848997,2743954517935775131538355002810738631939936082499552703962774789446050812853367225527713980384293171528793635116896329446,15253321440568736747220831410136479540590937738557457978271029925755955161275802447102863448907495,22478475410929869877562204183025570872851956387836335750863051075142048258895149820758630866683826579291326956712730202054376,38332820853851932243760086776951286364637700634977670390594481757753799717530925308470300156442252261350982131433,314022468434755028940882557538515464623677618502721580199223121612714460518074060326869276453950000228496012694626026,492563410275784842085731761338572123872097077665639750881714493581937276046470851353192678321271989986502230688243435,2743954517935775131538355002810738631939936082499552703962774789446050812853367225527713980384287126604421547206815882988,1023633074170197702519733505183324458012839616679506586122409704644335300335326242514930643325018042703597,571202995511827818170477613037433720709522072687352162791559688516015621681800693864351503161751873429230,204452714711857728598559467382701404099810367246133736937491040789512908404264421715351907175302976838528165836624572073210126063,2351494690212958613880894134919931882014085154803106395008551915876079983598122657956556792150724758325322470697682931328719786188528,36175377190621843296873086366920133368953507520242,1414231471828726090639735890383745508650716043638501410047604405514972926249900739208605446311150977296105457684197199470093653876468,18173175325102370145828859976186632312720426855441292133455151124729636217470262187897294132205664791462795953959750542219862845587300085,19262901070472502138069760308280665925357704851856942070315709893516423005142354518993790465687115686205015482582282378854067372835315447,829421885018176231448334187833250445959682079584752934979877215992,10740107713330181976006619842797964572377754238533642810114501813097623193087107232150677427325801414525054815774730996225006554675425613511944937209,1861977714913175865225259559344059394131645134100414065679470202851933987977236782965098028794,116206206342007043249994293172603653602110996015319777112904498763244745262336126352226584556265545467,1263271719916741504847717972698755879935740,184143670566337494036989576667345476590403226729155262471070114407564663722237470514799909567589740954547343264976339748299841277,81927092120364850576419928836740826927178897377892030562652283032171557918134214690259354188318794366601945063167,22478475410929869877562204183359359596886429282069032503433301588495182851450425655590601912754519142145481531680898190253825,5416986618299176601299365083204481392476545594607928605916387013990080577831782611232668879669906948585683934899026894594,233962301564951795799655930492403621649,40891863459696170711403292840468245,5885300754190618167478526868709591219836968913400846458658,8656052692076145239731948247483249339450774459603698687815,1005715116232775268835273966920682954146466310101515283367384561597559213965747541608114637431302269280100,197679069668032291763992129209913217799481965879143,34401432943640362997688000956505967,10275445003178078520911727033581597138421638738844942904837557390918490270499426612535635634656178532796243824,25962752094399687247799226938990451,281816538684193284142797183596667248500,223313615636208995981834138879517136557377231508755214143434622331728445662089859237846901,21073691127132268110509751593824409077326403226239587603117736737610649392418158226235213602375208502420571356661484210986873,1005746011282770171244366305794345932976975870420849723573713282939612668461429843688573423403089931640795,67492398958009507858829839049306278379989875952935673586626910018733567489212736670336477662625504996270534664173,2278311505711486989330887786994950659673276341064846946943369032657230945606780309358953296487119460259547008808670107771923052407544957969269010587435677271662171315101161276873744383]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1012388234738741962739131606192511059663850994609629069351066955317710416812049757332815930012050711843897808721364265942236068476377814059322534904897215911883841195041527299346137450794777761088071381718740353280822615390192829250657367813472858240011008458465541218015842435516383628659369498591992617274396251539204220010709742221046681075946985970987173691843689847161826672598741579507062908254486974476149071990140059136540243156890179075420128696406374438222642007389013101524444605167399758977981705855592815824034093190729090628291373007547869437166860140665310336428009872901757747445573945658334704434924085452454055837139526516823153093675723029390351350269898231983950431382631014529109074486490626126580436273471959761652315488561696525249382465315081894337819935230078409389004526650942561133563968945828620973409567437725635017326202909687575643849592818570439783453008112748910266714803586966494249072953074962699430413660669159522194242383768348558336947854081654527610392485795681686515567364570757018533254008939128383643690958786183517067073593140294604495239962021543586844180729088406241154603081697605145220331107763326614907069899092423524645728966358183475726270408000535354688222850264966828053748114092061562983258314058447328810227186941615814907484792309215550243151550923804755480068920317261332241034961918654045507654506415146436535941586253967550930802224472417180480826181174190306463932270940246077454207791411721095978379725478877685723672176563069525604943110700959281380209421744903768155571624856581296386079230491367508293642514534568227773527321939294079345591061249212067569992804914976287247946511407762970240004502481992276417035878089701671640088993963254366470492616148138671770750651547605015388020645381228573825552646274562857629185088201694150220189996070046805485560022508703805666052580590855653347194489376151056073202204482706091134728437957247423549274775383010353555504392975689246194925365665329767010305777836003500653248617320520210372974875184007893002459885169744420662634542730629180003556391657664922860731723915241530237179286934206583205923553393749559278897341157494785138415911994806893105264743583798388288553109764357627336134065679352945521380910757119659080478841859107912200047642280965693368649123204825317865021178989000366220758144582067701835890135496781626787316760753796357199150984680504471668530676656508231842942583046775557976707869400216410287725918220979869592823921339568316208753876790483850971281462511642104418451155315101932801945127890744464555732695724354108650688894951110544220345099817303559206630174498876989142623724450298500473612814581921843611814564164974963284640283813098192317772460592505440997140814667342248708190921012507827074781392484526588292170103514568985837057002410118230250917675733459486513892288706645339009086741135142421525036130349292237763935820660668031539144159087512024520868495837678013875924546579579520270322814303797135748339722453651728688457170368896188907220858663438890244636387192280515309985099238102361664214747514069835074806928108418932271907187735838231252500340682570026654733067471505954702196)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [122767958524508699808993404164018016681243002979876179536987534260019075654472893782066995055695077549,48253138119926266055959213999315204076630716501299608751617642967535691659972492388446544002270437479625447809200,117291082251855400330199979598382235847565120020670,571203542558132594982479626154695309578044435335694764691770461918238624738865635925251094374532775321879,1747849755630648074998986189429691691475337,395289707478435971530417881082390151795758829578646394893251731190052386078494657646154118198923392870770788578468305,26527443219770142546153884990024733987126824044373426759082724536246962152065193032300038610827847041600518656829793167843797,24345959507878324740571712827747992288936035457426686492501787298223114201159865639382,4526148175439612583568310772183,116206206350159664035912953669626297105391224334705429589251049388677968769392259962085156015098470888,2351441213429307357930233320779173262166978722919807171204177568777473390754889643674442209749880937659674176444988138002602373784044,3238213283663347478777183281957324352746925721815200233460261245124357116721352070559626461844277894943033406559478718965,2356986552817548987649390057400793095654816859464158656466465812769349244176381597331897209114533678288342499597937850690078465171967]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11452008787675616360905337893992314151340208020581452830909892866262119039722211723769950239652159601534905912979082299679825021224005914917984800438934776235684110529208445941997430305342605933020862812760201493437516949523478757011603033874023473622114340683887984342853290046148272272892107579538110652855642361970491935306170818442635120531966294539671573603221968289933401856939232870795267062785389175108114729996401084677806371747833571565636082536855969232820601793425733933822074575846675988870066713845400065818123387104634249930850073766583736341333997391493157704972735257997818549304154419439537132066261238885740312507661077976192579833336398959277992569171961468501587194089396753169058536422581352266340042356678866446267286819517404160480275225362439022396959905253874352782124135515042412231916900434135802211501594316356064309298895642615763222583793656589800767091885331767889042613317012260242970713725893925588269740234438871440362026777863239612526055609661238088114959867485413637493691087476686612322568779656482202204794467180969456640770871727961984898605504943043904191438849114994573249164738589998583123169496434561765656641922665119910621590214858973129396652392365461055565927447319783893781280550089393651798654134648254771395567633645402476325582060574146607014771449625787656582592322688666592052514280557900425897300430932251494185687435103333147616543223003259298350941365477405680659989011369341379295324873408682620526136764442171282008371642306599201465609816791852970225177420984087840431609948960763279398689867864109199436354632030272522896747191981889902444435524180492626646761012446570031441204303198675259107788798361744536343455887135361360989990474099346305013636262291733003421122814581250353082287441441337098455021905476769890853443495340124998669115495516130125986586690566320403554769475838511887124010165237450014890049525883047604825976055584908210883255388276988266094752685295820591656093307990232967169582759468324288872324110725011192343846838222868787298491030891461795053298675655941388445189619324533838354053182050914256360876005812485805814449828642677788210528419255762428497728856301651034968771031708306909625608871204812162049324636736418193201686079609079631747542411959651339708354686170037048520882051399645911272060696934742021710733297157606486917421211288505860825070659072929200459358755920298487525615287747396206390505780847023178912286294246780881771696865176738185690705804907369214978949877002501841523857278108157593262186090469710913114585864216907043295028487196423124723090661514714181449294177319018224199287987320543494702554457927997884692755651276959354863229404381268035996906613886811067130152259641331062860619614678933121210036819548051905266623184675427445007083215846527387847360000136363927476244145722268454490004)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [48253138119926266055959213999315263378463889533415151170773878790967868968100380637347143986134138823888869630538,5890275649405061774409083740387949279005381722491585620337719357007580506422263239688530277648536716210971375,93181836479570497475268013209216162269107357229902,5890275649405061774409083740284183282681742758662257892951941871271619034078699611618849871107564389995225964,395289707478435971530417881082390151892099658069514526015823100582235831029124391541548728797006730868281092306215790,5890275649405061774409083740284183283454913589156137516303299863444711512352602457940679679006894276527367151,8791822607601844046577858930006911989977932115066855204704711814080171238479645685384746375833691071000667094866786700578218180166234624958631355391]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 831691656720371975418333214301623908861759535533414249034770342219254702995370122996848333141471795294160643269806770398538298358041660418553647822899814554746619178397601605919888607365062048768233419380060791518641838544315700055646111540072221507939236732955145482285831059560536474424533314587810207808773241391214398771195063795118070143669789170267623885099880287004595205292717428565113486643551837936037146931943765054881186603959826916438461092909624305406208790042844703220794304240109048579569991173198806172091855396825328986864169391554488311767755926747330007033551596100271218444204573672812601839869840955165601871947127866774910066565142834738763096569021208080940480383194979648485029348590748720282135912820430863191578496068543498545506943265889943175290602346947343347464289121067067110034091727775062374308411776939835473392439105047276964546425259512035041266238987635965179142055277949432757293562749375777177570468705248288987877770588057972225009849095358214888670297658515411792997569740354127850448158383536840751439873852412286665307654332929555065624956253808030264204856429230125246388068280537805366454399541721236550692049458274488662927652950251020758995074193105901498828046677013283327397544400108750799629706647181769641470310046075071694865978117988590809384987626658122100359614720689096027374991207564255137282319715318189461334478680503617904814411965535453349124163833122642767795005743661240395468765255882340511271316910763722282542142370769481433135319161714755375904500869248351318316969873536657584759271197161066027732328119909734784000100418621840073890532678593781661648966660104325279317434573518723949848500829735044501981948778330635908528094161965086166781312507988319083410230273937098089079377081052830938350120895792113702855994680868728518347640742500849476605671813822182678355696392089121847600570601037790688462752290859678268174694275542275717828846028656994108170909788237409614036010547552579163706496426408257012990191960426270414852665022648002819630474098938400189788790899217872408403957777747935872479309313434557794031815862765370758750940768781636080358129923205695712885441449809371866061431358906270844850823853600866180797836545036631220346170808511209086991084109005457618529461821034845914043993989729975180557767593427610069603346686219121660103443904688318606331781189666495827322013529350254317879570210137307301815578337330390249645841888795912490370317710515542567106626070036761140135406800218123022699887271219049702855939512691017588869321510128694721664262557299068007090843167819559258362929206365141286270444703338603950885106147957818632014495244752551536144482808176841444146127777910343291429476407108675626929455011864926964960052026613361075814295404321109127299415043619949010896489455129986965348764635619214617748783460202252157125581501834236043698936675105266188)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [252573197228347327122024266126348166171,18724300373940215631110024492489602982969816118188584283300330797819043767971998960019634577122365,2901992500367765846565114264986868521444414,2482854357028740152465647364524919084033090,1131140821727946039127802382537063656571045683154965627441914983814668031320153306765529149443723083818054,314022468434755028940882598286696600625579487067338423906162794520802882000481772356607111489163247024226944109618249,2384669249873474457298427959759315256142105437657209693651723854662740046713690952974330684555304728322988748045753944228508245009482,38483200975587119827938974717278720202028337674812596551214015337407222846651939213625967497812388394176769795147,38332820853851932243760082798669011213121135376578173420542885941337038442391984084375769405704012293803270579276,4679299420636222197724619482259400782962129014284885754259480714771785776630991297849547819745246026674578509,4679299420636222197724619482222345505044365557135140525161103729713746766955258173168382091455363313966359630,35038548909783731087796197552923420089885137092006239363667412883435300061295702036673403431176358817593967184017486774379599,4679299420636222197724619482222340077069151435187845524914603924277135702846912842718743858394784994410210385,38332820853851932243760082798365454375513749605354973128762058458984454973807411669445974046822924169719150912594,571203542558132592495681089138469026657974421243622869365522905126856134662655706839943708710104547304531,4679299420636222197724619482222345504823455754144508182683602208090707913215475411770084640545200331584283732,233962301564917945138746848550918661206,138078713589839152758080926476109094607366609597311426604780593744888668572899025312877444616114578523,42270492671591704640658542677894236,34401264526974473646414918148334686,34482631928467132635701941041374303,334986226591489999765774822905111913568,157130338400843564443795387540773098955725361030241,153399414377403161298492529323402416654359650819439416107044220725094795335158486034940128303057904738,149014967221904842901463430892742446141295134681917050586336167961924448170087891170946509352323163236,149014967221904842901463430892742446141296139018194712455258381688232161396714467547817623597845226597,523346227616718030611196689604395814097366521025780654762950374181995288992077679140911226890283357959319314866021483,2572472061417513197083709911355518686197070706328074658583708901370978339355929158287358018326028141384390606560405070958,233962301564951795799655928293380367475,38332820853851932243760077824525909893523512482764601201151193188260774883411177298029115266346784096004694189174,53062953329447076506676870261539766308696114361463847846826174877233655743407210480660203180396269818129953170556,4035079456979229426366314588914101342246747214023672198556061770590443806614861156497417229359925543956618053607986668828,60127369418430766856168427897774991578125092063512213215523046154808074473273180901164446038786420665433502885149,101246415106590427622988796318342677286040925285160868466042142,271179956003212031039557772901016675617,1329330868095351024780384990652415315670995665910275769226627059002148179782325898792391356598239982892150546012340111937448327920316936590828834,2572472061417513197083709911355518686197070709042172646417845070951884670718096705672815096705093589818707896881901577507,2572472061417513197083709911355518686197070709042172646417845070951884670718096705672814934406202679348212336507119314212,4952056379684330959547406394661,38332820853851932243760077824525813552693586145759741344805182484580017248696382423623718073763420081555014526246,2572472061417513197083709911355518686197070709042172646417845070951884670718096705672814934396299159033929294307926320423,38332820853851932243760077824525813552693586145759741344805182484580017248696382423584094321099730995724844901672,5255596000918744814445870134954293150330938970795305478585368426350152546827141110938396057577011276848458968956468831529,5406899704712899614621021648938844627342445169593892793790289873022456118429690399686226839995769352909156420439247004970,5366552050367791667907647911876297566806043516580936176402310820576508499335677256020138631350767199292970433377172825387,646477496980450776508696761720805689803142165992219494137371493845890952830874807974316079167396271997145218575082796,656327998529549396311766521745841593254412100809835855804358567196952383273749110627169645731117500907346875572659501,636626995431352156705627001695769786351872231174603132470384420494829522388000505321462512603675043086943561577506094,2572472061417513197083709911355518686197070706328074658583708700528248728523596638897160194374712406793393079774131365167,5376638963954068654585991346141934331940143929834175330749305382477433923778552714257774305806118993392905094567873848624,5366552050367791667907647911876297566806043516580936176402310820576523464381648093409173479874674104329615580323173737777,314022468434755028940882557538515464623665858037374590627178353387681234218517664266701002170249622445120716135310642,314022468434755028940882557538515464623665858037374590627178353387681234218517664266700972459690745757450955070219571,2040857530550633204190074135414366215288379145372012494059865946584415672867043136701656879019738058093227943050074870580224584688948,2572472061417513197083709911355518686197070709042172646417845070951884670718096705672814366419501985891165824446627947829,5336291309608960707872617609079387271403742276821218713361326330031486304684539570591686097161116839776719107505799669046,38332820853851932243760077824525813552693586145759741344805182484580017248696382423623718073763330005164420605239,4679299420636222197724618875064186224694041277558562175879538877512209136803757620053118546448415888907543864,4679299420636222197724618875064186224694041277558562175879538877512209136803757620066417320850063559128884537,314022468434755028940882557538515464623665858037374590627178353387681234218517664266701031894111701149367789831693626,655096685835912068836382801742712105323003358957660773834264221758280156885650430427238228279661747129565699756893499,21073691127132268110509751593824409077326403226239587603117741674526497234797729509660957985409137100092716787271726350312764,2572472061417513197083709911355518686197070706328074658583708700503722806982144715534784910328263806163661728190835041597,172635677713467540361295885056609559161457895229354701644740499354508649436072169441997300214839031257468726849989064558538499390,21073691127132268110509751593824409077326403226239587603117736737610649392418157334161842206294472291779160225190976176629055,38332820853851932243760077824525813552693586145759741344805182484580017248696382423643521487614689451652461733184,314022468434755028940882557538515464623665858037374590627178353417613519304716384842710195711945218225574334146127169,79967857157704109965378759978358411294311933466508033520017722538702425237612675289736179646634702569178180724034,636626995431352156705627001695769786351872231174603132470384420503810085466133718499418346375180764154283429231437123,21073691127132268110509751593824409077326403226239587603117736737610649392418157334129170446528628613297563716982994924315972,38332820853851932243760077824525813552693586145759741344805182484580017248696382423623704774989018433884793185605,314022468434755028940882557538515464623665858037374590627178353387681234218517664266701061601045571319687726495802694,4679299420636222197724618875064186224694041277558562175879538877512209136803757620065208395030448929954178375,4679299420636222197724618875064186224694041277558562175879538877512209136803757620062790543301143281010845000,314022468434755028940882557538515464623665858037374590627178353387681234218517664266701061595000941969408603443012937,172635677713467540361295885056609559161457895229354701644851116030495920449094284509092902026903364897010295454447558096400262480,23487484783751077087626176560993205410446265050442330062755815067401633758661458028877129241524127358366682044416310637947256227483460948,24345959507878324848429600046481126638973675302678547060828842995832366683680232875351,24345959507878324848429600046554698402671995959831550944803793829128594096452556727644,9048524186843715864454692254182913133136835136427309475168,2572472061417513197083709911355518686197070706328074658583709102238233871729713601032619560971351038217577568419159582051,7358114763638707541840009113210822681390782820003884706789824188180017417370824698456262700318654860311504319,60279455907613826560064918603323864580460877652379564747595185787383357187184038643425100491811123678092691285461,60277676143728292182753354654876609656794210976460679724007795032280124662347216241664072380013178497694106232291,1633829685563713423562862601076831161067025792983659944193104602209530845565823355776133768685,271466519819654172964141781205445524734670337503797687302087644562379066867498975246146880736608589272432994159589077327982732799]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 19911715696422130807949073287664142605150318959018352288995865991539842525243339662366063723296078341126858851062049760189037818438299543857434503653455078236899472477927786431749219017126766772056594891646138244572159465121667944230041958382009418019008619176844956674889742278619060732799779226689104554838582899530079831301998981600420564559973611556044557357183274310561448177509965617519118946138898110497660463995859068762412384985163158247518856117957479267425788144186475313687461210474731147058294633636231829168505793264982748501398126660609393569806971443040058685993960506438740289417392500804097620879988480142860575481656112720086964719261492500216797319027825869798165585082878569337628236849200994462696295751349529002575989480759691187692170541421444117121366467563769357732453097591309211324201164134198528224681629637966222741982071099963246671788655447277858034883677004463945794278213588458186797466560589752108393370838304655678631292472576162312190636848997973725340608886189474268165013793878509259352267275430363935275315937216867102066536060251940715534523908988367497902763863713037656148883635802751298016677794146792682101116961464237600815431678848437771372216817796800631348460695170321813242872194431586231640651641298927756125515326151415096669775818249372934061462949063538540517132940058059591295374541204426762652453489063685665741729146093340027590359401698847971636047151265993105373688704564111787655376824195526562324655128634682918872221124144159381452638053068392896415138387682651543549526302759872216455307430364218020685013812233742409095992067264148183698283524040734662654477754871981556410885674619603651949665384388209020103057904793482822232869832048721944377238443417791873160532488494056421159307823312176827098594460363704661626756942110769038183705025118282665791937091724498539311966028050274265014667274884697700926449014071747280428724900287064660930053018967247076586491445145875857983600327529199629959673548284446996236384806602841393575824923244514816552400315939055679633770431118183963341202040578281688802133597514262427967947444931247330372640773725915499609472234774971583445106391002348699541058597720785347064733472667686475540477146161426158930231793336832430002533913300094320384182670397465653475264444319200524896290702849990869001715323600174523814181642674671268540335113907551778611784089220241334096193587980008417101787881977316920790672611053239371626696263340617205343562730982889609352447622159803161219933069811608926150233922136045412677506321479469298875039747417434823608845229133451203629430504297388059241461315928355002451203481102624295700821297821290416695353301544877561598736145399643778879374286528952790394631812320285743092383572627117540340078739071661953922885717821643101324342004909486964078835577532121124688361147027926832232180386839145248691547363501828542074722629789803616931305737053550489960314263567613196910419305761446257900933861808774955758862033629319018906146902358599317369090480157518363192511270919074918539067690258689760876144450919473240799896880271041644962398178671203104802422588446487534164499848927840315787988)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3722385135804642839337668126577504850736900235060942405777371469321047355091778397300199117302673156631043668172368619158,5366552050367791667907647911876297566806043516580936176402310820576523465112443524466021037083454214031091710126412899991,1220730611481844473048788425857967481937658686109571492875759979690240185351722532303531529696517700363928,109644454175810628262758390801312288489123986394516904918432910621559357659276638242725915993556756317,18057492955311600712533119580621050415154592792712658958765805929064964726093798645958909298648929,22149352037469993207145076353443685,40891863459698679828946869039146855,194391894559936296615248926689801812174572970157928,41038415305645050379882729605978360741197600448587566283476998576503146212674636289784766398913366748359225878395,41038415305645050379882729606585518880573755454281100321776347076611421563083302920938210656043588902136108394495]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 20097968187682045280817584779301076871494852804915581486333869680011085691135397443349990688661355118605659683436178715550501336813137938925334292015119354966723994894427366874704530497093254841646137445854549565294332675169384867202297107959879427838521948969541695185476455762452431334248290540277483578593182886178300405350957277503130387463505718879494061973151918254570331709132499439849551757346985545901429349634685569989616511216940107329992729962667092771098298542907115957089125725802857945406953218993320000088679084716749445592782544455269464121419968278129571842342600266362197353310248529170254917400534399813677944072387676056417755130465096226258419438105626706094271991411386797242227191135502635983362235805473187539516520581211938628108259150566526241487330939708757435987048613491314423650743198774664184439486862065455342058881048992906461800137091085276596432625759540710978066149611241107819791998584413823816025477033813815156653683367399588612192607432237425989936487474536725600064589812200324032772733226274952806953305609342160331083532173852976817145640210214151314531313179594888792474726199618563152681007031348847638161608019682493341798152327280633123098006873714057905132062919126170603739779970298090381265622995074189335501906776470913941654978463800699920127685859634043467582780233017496420975428210626335992592816315445462548938729858637140607561377334237944019122517353414988647992839013591898581313478594941328088797864733198868679586673971593253104327823020316622854034873450953621369862346586986137938092383949911272734294169916796020611826805624121285497459193783314293005367708490126137642944859868495138052985112481129110726242054113376063221738986845280292256728881126222804130576899610042351427018522527990605606444768824061289916585400656676268756676496171448382444143177260176052800496172720105126595548311853114956158960471511110918205711092121368276806907365239594682351734249165854732403899648430464756200408828118188561191240941731803025357067219317455566260985244438750361319340872507921602289280893951344930288049321573919124456405511939885230861779240204970099115908702677368755124830674858211602171689147934141426075006861410898793366094082649483037698115609903915786829561522260776718124254327984374884304075335604423013220105940415675976459164501196443590146860139311972053000622901802682704734170045988988403166692451932664615423836268516965878160343713270003259915443144894713861464547736219193643582040877765259446557173995023422644421340784600078002923843950298356301889674266208355019247152710000627403619777185900969431756868745911566807883699392029096068901930425859793664050528606072607721661070664952919325713034763899244263324422617896353840054342756982512658926065290547573166704165305969378648067407227968692764092617168460125045643542781)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [38332820853851932243760077824525813552693586145759741344805182484580017248696382423475147133243328769073111738372,611520041609481727777164125531589399703333072897847344624603798888448898433733619475658384695848343808089,314022468434755028940882557538515464623665857706063801096644177519315658170131054813552162781152684828343773792675942,111831704900593640187130893029865607937130065270419625273903056388098294637340951173124520025798387818,5009572180864874313950528516428896347726288507602673379123089242750417671274817251091088987058171226697607279,314022468434755028940882557538515464623665857706063801096644054913679501301320764814487797351180407803659057461569649,5009572180864874313953512638202304266149650255141163272746426669242670051240375336959890625548157858917492863,611520041609481727777164125531589399703333072897847344624603798888448898920541165363929423439189132814540,5009572180864874313950528516354780362369704533179165447164754320494173379292459228768854852165264607725857128,41038415305645050379882729605978360728532619535803723343173679371225070954729615086206095424833282815538204092835,2754041431522052118216698437076375397074036483991995200530666973564407455403765718207545110886495814649959815639524813224,5009572180864874313950528516354780362369704533179165447164754320494173379292459228768851900452025633574332905,12403099964765621296094634223120180789095427660348601687484003886356791975312097879657935022309995443568750008369460682541677450016958965,2754041431522052118216698437076375397074036483991995200530666973785092799964624871623285217678974325612130560159986592250,23850909691238103419746287281573926460068250625642144985571395385176625424073829641102107565442785415877368320716725285422309709006875135]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1105694996732721444816847256001775118412231134166781654203244029061725089146989131740171845321349403586683343988600748153801434301605467118260046254845321893475520781134742983255409613498778362172263972685551273554681463862625748573912085707860689528059202864088691181385565180859609832776153572990366186271748184924507650778505792753122138689502174109081349066070636580966405679584225200592925567980922938591084483905463014845047008352030775097633657804311192071260349635525265008485230580747507903140143070606875816349031290838712155107660048938887424732170244787033366749965325362933490162572609121924337094899352117509601138329686171276413916775650947813064241945161333800028132983305079146372183503317263251273078965659624883214485999269829850698345519482968557752010020905389842901751478771317342004132755358969831034509461655930582182108551098409524033590763199696686112616361758022634504191384999024334574251832231319113491866862692735114824752487706727195384004517221281577797877241197303583310166190336006450164994093668806455430811610384222393337847405335992503465721374254192410133860258989201819321761807897240338595959888387113340949549147910140267843514597777259181627444640317454431508769760897783620346311949070778993609424653423699069901246475540381433656954013754081988183287961123254027807769533673028628520381891111233228737395176032815101764177373180827080404649988577448720330854136656439777666849838815433052746124578002869247236691251238562197892265538006202249868094853325254277461481585683662504901062110742274229719231273266533306792661564127227951297507018717021881530122856700593243824033598058534054541258256574675102258983967272956494934772007656605781831489885736169348596452226068032925299773783137676749230073958873793173939495482884158320250386816655598717749565572485290341874813640189452692371804637192286727561097162781059227841455572077534147114305439965356938035687681080671534349707828274180096135865005219602431415735417959396928127424884875287128779563122348270791493734884874907935413745425344778210564254796539998192799602944081518937232356559641205620522375262237714559120285415526353370496368405823150044612287995075306941495410982416089639534194240151744272778989631157787888640560262874187543707475614113075630219578336163851707531765062434227024252436887610396516363474286179404516728970196987078088893916955061726282923786987924349627600847308681044976255855265109383704646975255114831072894861422199806678762972825468358467291660981289784434536214562016054701257583466799122492674477393090063044201845815184266071206551820116548783029162825651063670013788600973357118831619268223270418157673535305540698318226573104884809175350622041694378771631016835750955883753135384963841630768910693495593527158779894225176242000091352563666327426979423326046)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2867113099398636032344441562289005158912437400299390031996541371727925938112387954870502794633179230271080759722671238632335588043356,19807769468527116533923375362636261114815587923119850791306100698864813403885455441692928835562897222352235542995200909427739491007834720,2572472061417513197083709911355518686197167050774295184992035812251356860564062702197711733506894473225747861936288148065,314022468434755028940882659395288606515216484609792597767944298144751431140397412050187402324049903734347019071892066,314022468434755028940882557538515464623677618502721580199223121612714460518074060326869078367825612715171815568288356,2572472061417513197083709911355518686197167050774295184992035812251356860564062702197711733506894473225747866335408400997,314022468434755028940882557538515464623677618502721580199223121612714460473456233715792524140680703774426985771674214,314022468434755028940882557538515464623677618502721580199223121612714460518074060326869078378706683123604808395762279,38332820853851932243760077824525813552695021789883005395412978712489558163263700404749926087440310222008828930665,314022468434755028940882557538515464623677618502721580199223121612714460473456233715792524146725628020400912951519850,287035709996602107966749037207114881061337757902469439230371043673778375677553206293495624450162541575138204039429391803385752171,38332820853851932243760077824525813552695021789883005395412978712489558163263700404759829607016687472462352460396,38332820853851932243760086776951286364637700634977670390594481757753799717530925308470300156442252261350982134381,38332820853851932243760086776951308600337336988353322823210196707353604665782668132259863358531431280919158303342,314022468434755028940882557538515464623677618502721580199223121612714460473456233715792524146725628146514895852120687,21073691127132268110509758429316757564060237076483122789380452678972564295638935512671754322857209711766935281912242231159408,2207217712197882095764778986518953879392838258340626417896145213654014635314104742517864361575652443732913803096093881497804871936625,38332820853851932243760086776951308600336784821667532360826028865753902755718710514350135210544476419380809411186,4679299420636222197724619967963677307618811459224525416397283583523430339204748493751680136341867815967500915,124681802908693835242856399799707052936188088728776833113965642844047659205825347799092645871608048244,407602834414809246284255081113685031109846246665022723712934965082651264591172968642617089997156470924755036383849079,2572472061417513197083710745766205757331571908750381226835490207064282897162002332218819433751549901982193854178912217720,1306811905006323084240662708046551749929593,2297891170954205177217217211002,75498940026934315356112264321535493856744372854554272135203718676147676408419566263084748500075749264985367500050638845965430359868973527585083644553853,28559851261624356414425208422181505,314022468434755028940882557538515464623665858037374590627178353387681234218517664266700972459688679595994118556330627,4679299420636222197724618875064186224694041277558562175879538877512209136803757620073670875767751334177122950,30659633407611944221010596879262518015328298709100743258024711082458738529519214701195,334985658624599975632998432414508001932,40891804018022546440055358974864013,251163716875157047942495037388645456685138988303052321209116156889657586575364842065406609,1131140821727946039127620034992226307116060931455276096081734870432712502686682459016216370843196432231062,233962301564951795799764016896077212312,314022468434755028940882557538515464623677618502721580199223121612714460518074060326869078367825612841281400959249050,244597423605445758850868602078216366780,4679299420636222197724619482259400782630602546826318284017789355661225051030233160317572465684172411907451653,40891863459698679828973265371278094,38332820853851932243760077824525813552693586145759741344805182484580017248696382423554380132789037123097011006235,379097008434207289151948820851865905219499165756708253164014810951537142919175717596091982569888282188817632637780537925921319716,69726994941178294982382951783853150013211280384180439952075225542366092257495478008479577783423576870,2057533168641286529507030588074172318319804961978445404231042878565428345264160947493327874862,38332820853851932243760082301042158663892388157049701911136306528995430928160883648509243811922591130466002250645,38332820853851932243760077824525813552695021789883005395412978712489558163263700404749926086702404430263427902358,4679299420636222197724618875116077364156060383082369267087895596828529592999136453037528933313065105846545350,4679299420636222197724619421513941718143536398456448451932069688197573754589232579743468402064795106220813310,2107401603209532760819956075833800224170853635180849951831209221860839682364119408351419717170725854848091834178305097207775441824767]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1440373303623163654927997096210763937609355156093176905867672775232297009442658776427030278423062157665051355293157096086521035213744174372117706467246065891278202393798682478060513114113648181967858895384964348687617986692018724718641251297027660749460997272541697412928396394220420251007439112073656681382281248750876056943322564120767452542087187643319527676118027898819472955261260986386722631251470703346214680540237847000380017615202811511371167424723036638396001077254413862026455024486695457417981196895339476474787852472764902134514986532173400265362593805644832967815370842719338690541852180852624427778547531168697198796430503443568261415670671321419220250079224460388879312599377843764343997366194119868273238315113521934578989244058771097155188009182436719541989650877120925954557315014016131824214986748326659868387743453220779081094574526578351109543979426794938812263812393907010430088315819191357518047808178487551803443267232830005619642084872033914294422843307054532683395085788857795286944843266066500394923490538626126521428471230410233152534943388301922331079956780327825805942789027139622356806663648026560048918805290386362362003320800966566605535219017108092828917621100471029483325582521346803729746150004830861152911017812726645690622610973900596559603984016344696208950062628976571363111781948660906988733157097945329927452934030632935179338442599363408963123130174098580773299227300749245426137203967502165273189574655406553344866027834410180620508048555685993262897725324227202998795626338608466852031630907400934025081771057962084877548707333341068845112111277337206176476195909302838016160292465418982116290587206831899335017471528162642110188997126121252045473426418892330271407397556937758110751930868922997058346942689373336861175410198195227390253257663428288007990415868918151726542528267118677637608662954968198285677685476459571709427590161800219000405732808303537295235386716025097801307213963672462612187056246451914624066906268842700986626860577959052954338564138109101732485417065501831676661531732651899808378552785434700815648266134397195597415896278829901777515494043807368663490573723377805291204453584652289292649263039527420217253477753288958168936397599503729515990249707376483884923042678388454976109617796457688170663722521658774861141577640749430326781782170321801583829110327027783030000916740147357414140235843239004486231511570433758130507167861940015587804867043984066633461635406381370074678711089619294244491306170341838869921392084578650180951286174282697209531841645157638297788770211732552760426586843242201586650234900915282022070685863130078387442672414668904294616026212789408120095884837862204528074363066679819169063077987376923808513124505478951582768248510213082039582199267081022556518412276398589488735620116920944397023449984704212644483832954672522300895521232016624143973132466801572379701946230576614854169826490244945979164559062483480774800336129309764727498467728746482539046597823132469428515971520786556992513458914536868904)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4679299420636222197724618875064198889674954084440976884948393630263861438065306799617720329434026035638283266,571203542558132592495681015022483670006619875113878659532033146869380459636202529568225106040025117731843,571203542558132592495681015028818037616706589731734529673815380445008696290868330196971855414231480511514,3560994518424211052484173178327316607802069556011924206069350601476490099507178002592611281999818763311536963039663336485,571203542558132592495681089138469026590571259147404880195217529378109897566430266168467065656727262309414,65538411529141678613266533405670464520445426570565419617706409557131337285342211186105537512779395059832710081581,3560994518424211052484173178327316608591293623009115936225455259537256878715725822635846282722662122396109015213488057393,314022468434755028940882557538515464623677618502721580199223121612714460518074060326869108094103329251189924284181556,571203542558132592495681015022485216024774666903776254360350551763561898162289302044279103565461647895608,38332820853851932243760077824525813552693586145759741344805182484580017248696382423584094321099640903940819758138,3147431061386854598672092373436209237303952600868322220063462734838827968834326526719693950662576167060149999069835668548,620619930414066899525805527884876303594516012184572516482843600818048038986337269848700058948772901085622569076370501,3742631031202629909791332626842147524596971516581441221226907510496479779445189702,30831689111159943445793494357421136,349989392016435062542046089146607075062553393591234134765202804166006584242234857772278173172995511507700288052083876040911465555,257251172266788667092279794413305691427106156638287347635645656965434531538585801078133553673572959563067722667865127965354470486,314022468434755028940882659395288788736764149017340071059909122376877268199959200430080468962292026651207480920616024,3253525246264206300322168786165449801824759101353775478724238675647054719846100057,4679299420636222197724618875064186224694041277558562175879538877512209136803757620073670875677659550151978074,314022468434755028940882594210137424616403624318862811684612272533978386775415862782213281746517008425944912874286174,233962301564917945138746883744417688672,6991154985080296099982277769895783479217936683820560338074031077724474740909596684917089517189411047997549667,38332820853851932243760077824525813552693586145759741344805182484580017248696382423554380132789127214881036151908,94907467507473811418975977177408506923027022797009975306246746539541300451817285529247004449308832661990472818822950455384426156561277234280,571203542558132592495681266995118095108247430957788512293416969009714205019134039874304058936600280804457,571203542558132592495681015022483670006606710675685578818948338230429477746872017050749288955420120034410,571203542558132592495681015022483670006606710273951067754200769344938954661581366420198540509721911209067,69726994941178294982382967162490001844268485077201886418437987304785930662882889498939953834386107500,571203542558132595479802862537340088647318090045324751178568284331341492047803129797592960926658240556141,4599946617810740680354914039682343446036262575017258757115705988166464677897449758936934151001110174620859728940457110639,4599946617810740680353546907822365199976542564364695058329737814244487978382971565044641192417384294585722174185903598704,571203542558132592495681267022257970545301714977740440547834158542362725298648564651903163247575588514929,4734153542523806885155684461682,4679299420636222197724620817925781818642409405532564526077830221600201515965338524769229546580210842710682739,571203542558132595480045718418040196263055767780426662995844232996422260778870731200485181825247485209716,571203542558132595479924301612276088196123301411250193064179082568981502058792492924876500307422159678581,4679299420636222214022401144805111381697430762589975493136301489717252199557431801922320562448381159038626936,5538029581334500441439486294436942339890291303484811466738656736272356326771812946925303833602235212432723663084215970938,69726928154911801647558042186697998226448908903839038466737132997563528043996113400273297652432940156,620619930414066900619697909027724780617320838555333933927445820053027679382603994668162218279834541338160215288294527,4115774765669445319793062063067728887292498592285166508066182066760313354793147896645199604809180355164252952763813702784,571203542558132592495681237365009114637691162115621905197643759623587902811459100045829459220825259486337,571203542558132592495681118781243871343517287983458679043399779053152786828630768107495031916397924035714,571203542558132593490509916910859384119455936157001736412340915561513680383461495023700617093473265364099,4679299420636222197724618875064198890227120765293720246493863530523855046489844396988561731531022678049795204,4679299420636222197724618875086434589863474140946152862208813130328803298232668186551763820710042246225964165,571203542558132592495681207709568405602355375696382232104198423677444148552327854194224040667870740458630,561516921119475180707386967734661065115854760513943881076374149448098127338555052179342059069769179075698334625803399,68544546035092185144944698209797485876011038152756990291303456117633518816957923734744483935688885378047377779850,1287202231928190060609533545608692874182551383590775947,21073691127132268128864470966499337913086646510033536542104666319817613484944686660292426080405450891732644366001930456116364,8511587909534949889592078709920932647614771372897184734417766793213063639386332569151519080230029,38332820853851932243760094238317705631416525267141970911764115778728485533802694027944831471153239522215553248398,21073691127132568962506613006767322475077177119882168371538181353512070168611367853181092090046225512650338163831361943743632,562748233813112508182770687737788610267204538589560016407869250416516217329049548865767599888388601937282186082364567,38674346646290960625305202444746641173676825084843997578583576039234522164391963278202417212786423621815020714953471300840601,1039012195988130803472674097552954369780967338144288957761545521783796288723539299217129778330,269435755883530529268161497377801219581710544004559946784549800130087032820003144804411394355234516153295551338357499830506466459,75759268849373400954552967410610935105001943947228614233364172323349258305435584573854057586624254798906800581789,2572472061417513208283255209796005060146468254242518060671969527100871331701427684439207854875873459421521409623223020706,4115774765669445319793062063067714464918583411162720432938812383921088682790482980624528360325787088789118880740007849123,68544546035092185144944698209797471054623615776283978082889930329319158025852501959205540037871874593657827994788,621851243107704227001022361674628205253215240887293099809127243286747123086112748484125589344284925725493913924512933,172635677713467540361295958970920982265285351803588615909000053886819907508664275544744554743304571894661748952585979999767604390,33799058876462877134624953378385227650936396218765544277137445259923247472145829414070625665895589964609664069556602604203176,172635677713467540361295887299089232575550614268992482563726507447762981951669967109698614224964001783706461379625218065257573545,4115774765669445319793062063071788536871252383335257324299176094669979559156265161300227136174668492732309755518888553643,38332820853851932243760077824525813552693586145759741344805182484580017248696382423554380132789127214881036151980,38332820853851932243760077824950905767166446658210769035984040727392348078201187213224423222973201136829660769453,4620120444983294653710233776321040185833773019205949088913628217774521937624532693159666925568659197774727551084365196463,314022468434755028940882659395288606478161205918952661708926433746234002960066477817351290970360666017741804633435314,52175932043620179646920044891651898844536460419965244804447928740306273342555971958071143420431758419310531894550949041922158661719432623611513145502912,334986145461851585454457205078378687681,3268310416200407090720854355139,636933895810607692504242874393380071397989353936634198963755971507078295739054426842183260514378956416210795897630092208963170932329432026067419358071729356,2572472061417513208283255209710449549140434671766799781388487231090030872379027217803269417728973079427554189200662310094,169496773040419880234750055965439306964,11374735894397386297235991329865087251144682712,314022468434755028940882691993335997813441139846263302321648369501518911005718464396869683191074857975917682056342751,55317554208909956405450771634457529866737124648783618320630679363038825823620768213935802130873325569598910737636,4679299420636222197724618875071613201888930964039718008844559439989855565903187384396948985027952754655603942,3437802977303175876406784957003675423950761628610359211164620425276649,1414231471828726096796751031056384586179176950967986149225026643120515075447523236542797527542836664957261243695734600594131393817835,137809479518555691643499157104074267919956560371378415474090210535388900673014595880876731122571357426,291121297052634362819298852684756266227,2384868324317068057382035075080322258152692,166838073610385769698006578824107371765,291121297022954025907383813948183522550,2572472061417513197083709911355518686197070706328074658583708700503722806982144715529467917156050097741521467129081212151,1619388766311207386306494432378309229601347349785324794,751348862987052308623658540270199977752219642612755708,636933895810607692504470083586168647570705423038662122429022469941416851263562759030111586087159679870611604093952866218052582980609723247953112944632507645,1414231471828726090639735890383745508650663077718873715873714170712116755027472784596502046992815818659925028801364653345726493994238,34888101785837406778305325367274753,21073691127132268110509751593824409077326403226239587603117736737610919120614278496266775017983647303449483134091191027608834,308304421641780211169570051,172635677713467540361295952258522014407878589065163550326833787357397393943358079783130600209248783808428173710551691264169979144,30659633407611944221059964024924428735523857684346139936570177629874553128076793261321,314022468434755030308014551962131216124854851125323194102721976747713650293556293286954610278693323769480109285813530,522114914923080701495107927634515447755614217693172941019361379034385926001285544328713466046975836416638396313742626,4679299420636222197724618875064198889674954061401502479210721892390125872197565587007826990261273609778605364,4679299420636222197724619360805532501721892822469171602089290335515048840105476662237987766063965093480213831,38332820853851932243760077824525917304217223859730608408900731349293895927433445394093050210551656351271179365728,314022468434755028940882557540008527202739908092966332317158867329654170747331080855838110183048374163845595653058005,94907467507477873112162654929343062207415150523655503493280213098189531296933910348128976546030893932215713743055719162483734848900905938424,136959630461098288813875915307799364544060689553177651507280322681790405218111855280069201140833144572491747952739745189182843517676034305535]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1520855041319475040122353228608628029001536311641308986393850541876490090437940298654210252129082992209072397189119007458621174974089445252165439808123721053677101122656515428348394537462731031784800280318308745843279128485371063279069043991068435562156471562822229680144678217566816788284850221265360214645215815836875165546227805132388233704884712220286215949706930545778053379968880973189337877241393387506073120425462005618815638762194255686190475796864862982046363780026406567255108254690255681046587316133564084701751701299226353874531671656020507814727565561361583203027811271895364979753671407511989450421001844061171514631208124967710753026708333792163653221982564985996249400181369894544330471856505080418188590296836921398099005477842511077330590128894238738939490221827555145397431663261199749417734049409190939663154304430462535404174373353716444758203500853494891310880724503145632595613965176035445974643281566039445513970857999107222065089609860196717247714815264399567197785256238959420848142573545098391730588514947775546932928001315850532181805646496749345178852432204208605214799765411454521864098429089822483433794762066222406129518449484565945091637956857945063855945332859679273051702558324919755777399909598326765401087348700445255690012161988426633269053386765600623501854624988413406295234166674975012197215758085352496324148049324728152766606938583571919779843759921473764158888468325733123837415132412463033336697451777281940779120311053908654065995378416086868763125938763643804835321042720935614116868824396767178359852999026295526707956597163032890793200627553826940859475576638296682737424262428379358112122688296472013081684387582013210104742256201410275650894497551761001653506194155344215471416025388042153356435104416493384275933160850461556722229748178690283555131022187558544824469758228128596350761757317661774638268752114309480301591132207587043690168314285299160647015603411780476149319436569532648549306173970268651963853058250530136879142284877080211366950471312981239608467812815492207847289584008856309801970507235220468146967314821931252289778905188724685943398401946807218165656384687211157908930206291302339645114935023949331334248492206071514633799344593279236529372925052517638875495857890494400674055633156733919081636024351061865449716435479502348353961975041469344983462609853992919441834672652644419825039790206001133397850019915156669455058940882715138550076754459357867042608331608758984019199654869542879648489232033590509516006531190513441244826073851274655601381618906898204441535426019902961512514108794014387257870973880200210173723248726962721224506308928577112198426018130791434533708502083775518492513248097733967568793445218344399660628710592789522890655606760856603222674572272934788695837208134110892143079691694496992713863241898623651089211664690604388546890262253096025248545409915085858929302143694333500391620070543756396286970737373763967065176321222857793229350156317592764275949074467289649231125672342059150610061473376081444632219190808100560254361214637104537991870168520688473680891527338808012736878450391704007718474143738204221704061944341579777171945957679253288090339871174668859954770992787389810680209072218264139563965468192966678263586511089777337683266344737058937577001640020626008767311405498712984814808644667369040953410354686394700125506636300556894360631634956381768304231017421230347799432432807750511228244931200855488662032472234067985694460043310690672)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28641188873965563040007191218531879,61480129946108494795432768720432809516643733648851999744232257142686937246606090969194637961948376261051778444858,69726994941178294982382936404111776123852152788021596906774325333717601549681386679063224278270979782,38332820853851932243760077824525813552695021789883005395412978712489558163263700404809347208588102683457512124111,394959664512602225719701205944706269639090707775371130119502540501,11585384217220924134520716414023643206866231932673013480437469200571850484338007221635142691648572138217837535135681089823354541454765861,172635677713467540361295958977756641475532077503724925984692539788237048408786617826464877970994514697146006796168413430616797047,21073691127132268110509759797182895679474863143965699056378044118038252597775985120440834423845424527128470100919029348806552,38332820853851932243760092745376573018571617899733498659659678674796298420961660569047986503579563309460076212130,172635677713467540361295950012215486640178234700398270061713317857803477579115759821033919759194656998571275079284815034386067384,314022468434755028940882675704507974975296367276806339613542409588066464421334620114865416299711138854526561321856962,38332820853851932444021105049496917473039354033055283467206756984268064130588937319827600047804610937592863633356,172635677713467541112884647351218999362167331871014033496335387944507618464181266336170926483403625766718832401927243411828617199,37765394689204368728336445226581849806883053451504732670202653223453149004827573614217830061214307922418534145218792306880508,2528847396715896619476626620585844650392480613889439243186324337408271522493572175439045155542238338175003655886817568534287165272063]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 741214316283113033690459837080772720179776610048211146471243456992926438788510042417067657027244079358017536212159477755860213099249709236298990550268409770953655438850079894974976781899792890588685973945249602201307597060997421452659153978031354244425778390271098144087492762347727579858134523974957510020728009835276527846393962127746372836185051804045291402681182254028234400163519884422679102180472999909608895025200537482107426761426505501613259495807321648439703701185261028563198040545511305485645767740271344009929230545364626736500592286685483484638994891688514953234923642115119617875200508434395847063959713226080109876417300884440780484773476982481306202357007737087293373944578935533868900214466667460028478452550262001977167204511436640355771005735423037641622906761375547601604828632230480285861569428128683782800901140985181702438273896677532200072520454107633307835150258220965178850489180434283890005486741226698179966792668052872513199163781904204174261514488492668344434990683811580354750791250616442697861384411552934006949008022279073691985150257921755818336591865912539721766618326231590245158025684297940333226172358977979142134076998716092975385760330649295681450269225284841473786419902204821730702897909984286284240997566943573696201038917599699610087464799270437339641051299435685866947650882582654062971068712386074472646867630488006930562268661059183760675789541198996997385879994968809957925527363455358647461963903650822327932870087594013989147353453129535080923206121154527426751810206687783090700926316590721304438023292437389319343193621871501759316617105640253330500202375014609043760948730065585059143681528462069346729561924421600250636127009436575692680539479402842147572975126188766399202377879071493654395839166099681522032813234266742985453188113621265813483432136512526926568648580132107666767143294881981874221821524362439834317850316016475604476486130906171592814438612990577644442217328780491378055812836785766267854249104562851252900557855000377948793699648145967263811764685649185901149476719367682878668939033207794528574419043995550973034647230745908231795991984201163133764465753765667139652829549907941803868606994492108685593549950303531041521276253845168526038550443188942328758233118976606670387867011481945503744674907875806322343074930593788302781808303327556741533932783297099979053681062433980326980272840075106911729446456968504563983153611092193908248390741149920199914702855037266803829294106860133134719000129226988043202891885778102421846960684824932452132569224347815468616034458042676944545143812793801852514988705164082261446812768440743600531618136832894650302447411859426655178626602009275011135192255939200211552195773611315177517238057259486636880979118036210770356613692564972476497195499837641985658391038407216443984173584018953924595682256)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [38332820853851932243760092248053336608784313149705808641567553255409024895869812145878413336109773499111439446201,69726994941178294982382936404111857006987582581330664545657617589770034593694269425758311234991665395,571203542558132592495681081727775315402334752038861839639191426768830878965434167643181779242071258935748,2572472061417513197083710912676863067489384769199469930878536556105443538411196110651723366113607804346751716966055129578,1306825201261781786656081962411861384540652,159524560700897468455281738835071250932,100894950544679787837062902545220962569754637019443837692294766005992663366353329827795018227285864959]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 12497441119988514126269758788196904101752557999890825628786770274657596974107522671657100336450458778215588401619446532763603744741843980087413716308823204733600294474744123206922582206395183869460733988214292597910597573539664423667004151170740895936911311610029098703019051113480706205498848684382308614094440618579910686131618599529015438835641268051815932637349702190567877448408763974700602603924518125868744468128347252581457226939706260956059762758475153033393490642133199388791476062164019358636566021529434717974323176200816342618639694984578626926543231704428152092298743363357248929720184692845440182018672673882578711222247512353184468788052321356166410065186699103962798772638123006936206929221385781512138532908367214095944927612674316418754385409870109140897512520315181752135842429829247498744684531903704455193550383926249997457426809736663537278105033306969496760029897079934506635976648402286450270070388047414165543175359633259209630616756711757949105160157105763004773948378623896875266858317577267164231949130582518848015933582592646494744129828167536964887833204533940500182357356058433125140982035020907935006442223995599855308573298857479930230157907706122799555454336078071722620820354229640522292621303342936158848885626304687431435178859979092832397880512736703946699098474436387508330246816454721018634549802078865466800744107454018265782676389404374110567406688569462030973358144523017095125158398630221244402111033697455581513037772066351547661522185591904554640729109357179931121524902517921230153652493126388846741259850342065459167424773612186733853164918831428463558939679679133468602334035109994336869218544958497728328521297633942936851551262304621511055694865615854954219395863605530073210915559768126563506962920498911245771056012973791174959439493028301477967034683932784068656328467398975853089411462408086428992882130052406623230696497493478341591525388687622478808361355913506138684005777560646007214494467776685727450034143476883766874410022064197302004488341857352686185796912627684984463170081396019686084055915489600112379173223445923572476660613085884932883498129927462563764481862636078635211959401857695714319347547501908416282223291562670877601924066924892285893923579012141474906446796030482640245379441877178992778232233234613182104163907411697734477034612402228052548908442583573421376477077735896273451558570168870450635225996055976488901611478439862108954028224231078470404498522450560256273058039508883102824811591407337691439144548712222247108032976153030152253627484145621892080622623892708812488493830066263170378822252858359491403947199945075512843528691826308963856556188777143200492593956788368017571648781177829467864077374297186558022839566679046371971334202792388114940742338986683920763247626001593189840478785975651840749657691045872)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8511596062155553586716667041517550796368670994631542591158975260463574407920091147317995276186177]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 66 s17 12800 (Replay.Compact.unpack 66 12800 25784509729030763926519030503613497140584591095932956552735891226463109967752484684811730233002502620706887036161590192318230424653831781048207362798924710429551177105814208629176574223636880858373031404910270691196632308830261637776048288082178439049176989007563080996067509140153795329047929433117473992121554777920615591384772229238724063709238615097377)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62420940194195059984216347492755134064954433420079414136417897992368427368456 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 12865
  rw [show get s18 12865 = 62420940194195059984216347492755134064954433420079414136417897992368427368456 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62420940194195059984216347492755134064954433420079414136417897992368427368456)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62420940194195059984216347492755134064954433420079414136417897992368427368456 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62420940194195059984216347492755134064954433420079414136417897992368427368456 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b39,b48,b49,b56,b60,b61,b62,b65,b76,b77,b86,b91,b112,b113,b120,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j13.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = false := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b39 b48 b49 b56 b60 b61 b62 b65 b76 b77 b86 b91 b112 b113 b120 b124 b125 b127
