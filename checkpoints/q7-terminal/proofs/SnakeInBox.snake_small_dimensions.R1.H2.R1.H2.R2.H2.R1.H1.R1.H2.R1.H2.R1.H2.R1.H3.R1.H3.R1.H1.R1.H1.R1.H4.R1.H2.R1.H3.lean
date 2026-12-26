import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (leaf 11545744547843)) (.fork (leaf 37934023614467) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 653673446877058986332691415044)))) (.fork (.fork (leaf 31338833059849) (leaf 4342025)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 20, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 24740957888517) (.fork (leaf 663578176264681548157429039108) (leaf 4292877)))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 25840603766799) (.fork (leaf 668530540958600925356459376646) (leaf 4210959))))) (.fork (.fork (.fork (leaf 9346855575561) (leaf 79720028971023)) (.fork (leaf 79716807745545) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 64327134912533)))) (.fork (.fork (leaf 4342037) (.fork (leaf 17044108140551) (leaf 47830836387863))) (.fork (leaf 47830433718279) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342039) (leaf 13745439023113)) (.fork (leaf 31338296188949) (.fork (leaf 48932092846089) (leaf 693292364427837485998026162184)))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85214231765019) (leaf 85218258296859)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236557) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4292893)) (.fork (leaf 34636831121435) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53330676293663)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 723006552590849304252500951044) (.fork (leaf 4358437) (leaf 30239724216359)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)))) (.fork (.fork (leaf 34638307647527) (leaf 4260135)) (.fork (leaf 57728185999399) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 61026049810471)) (.fork (leaf 96210421899303) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 61026049777679) (leaf 96214716899367)) (.fork (leaf 61027123585039) (.fork (leaf 96214717030447) (leaf 96214716899343))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4325683) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 4243765) (leaf 4374837)) (.fork (leaf 30239992635415) (.fork (leaf 35738356228151) (leaf 31339772813353)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 772530199529254877038446444568) (.fork (leaf 4325689) (leaf 67624193450011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 68723839311917)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244527))) (.fork (leaf 35738356211759) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 787387293610801321311109300254) (leaf 4211007)) (.fork (leaf 4358463) (.fork (leaf 4374847) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54431396159491) (.fork (leaf 802244385921482852506127581188) (leaf 4342085)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62128917192721) (leaf 70926084087889)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 4243795) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (.fork (leaf 118203876040727) (leaf 53332690018391))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287348821) (leaf 53332287348761)) (.fork (leaf 53332287332377) (.fork (leaf 52233044189211) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 53332555817045) (leaf 68725987057755))) (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725987057693))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 70926889394269)) (.fork (leaf 53332690034775) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (leaf 866625127531762202371785605150)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 53332555800657))))) (.fork (.fork (.fork (leaf 53332555735073) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801751228515) (leaf 124801348558915)))) (.fork (.fork (leaf 124801751244899) (leaf 124801482776643)) (.fork (leaf 124801751212099) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 64328209031205))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4391269))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 61029808365607) (.fork (leaf 62129454243881) (leaf 62129454227497)))) (.fork (.fork (leaf 891386950410702958152473182248) (leaf 4227433)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4358505))))) (.fork (.fork (.fork (leaf 4391273) (leaf 67627415068771)) (.fork (leaf 62129722712109) (.fork (leaf 68727060930605) (leaf 68726792429613)))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 4211055)) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 70926084186193)))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 67627817787491) (leaf 64329148555347)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148555315) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 68727329415253) (leaf 68727329415221)))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 921101138131064978430174593076) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4301323) (leaf 69827377979507)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 4391293))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 4235779) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (leaf 70926084087873) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 4596271) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261177481) (leaf 970595771292620742025836265480)) (.fork (leaf 114912455172233) (.fork (leaf 128106594902153) (leaf 4456841)))) (.fork (.fork (leaf 4571529) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 88520417992841)))) (.fork (.fork (leaf 79724190703633) (leaf 97317584773263)) (.fork (leaf 114909770817679) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 88] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 99516339626117)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1000319631452557349114944307220))) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4522389) (.fork (leaf 1005271995260933923337441165334) (leaf 4407703)))) (.fork (.fork (leaf 4522391) (leaf 87421711769627)) (.fork (leaf 102814874558491) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 121506572230805) (.fork (leaf 88521357615255) (leaf 88521357615247)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4522399) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480))))) (.fork (.fork (.fork (leaf 4424097) (leaf 4456865)) (.fork (leaf 4489633) (.fork (leaf 4538785) (leaf 4571553)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 101717107876007) (leaf 105015642808487)))) (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 4571559) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)))) (.fork (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4555181)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555183) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 101717107974323))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134702322573365) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 101717107859607) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 136905775063223) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4522423) (leaf 4571575)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 136901614297269)))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 136902151184565)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 83, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 141303955857593) (.fork (leaf 106115557187757) (leaf 103916399665325)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 106115691405495))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691405487) (leaf 140200686117051)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 140200551866551))) (.fork (leaf 140200551866543) (.fork (leaf 140200551833775) (leaf 140200551833759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 141304358510783)) (.fork (leaf 141300197744829) (.fork (leaf 141300197744801) (leaf 106115557171361)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 114912724066501) (leaf 119311307448517)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801860423673539772486) (leaf 114912858284231)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4587975)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 119310502109321) (.fork (leaf 128106595131529) (leaf 128107132035209))))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4587979))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130305886871749) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))) (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 118] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 122609439694991)) (.fork (leaf 131405532684431) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4587983) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 120410953392339) (leaf 1153833264669805403740172337234)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4587987)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4522453) (.fork (leaf 4587989) (leaf 1163737994057491022557568221270))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 136903762043081) (.fork (leaf 136903762026697) (leaf 1168683104938148213610415063128)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4522457) (leaf 122610379350171))) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 120410684874907))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510733455565) (leaf 121510330736797)) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (leaf 4538845)) (.fork (leaf 4587997) (.fork (leaf 140202699612367) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 1183538385630951721292142985310)) (.fork (leaf 4407775) (.fork (leaf 4563499) (leaf 127008828317795)))) (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4555237) (leaf 4588005)))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4588007) (leaf 136904835915977))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136904835670185)))) (.fork (.fork (leaf 131407411962059) (.fork (leaf 138004481728683) (leaf 130307900154029))) (.fork (leaf 130307497500845) (.fork (leaf 140203773485263) (leaf 140203773452495))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 4530727)) (.fork (leaf 135806129692899) (.fork (leaf 134706483716307) (leaf 134706483716275)))) (.fork (.fork (leaf 135805995344083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 134706483601589) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 134705544077493) (leaf 1238016210652010589123188785268)))) (.fork (.fork (leaf 4588021) (leaf 140204444672243)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672231) (leaf 140204444672215)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310421687) (leaf 140204310192311)))) (.fork (.fork (leaf 141304358969591) (leaf 141303956283625)) (.fork (leaf 141303956283609) (.fork (leaf 141303956185305) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 140204713140467) (.fork (leaf 140204713140459) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547))))) (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 141304358985967) (leaf 141304358887615)))) (.fork (.fork (leaf 140204578889919) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4489727)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 119, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304359002361) (leaf 141304358969537)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 2007157) (leaf 2072701)))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 138000722780211) (leaf 100617461096501)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 26 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 138003004481621) (.fork (leaf 138003138699351) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 11274616843))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩,⟨(jointC h 4 0 11 0 (by decide)),⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11275427880) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 548875))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) :=
  ⟨⟨⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩⟩,⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 10201751576) (.fork (leaf 1204259) (leaf 11275493416)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 8 1 11 0 (by decide)),⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096)))) (.fork (.fork (leaf 13691412556) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 10200834072) (leaf 10939990040))))) :=
  ⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 105563317338136) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))))) :=
  ⟨⟨⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩,⟨(jointC h 11 0 25 0 (by decide)),⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩,⟨(jointC h 11 0 38 0 (by decide)),⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 105564391079976)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 19 0 22 0 (by decide)),⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩,⟨(jointC h 19 0 35 0 (by decide)),⟨(jointC h 19 0 37 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 98967723868206)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 116559910174766) (.fork (leaf 105565196386356) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 41 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 117661971955796) (.fork (leaf 2236427) (leaf 2236555)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187)))) (.fork (.fork (leaf 2531467) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2891787) (leaf 3022859))))) :=
  ⟨⟨⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022987) (leaf 3285131)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3580043)))) (.fork (.fork (leaf 3596427) (.fork (leaf 3678219) (leaf 3678347))) (.fork (leaf 3743883) (.fork (leaf 3776523) (leaf 3776651))))) :=
  ⟨⟨⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 26 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩,⟨(endpointC h 4 1 35 1 (by decide)),⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3793035) (leaf 4137099)) (.fork (leaf 4186251) (.fork (leaf 18858770448) (leaf 19932512272)))) (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 24764350480) (.fork (leaf 25569656848) (leaf 28522446864))))) (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 30938365968) (.fork (leaf 32548978704) (leaf 32683196432)))) (.fork (.fork (leaf 33891155984) (leaf 34293809168)) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2531475)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 4 1 62 1 (by decide)),⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),⟨(endpointC h 7 0 49 1 (by decide)),(endpointC h 7 0 50 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3121299) (.fork (leaf 3285139) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579))))) :=
  ⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4137107) (leaf 18321965080)) (.fork (leaf 19127271448) (.fork (leaf 19932577816) (leaf 20201013272)))) (.fork (.fork (leaf 20335231000) (.fork (leaf 21543190552) (leaf 23690674200))) (.fork (leaf 24764416024) (.fork (leaf 25569722392) (leaf 26106593304))))) :=
  ⟨⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩,⟨(endpointC h 11 0 13 0 (by decide)),⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 22 0 (by decide)),⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 47 0 (by decide))⟩⟩,⟨(endpointC h 11 0 55 0 (by decide)),⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 28925165592) (.fork (leaf 29327818776) (leaf 29462036504)))) (.fork (.fork (leaf 30133125144) (leaf 30669996056)) (.fork (leaf 30938431512) (.fork (leaf 31072649240) (leaf 32549044248))))) (.fork (.fork (.fork (leaf 33891221528) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2301987) (leaf 2433059)))) (.fork (.fork (leaf 2433187) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2531491) (leaf 2629667)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩,⟨(endpointC h 11 0 22 1 (by decide)),⟨(endpointC h 11 0 25 1 (by decide)),(endpointC h 11 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 35 1 (by decide))⟩,⟨(endpointC h 11 0 37 1 (by decide)),⟨(endpointC h 11 0 38 1 (by decide)),(endpointC h 11 0 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 1 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 2891939) (.fork (leaf 3022883) (leaf 3023011)))) (.fork (.fork (leaf 3285155) (leaf 3481763)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3596451))))) :=
  ⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 1 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3743779) (.fork (leaf 3743907) (leaf 3776547)))) (.fork (.fork (leaf 3776675) (.fork (leaf 3793059) (leaf 4136995))) (.fork (leaf 4137123) (.fork (leaf 18322096168) (leaf 19932708904))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 35 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 1 38 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543321640) (leaf 23690805288)) (.fork (leaf 24764547112) (.fork (leaf 25569853480) (leaf 26912030760)))) (.fork (.fork (leaf 29327949864) (leaf 29462167592)) (.fork (leaf 30133256232) (.fork (leaf 30670127144) (leaf 30938562600))))) (.fork (.fork (.fork (leaf 31072780328) (leaf 32549175336)) (.fork (leaf 33891352616) (.fork (leaf 18322145326) (leaf 19932758062)))) (.fork (.fork (leaf 20738064430) (leaf 21543370798)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25569902638)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩,⟨(endpointC h 19 0 55 0 (by decide)),⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 25 1 (by decide)),(endpointC h 19 0 26 1 (by decide))⟩,⟨(endpointC h 19 0 31 1 (by decide)),⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 38 1 (by decide)),(endpointC h 19 0 49 1 (by decide))⟩,⟨(endpointC h 19 0 59 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 47 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30133305390) (.fork (leaf 30938611758) (leaf 33891401774)))) (.fork (.fork (leaf 34294054958) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956))))) (.fork (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25569951796) (.fork (leaf 26912129076) (leaf 28522741812)))) (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30670225460) (.fork (leaf 30938660916) (leaf 31072878644)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 62 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 61 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 35 1 (by decide)),⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891450932) (leaf 17516986432)) (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 19127599168)))) (.fork (.fork (leaf 19932905536) (leaf 20201340992)) (.fork (leaf 20335558720) (.fork (leaf 21543518272) (leaf 22885695552))))) (.fork (.fork (.fork (leaf 23691001920) (leaf 23959437376)) (.fork (leaf 24764743744) (.fork (leaf 25570050112) (leaf 26106921024)))) (.fork (.fork (leaf 26912227392) (leaf 28522840128)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 29462364224)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 13 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 21 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 49 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 1 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31475630144)))) (.fork (.fork (leaf 32549371968) (leaf 32683589696)) (.fork (leaf 33891549248) (.fork (leaf 34294202432) (leaf 2236483))))) :=
  ⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 49 1 (by decide)),(endpointC h 31 0 50 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),⟨(endpointC h 31 0 62 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243)))) (.fork (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2793539))) (.fork (leaf 2891843) (.fork (leaf 2891971) (leaf 3022915))))) :=
  ⟨⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3023043) (leaf 3121219)) (.fork (leaf 3285187) (.fork (leaf 3481667) (leaf 3481795)))) (.fork (.fork (leaf 3530819) (leaf 3530947)) (.fork (leaf 3580099) (.fork (leaf 3596483) (leaf 3678275))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743811)) (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707)))) (.fork (.fork (leaf 3793091) (leaf 4137027)) (.fork (leaf 4137155) (.fork (leaf 4186307) (leaf 18322358344)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 1 26 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 35 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 0 59 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),⟨(endpointC h 32 1 62 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859229256) (leaf 19932971080)) (.fork (leaf 20738277448) (.fork (leaf 21543583816) (leaf 22885761096)))) (.fork (.fork (leaf 23691067464) (leaf 24764809288)) (.fork (leaf 25570115656) (.fork (leaf 26912292936) (leaf 28522905672))))) :=
  ⟨⟨⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 25 0 (by decide)),⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩,⟨(endpointC h 35 0 61 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 29462429768) (.fork (leaf 30133518408) (leaf 30938824776)))) (.fork (.fork (leaf 31073042504) (.fork (leaf 33891614792) (leaf 34294267976))) (.fork (leaf 18322391116) (.fork (leaf 19933003852) (leaf 20738310220))))) :=
  ⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩,⟨(endpointC h 35 0 26 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 38 1 (by decide)),⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 62 1 (by decide))⟩⟩,⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 23691100236)) (.fork (leaf 24764842060) (.fork (leaf 25570148428) (leaf 28522938444)))) (.fork (.fork (leaf 28925591628) (leaf 29462462540)) (.fork (leaf 30133551180) (.fork (leaf 33891647564) (leaf 18322407502))))) (.fork (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25570164814)))) (.fork (.fork (leaf 28522954830) (leaf 30133567566)) (.fork (leaf 30670438478) (.fork (leaf 30938873934) (leaf 33891663950)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),⟨(endpointC h 37 0 61 0 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 47 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 35 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322456660) (leaf 18859327572)) (.fork (leaf 19933069396) (.fork (leaf 20738375764) (leaf 21543682132)))) (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 28523003988))))) :=
  ⟨⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 25 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 61 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29462528084) (leaf 30133616724)) (.fork (leaf 30670487636) (.fork (leaf 30938923092) (leaf 33891713108)))) (.fork (.fork (leaf 34294366292) (.fork (leaf 18322473046) (leaf 19933085782))) (.fork (leaf 21543698518) (.fork (leaf 30133633110) (leaf 30938939478))))) :=
  ⟨⟨⟨(endpointC h 41 0 26 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 35 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 62 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (leaf 11545744547843)) (.fork (leaf 37934023614467) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 653673446877058986332691415044)))) (.fork (.fork (leaf 31338833059849) (leaf 4342025)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 24740957888517) (.fork (leaf 663578176264681548157429039108) (leaf 4292877)))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 25840603766799) (.fork (leaf 668530540958600925356459376646) (leaf 4210959))))) (.fork (.fork (.fork (leaf 9346855575561) (leaf 79720028971023)) (.fork (leaf 79716807745545) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 64327134912533)))) (.fork (.fork (leaf 4342037) (.fork (leaf 17044108140551) (leaf 47830836387863))) (.fork (leaf 47830433718279) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342039) (leaf 13745439023113)) (.fork (leaf 31338296188949) (.fork (leaf 48932092846089) (leaf 693292364427837485998026162184)))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85214231765019) (leaf 85218258296859)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236557) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4292893)) (.fork (leaf 34636831121435) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53330676293663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 723006552590849304252500951044) (.fork (leaf 4358437) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)))) (.fork (.fork (leaf 34638307647527) (leaf 4260135)) (.fork (leaf 57728185999399) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))))) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 61026049810471)) (.fork (leaf 96210421899303) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 61026049777679) (leaf 96214716899367)) (.fork (leaf 61027123585039) (.fork (leaf 96214717030447) (leaf 96214716899343))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4325683) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 4243765) (leaf 4374837)) (.fork (leaf 30239992635415) (.fork (leaf 35738356228151) (leaf 31339772813353)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 772530199529254877038446444568) (.fork (leaf 4325689) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 68723839311917)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244527))) (.fork (leaf 35738356211759) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 787387293610801321311109300254) (leaf 4211007)) (.fork (leaf 4358463) (.fork (leaf 4374847) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54431396159491) (.fork (leaf 802244385921482852506127581188) (leaf 4342085)))))) (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 70926084087889)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 4243795) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (.fork (leaf 118203876040727) (leaf 53332690018391))))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 53332287348761)) (.fork (leaf 53332287332377) (.fork (leaf 52233044189211) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 53332555817045) (leaf 68725987057755))) (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725987057693))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 70926889394269)) (.fork (leaf 53332690034775) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (leaf 866625127531762202371785605150)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 53332555800657))))) (.fork (.fork (.fork (leaf 53332555735073) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801751228515) (leaf 124801348558915)))) (.fork (.fork (leaf 124801751244899) (leaf 124801482776643)) (.fork (leaf 124801751212099) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 64328209031205))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4391269)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 61029808365607) (.fork (leaf 62129454243881) (leaf 62129454227497)))) (.fork (.fork (leaf 891386950410702958152473182248) (leaf 4227433)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4358505))))) (.fork (.fork (.fork (leaf 4391273) (leaf 67627415068771)) (.fork (leaf 62129722712109) (.fork (leaf 68727060930605) (leaf 68726792429613)))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 4211055)) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 70926084186193)))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 67627817787491) (leaf 64329148555347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64329148555315) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 68727329415253) (leaf 68727329415221)))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 921101138131064978430174593076) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4301323) (leaf 69827377979507)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875)))))) (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 4391293))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 4235779) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (leaf 70926084087873) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 4596271) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 970595771292620742025836265480)) (.fork (leaf 114912455172233) (.fork (leaf 128106594902153) (leaf 4456841)))) (.fork (.fork (leaf 4571529) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 88520417992841)))) (.fork (.fork (leaf 79724190703633) (leaf 97317584773263)) (.fork (leaf 114909770817679) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 99516339626117)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1000319631452557349114944307220))) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4522389) (.fork (leaf 1005271995260933923337441165334) (leaf 4407703)))) (.fork (.fork (leaf 4522391) (leaf 87421711769627)) (.fork (leaf 102814874558491) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 121506572230805) (.fork (leaf 88521357615255) (leaf 88521357615247)))))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4522399) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480))))) (.fork (.fork (.fork (leaf 4424097) (leaf 4456865)) (.fork (leaf 4489633) (.fork (leaf 4538785) (leaf 4571553)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 101717107876007) (leaf 105015642808487)))) (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 4571559) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)))) (.fork (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4555181)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4555183) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 134702322573365) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 101717107859607) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 136905775063223) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4522423) (leaf 4571575)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 136901614297269)))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 136902151184565)))))) (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 141303955857593) (.fork (leaf 106115557187757) (leaf 103916399665325)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 106115691405495))))) (.fork (.fork (.fork (leaf 106115691405487) (leaf 140200686117051)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 140200551866551))) (.fork (leaf 140200551866543) (.fork (leaf 140200551833775) (leaf 140200551833759))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 141304358510783)) (.fork (leaf 141300197744829) (.fork (leaf 141300197744801) (leaf 106115557171361)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 114912724066501) (leaf 119311307448517)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801860423673539772486) (leaf 114912858284231))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4587975)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 119310502109321) (.fork (leaf 128106595131529) (leaf 128107132035209))))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4587979))))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))) (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 122609439694991)) (.fork (leaf 131405532684431) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4587983) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 120410953392339) (leaf 1153833264669805403740172337234)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4587987)))))) (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4522453) (.fork (leaf 4587989) (leaf 1163737994057491022557568221270))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 136903762043081) (.fork (leaf 136903762026697) (leaf 1168683104938148213610415063128)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4522457) (leaf 122610379350171))) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 120410684874907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510733455565) (leaf 121510330736797)) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (leaf 4538845)) (.fork (leaf 4587997) (.fork (leaf 140202699612367) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 1183538385630951721292142985310)) (.fork (leaf 4407775) (.fork (leaf 4563499) (leaf 127008828317795)))) (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4555237) (leaf 4588005)))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4588007) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136904835670185)))) (.fork (.fork (leaf 131407411962059) (.fork (leaf 138004481728683) (leaf 130307900154029))) (.fork (leaf 130307497500845) (.fork (leaf 140203773485263) (leaf 140203773452495))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 4530727)) (.fork (leaf 135806129692899) (.fork (leaf 134706483716307) (leaf 134706483716275)))) (.fork (.fork (leaf 135805995344083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 134706483601589) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 134705544077493) (leaf 1238016210652010589123188785268)))) (.fork (.fork (leaf 4588021) (leaf 140204444672243)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672231) (leaf 140204444672215)))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310421687) (leaf 140204310192311)))) (.fork (.fork (leaf 141304358969591) (leaf 141303956283625)) (.fork (leaf 141303956283609) (.fork (leaf 141303956185305) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 140204713140467) (.fork (leaf 140204713140459) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547))))) (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 141304358985967) (leaf 141304358887615)))) (.fork (.fork (leaf 140204578889919) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4489727)))))) (.fork (.fork (.fork (.fork (leaf 141304359002361) (leaf 141304358969537)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 2007157) (leaf 2072701)))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 138000722780211) (leaf 100617461096501)))))) (.fork (.fork (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 138003004481621) (.fork (leaf 138003138699351) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 548875))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 10201751576) (.fork (leaf 1204259) (leaf 11275493416)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096)))) (.fork (.fork (leaf 13691412556) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 105563317338136) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 105564391079976)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096)))))) (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 98967723868206)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 116559910174766) (.fork (leaf 105565196386356) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 117661971955796) (.fork (leaf 2236427) (leaf 2236555)))))) (.fork (.fork (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187)))) (.fork (.fork (leaf 2531467) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2891787) (leaf 3022859))))) (.fork (.fork (.fork (leaf 3022987) (leaf 3285131)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3580043)))) (.fork (.fork (leaf 3596427) (.fork (leaf 3678219) (leaf 3678347))) (.fork (leaf 3743883) (.fork (leaf 3776523) (leaf 3776651)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3793035) (leaf 4137099)) (.fork (leaf 4186251) (.fork (leaf 18858770448) (leaf 19932512272)))) (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 24764350480) (.fork (leaf 25569656848) (leaf 28522446864))))) (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 30938365968) (.fork (leaf 32548978704) (leaf 32683196432)))) (.fork (.fork (leaf 33891155984) (leaf 34293809168)) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2531475)))))) (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3121299) (.fork (leaf 3285139) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579))))) (.fork (.fork (.fork (leaf 4137107) (leaf 18321965080)) (.fork (leaf 19127271448) (.fork (leaf 19932577816) (leaf 20201013272)))) (.fork (.fork (leaf 20335231000) (.fork (leaf 21543190552) (leaf 23690674200))) (.fork (leaf 24764416024) (.fork (leaf 25569722392) (leaf 26106593304))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 28925165592) (.fork (leaf 29327818776) (leaf 29462036504)))) (.fork (.fork (leaf 30133125144) (leaf 30669996056)) (.fork (leaf 30938431512) (.fork (leaf 31072649240) (leaf 32549044248))))) (.fork (.fork (.fork (leaf 33891221528) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2301987) (leaf 2433059)))) (.fork (.fork (leaf 2433187) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2531491) (leaf 2629667)))))) (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 2891939) (.fork (leaf 3022883) (leaf 3023011)))) (.fork (.fork (leaf 3285155) (leaf 3481763)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3596451))))) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3743779) (.fork (leaf 3743907) (leaf 3776547)))) (.fork (.fork (leaf 3776675) (.fork (leaf 3793059) (leaf 4136995))) (.fork (leaf 4137123) (.fork (leaf 18322096168) (leaf 19932708904))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543321640) (leaf 23690805288)) (.fork (leaf 24764547112) (.fork (leaf 25569853480) (leaf 26912030760)))) (.fork (.fork (leaf 29327949864) (leaf 29462167592)) (.fork (leaf 30133256232) (.fork (leaf 30670127144) (leaf 30938562600))))) (.fork (.fork (.fork (leaf 31072780328) (leaf 32549175336)) (.fork (leaf 33891352616) (.fork (leaf 18322145326) (leaf 19932758062)))) (.fork (.fork (leaf 20738064430) (leaf 21543370798)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25569902638)))))) (.fork (.fork (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30133305390) (.fork (leaf 30938611758) (leaf 33891401774)))) (.fork (.fork (leaf 34294054958) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956))))) (.fork (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25569951796) (.fork (leaf 26912129076) (leaf 28522741812)))) (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30670225460) (.fork (leaf 30938660916) (leaf 31072878644))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33891450932) (leaf 17516986432)) (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 19127599168)))) (.fork (.fork (leaf 19932905536) (leaf 20201340992)) (.fork (leaf 20335558720) (.fork (leaf 21543518272) (leaf 22885695552))))) (.fork (.fork (.fork (leaf 23691001920) (leaf 23959437376)) (.fork (leaf 24764743744) (.fork (leaf 25570050112) (leaf 26106921024)))) (.fork (.fork (leaf 26912227392) (leaf 28522840128)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 29462364224)))))) (.fork (.fork (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31475630144)))) (.fork (.fork (leaf 32549371968) (leaf 32683589696)) (.fork (leaf 33891549248) (.fork (leaf 34294202432) (leaf 2236483))))) (.fork (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243)))) (.fork (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2793539))) (.fork (leaf 2891843) (.fork (leaf 2891971) (leaf 3022915)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3023043) (leaf 3121219)) (.fork (leaf 3285187) (.fork (leaf 3481667) (leaf 3481795)))) (.fork (.fork (leaf 3530819) (leaf 3530947)) (.fork (leaf 3580099) (.fork (leaf 3596483) (leaf 3678275))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743811)) (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707)))) (.fork (.fork (leaf 3793091) (leaf 4137027)) (.fork (leaf 4137155) (.fork (leaf 4186307) (leaf 18322358344)))))) (.fork (.fork (.fork (.fork (leaf 18859229256) (leaf 19932971080)) (.fork (leaf 20738277448) (.fork (leaf 21543583816) (leaf 22885761096)))) (.fork (.fork (leaf 23691067464) (leaf 24764809288)) (.fork (leaf 25570115656) (.fork (leaf 26912292936) (leaf 28522905672))))) (.fork (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 29462429768) (.fork (leaf 30133518408) (leaf 30938824776)))) (.fork (.fork (leaf 31073042504) (.fork (leaf 33891614792) (leaf 34294267976))) (.fork (leaf 18322391116) (.fork (leaf 19933003852) (leaf 20738310220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 23691100236)) (.fork (leaf 24764842060) (.fork (leaf 25570148428) (leaf 28522938444)))) (.fork (.fork (leaf 28925591628) (leaf 29462462540)) (.fork (leaf 30133551180) (.fork (leaf 33891647564) (leaf 18322407502))))) (.fork (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25570164814)))) (.fork (.fork (leaf 28522954830) (leaf 30133567566)) (.fork (leaf 30670438478) (.fork (leaf 30938873934) (leaf 33891663950)))))) (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 18859327572)) (.fork (leaf 19933069396) (.fork (leaf 20738375764) (leaf 21543682132)))) (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 29462528084) (leaf 30133616724)) (.fork (leaf 30670487636) (.fork (leaf 30938923092) (leaf 33891713108)))) (.fork (.fork (leaf 34294366292) (.fork (leaf 18322473046) (leaf 19933085782))) (.fork (leaf 21543698518) (.fork (leaf 30133633110) (leaf 30938939478))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨bLLRRRL h sub fit,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨bLRLRRL h sub fit,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨bLRRRRL h sub fit,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨bRLRRRL h sub fit,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨bRRLRRL h sub fit,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [256322381096642822933975040,281815159004980933183323050757386932225,43893531317140859200334999466348547,244597423605445758851319034609527066628,244597423575720689470342858365197520906,2416720113589386319141960028173,29858083935002714665165517558812694,43974660955555465882030788471492648,204715715923834479875035254791665913899,252573765106094788093570493781053444141,22717804197570936019325552790081606,2795589178279578608743152335584827031729545696354209435722,43567507215594198805125342282715212,42512821916204311943080085215842381,3763488851832612090560235606104,2341300876828104719811335405163223560130649,19180040270022906191279623248289334568771031131,4536095224758256227553485590620,32886730854116157514563312765433374896712696565856,281815159094122286975633414628268478576,43567269502090665129625028923592822,252573765581478272060221599536183152827,1388517561582736920360391690697263484932295,196739373710084838569004015051107209428,90987442667416494819520571505995040791294889070809,34400878286054996355003299541553373,139864740062,145237709026,143085244643,110339657957,281815159004971260743622292214492958951,24989711405599679413259709092335849,147387617514,42269670743487100654289191162679533,244597423605445758851427121000583958766,2951377208353343733151826252016,149531234545,129667010802,139865002227,149533528308,291121621541477460303176515835970392310,3347527697054309484932488564983,129667797241,146311647482,146312696059,281811264772426257750606996552715342077,301049833310039371456188672,2341300877964058310528334680027441021751553,285803329829589708031888176537700602115,15578396065443909484708332898619653,42918648374063510722972253082226951,101030090274871637800221066389944144136,232140323415797669238149386,28337441763843861025036,85176740397914989917835510178734941568115401516723877990109455,233962301564917945434128989302559871248,212692057929625910616795628322530791698,2206991148294064896001969964121238533673771585601999573267,3169281252668872079474821173529,22068687928586473165191941049291034,25962752021863400093065534578921762,25962752094399687139706233443356963,212692057335377215059369014069516308774,51227256272571707806972021447661910358314985596938766771458371,3624840776063483376198047174980,265862476112590165051119559366939251014,45353864808603779470859201558942026,24016036828635119678110564402598220,1644360053834124851057981014944966999707981,265862232723678548598829126245079847247,334986226650931676194581820187061522801,281815159004983351034998308820271501682,93181836147403726727344904115032060814447050789248,34401264525765547754731697400451458,265862476172014914599720371987679809923,186104252075671479867369263687937560964,43162096766047774152942870219264389,24989711368122979023220606944547207,2308641084901010426155525582032168899842440,93181836147403727133151559768420091388180594856329,285804709201814690946484862032551547279,1039012195016492499917418924933678797080152339489604200598354445326645519014038872530519953891,69726928126369920933091042792841551221853537714922013410799985904163982752763820577069052834449822207]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 16648274113629880983013599695268301384219285827058474485423714908023826335694392751958384816353938116365693147804918046389094808713729178262211871277587988925924754907358258185897931680830862039797952020563423698443480079722642682687520322650388883973817460266760138359864402463433236259766804753980256008548956283741805836883658905070402336863942607491032238778304271582178400072522799293123881686426557584276448878315887981823985216602146951565732083572028785072911016798887607172641106980676301739676474120821527698503644432774207294811180064107748384812003631610238437585589290091963428194847637127178395999609771649909211500928922441068886984393691878788053854704987893124236323587690000218081437227844009960308750179369629472439872975242207572222254863340795559884843329508080314579818309308298359182967008350302122253605661187010423158884863873989362503165130907183558518961582060485122495740142090134719304450814434924771420120593645840419884071435311170662679325215958226389052946422908970666873480212090555713942383675680883643748615623083650620093373773892968131921969388976819022920565402959256799005572331112705398449486255927230925654186223188095619529189659435861704424589311999684899702779707830259956769668451670551310840747911798155028844231616456747406064313170400564893515642771397292507285001095270590360170086051729912527913845671540646880763092866790902222525222143836745629890284605378155303773171714402899516350549856903749597985227041663908615974751064769386146542019176270903276934026188934165989473262264994448740481022011295632321738374546200864698794062334766960996503877815764498691431363826344765960610340636889096680388022839291179581728133178994324620960738896522485059619786499169860350909533320365399247352433191561543724054823009635426504330773951156813956144137463813418069468340572187705936043942907450288902599716843311329979147364991700397644190485543256112317554618293776253105052328931234953274524827212426933412331767318788089288395179495493389169978340985324565216470040061736422011727114777174587647963811863454190251308547093139354243874526520332675053129792247765143266548319058247508268475146631434571976061891112332998869623672530312638277888169593521433090687835244873860953839441877213079782205539364285540847989165334825887718007978563197089749884088521578551994930502808029227623182202301412945837377821717397785877239761466929601626606362331236493146576568327060637512714216601214182160118396939773399701108152969256630299492808238199339574019474045584721125192010484445337433991277459672872707868673203421205446441825359715427428826168070645384584479356702877811669303860361611393068133552447669495671023482031993350969912124105894754938687934654918716624734323564072351010317977116822577089535494834013163506119808623250173916628733373115243303414970674627930026878786813298664416949927018349076851698419228361404151667793890430414799887395759932319797605545060596080142407430255597220077931797601211790112188075592134626961961457934730120520556037005160165019142215008162511519660223482857240662251426197306044511848380582920810627737488278232533088716123133816305485401582273087355463873543593839885836497760918823332705044930865728016004087367375338461205531991374)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43242750948432238402841872903016986,285803329997958015855437189731939979810,3149471794041146863022618120739,4199373111202938668743448072740,244597423575720690355786573903255999021,285803329829594543882776625237187826222,34401432907372736037244918439350831,25962722349988821341376621411570229,265862395022569459364472591800288678457,22717804197572706780649241734025787,21073691127132568852409719913462497503670593573904804730305607235379266605454009398231860665103481242282364685006790887313981,37321971159045143031472553543995968,2572472061417219609094958412549000292073275583599152423670775034706292259773155296861810624406776643191851949580101980741,40891863459700451058728490971697735,25962603507745050016945417319125577,34887794776707811614253449079099981,41657524977320113908159717963498964063937754141266,285803329997958016003047179914728378963,42594189297145527381072347183256149,34401314102605517420796239815283288,35374632025900666463176820036080218,157530799935957794319305609294675448414,904926602834774071402106351838748222184789076777773081171579934776731724341584440671107185804178274488934,1377018814961397306686435673510585542567921425727230569,1263261748353746178682265322539703973188204,11280532150603029818634048304039253750379030913380396569200,10220401036394316723128748191857409119868173764335362509696192237354537858012333466392221083633889234921820788,172635677713460152936127727502758599817814947024399114231248795645055892419693405737351976067571295784922571472256171515496731254,44542568424457712653901311507501688,19310735824332138836455026089267834,127620898083944846210957579930529698430,41945152189828673927506035142103679,30830530399281991810323858977591938,30830976061325863755319075577107077,30830976061325863755319076650914440,127620898083944846210957579928381985418,10073617124970952146385655654558075555657193605028592517776986551633774793942670438675739896234841190982324880,291121621541477460303176515840265360018,1383005856507937219655295756560047774142849795557298837,24502874146735860711267074377716374,7761770520052960062681948192093571919334256095946965145049497001531756534845477752141161194699834498935263897,256314707251108159758799514,265862475865002157194043504385235358369,2384862337841872064374718752991332957622950,10000225169259269858026045325781569187451422067478389225477891582560591880402848654036463473835672851412259496,4199373112531194322840518398638,42513317113980395484144620070376115,42837340469862738669863241236419254,43162591934802553608735312398389944,43486615319706200879726026239840955,10055269136043031574304705027268819274030539627218427972447593714705878029428972289430143919110315867889570496,10128661091754713862676251295918486056136029706871812968407196557566259561463803803288384512809839889859318465,44461359499843887198057040104985283,45110475893359959425771834543510212,45434994447018386152554990564086469,138791064262,138791195335,138790015688,138791588553,138792637130,138793161419,41944676733798531495709248820712140,41944914447302065171209562179834573,5120248157181329974775091892942,139867361999,139865985745,139867099859,42269195287456958222492404841288404,42269433000960491897992718200410837,145240330966,145236660952,145236923097,145237971674,145238627035,145238758108,145238889181,145239282398,9926833213547587569642563117258741991446213445721822525857780865913011729873007410959258708835793147042829023,9926833213547587569654499057131902405345931987825004229518288739700210348368017140178222880136148829442511584,146312958690,10000225169259269858014109385908408773551703525375207521817383708773393261907838924817499302535317169012576995,44218049870799285927118155486925540,140937827045,140938351334,140940448487,42593713841115384949275560861864680,142011306729,142012093162,142014452459,42918232394773811676058716882440940,42918707850803954107855503203832557,143087669998,143085310703,143085048560,143084786417,143085179634,143086752499,43242988661935772078342186262139636,144159052533,144159970038,144158790391,144159576824,144160297721,144160363258,147385389819,147386438396,147384996605,147386045182,147384341248,148457952001,148458738434,148459787011,148459918084,10147009080682634434757201923207742337762683684681977513736589394494156325977501952533980489934365212952072966,149531693831,149532218120,149534184202,150606156555,150607008524,150606615309,150605435662,150606222095,150605959952,150605173522,150606680851,10293792992105999011500294460507075901973663843988747505655795080214919390047164980250461677333413256891568916,10293792992105999011512230400380236315873382386091929209316302954002118008542174709469425848633768939291251477,42269848960903835281478738002481942,127616597381139409817474135336864092951,41864438482336106327835994766054168,42513475589652959781402306807206681,127618544730145851462618919374583894810,103692116287458867488220423915234005787,43162037289307330768059620097659676,42513000181990477314493308056507165,8762595218031459531729805416698654,42269611266746657269405941041074975,127614650230198544068040666104337928992,43487744333112172858460556668048161,42270799756893072633023721590887202,151547569558994949788781544544769544995,43811946032154885476094455557788452,44217594224227918884573400583508773,44542112777886345611356556604085030,44866631331544772338139712624661287,45191149885203199064922868645237544,45515668438861625791706024665813801,130279922101853633253984182421229277994,43893095480028267547037878207058732,44785759216092179555256897719178029,43812342201985809133755960339600174,45110416416619516040888584421905199,45435014256477161523720047385776944,45110495702818734796936891365200689,162184964378319169524951593471523164978,162184964378319169525023695046026990387,162184964378319169525456040610255344436,162184964378319169524951611063709471541,45435034065935641765066899723588406,163514354633383332758041955345071870775,163514354633383332758510378084831597368,34401264526974030852492955592594233,25963197756440607443559670334100282,904926602834774071402106351845082479353446043698615690567533941637147235737281469824795633326123001156411,909406092319129679823342653205649439663847931841243599007287933599872535429669570814273935606930059924284,904926602834774071400345785923087521649558793099085145494356945751003667097461690098925174276390163419965,37159692081219635016118158491751230,70047613288067438477523188812173789755497881032513292819071040472763091422911953207678256721413411981925495706431,30830976061325863755319075576124224,2931508511770125558515583161153,29858083932583091976360202806530882,2931520601028285667213412930371,3169281252668908119266956415812,3169281252668872081673844429637,2614616411533125862831633339206,4437086614293784211702045217607,4437010451524426632295009489736,4437086614293820249297304687433,30830500677841897104213320446415690,3763492480381300689683561190219,2674044787859293618926168249164,3941850147122770305940413682509,4674732419752592854441660257102,2753282622960706511864854680399,3466384448673483194015612343120,2733473164185317259833700914001,4952064842608042356492755145554,2931567749578026538715247285075,2931509719957967308410813944660,3684254645279851767947855532885,4714380351965818014969986159446,3882383085170482968103345066839,5051104882929962842485103203160,3565412399737351657696087249753,215350837706835706419815510222974325594,4199315081582879438439014732635,4199373111202938668743985861468,4120135278462438790265752261469,4120135278462438794664872776542,280485769175762097949789580204547707743,4120135273887592216790255014752,3090043417567351111140193866593,4120135278462438794663798772578,4437086614293820240499064181603,4437086614293820249297305211748,4437086614293820249295157203813,3169281252668908119269104423782,3149471793893482829642153792359,4734153542523806885168571945832,2931567749577900431328611144553,2931567749578026538715785073514,2931567749578026538715784156011,2931567748397308810611199841132,4496476307207441694694159094637,24014927634359034497631122274653038,28559851265248772635984480359682927,25962603507745050016945417319617392,281816538684205374286563181400411247473,36348613544294680262278551577203570,36348603640773628055414814773613428,4437085405367964597072870511477,265862394982951749853871815225852302198,25962722369331634563314672255538039,4199373111055364716153771660152,34401264525766285732600836907078521,2341313509524280540927540774751361975096186,2572472061417293021216575832469550531173057619995611220263433383683004312232827294629786251444220262852020067241268712315,40891863459698679883016460899718012,2572472061417219582218021406254290809017287354053389484804383743015138882522822005256437412644025318898174905945245717373,10397551318104857167704530050837796929468401166233147544446,4549711394572603867728902718383357571207631744,35374939035030261663501614721930114,354244615838900883189965544579389297540,2515525452424004570348145317033517844468613,34401274451047560024702330778981254,303082807254490927556011996220332708743,2341300877963929563555027906908830953804680,265862476172014914599450145013847561097,34401264525766285750615235419706250,314022468434732631766967411533990720783522430571152344859620761314219755335521027245008181579332132512248358110335886,33752148201164298605892438726448015,157799550364101929745040737973137583324663456283317965598849351812303236417716677403033513767195706989918960012365555238444575587843197473684,2003742094175692808218062955834783149036438,48212849671942667875250132026578529902007772162793184837243805,1285039817240131705077188394680181790086053,372202987712335879953086845153663128486,281815159054502161532197105648929248168,1481023850745019859579198114395175669470121,1644360053833649465157786344317817163551658,30830976061325863755319075576910767,22068687928594885456985493307167664,81320617685381837370540401031415063265905430170395653403788655026221712909469764472347785988900146895828453266354,366249468353115024434888707961402532036385113521299638611613543323004145332147056206518794240969463837553461906189248945337766838,1481023850745307100354381416260042961982391,244597423605431251298761838672990475193,281815159004983350887388327426060096442,303082807244587407241764982834264806332,305740289611161948329642283204863235006,34887794776707811614198458733532098,303081428020921273522829946884962128835,149835186243698471401442556449770280020010034311561196420610175359858062513133748239815641297626174405,38332820853847556640775154479998245159460916481743363025903119465525203060919985105755008825089519885201050801094,2814898823222011153470953464510555282019271,30830530399283615249872336041448393,305740289611161949215212099532488086475,3501467527588698541414347619574593619226405511882198039068513324610594522908090969181420580568405723961335595022461886727051341763484492654202190804547081966557,2504635087292160627064355110713220795864031,2003742097826675095729135023214598039180256,163707363415856724000925370810305104239307542402019,212690516020761455292052988652118086628,19983776343617473274592404213491803012799566824,36348613544294680244246560344675305,36348613544294975356125141701792747,25962752094399687247816819930993644,3961659608259324773984574411757,82523071487762039983219815096971203817588626719228704664592848934031401527944719720803502662000839862936133538798,36348613544293942338457013966607344,36348613619248818930129712503493619,84326752191332343902238936195305414654613150916790294325296048400168138059232739005383623492760342226864659600373,2880193821469335973430541766318724724397046,25962752094399687139712835882324983,36348603708474949747403141386605561,1287211732179677796200997457331281552425248336926643197,40891863459698679306395162180883455]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 77851540896282005492137556151343646085600691170588045303373143737880501907521821563588938089220801978080614327847355471676124625342683308274355279368997351643102525638297026349795446478468576803431987566335251469757497789929228515774488594765366312625482621121409627546257015248462635911847127702053053385218757333537287820240095293363682929227737290765054924326258789742587797107896083349892258237620757231540284476919415249430730412014420683170188699448382828114150656590350252951267171171337655733733542736468072013698990271742391679969528657095556330672610229037910032907643493379674060865122659131037579654852727521852745032689092801052104604111167198936032697374822319896845280232043763396759699123870190031720161920675993010952541435045679223844680570435084349254782913601597382558346967351802310997458534914458941181723379749689858278598718074658735665577489258686559787417521451006489450536719825436921765451194319248864902008132354326774770751671565466669252935397143938809881822873125939990841737858611050500212332437760095869416719008073506340070907888819054616779034992865082207392959940479770776304343561593422478560879219581685980056614117970769673576572829705015243492930346520830875969759942600051277770515540721175860886202956103162713162579134432030405453117015588085042862143904289106514453083277072509047199631792628999060623727013139961055043953834305605766237467177453212270995210841536709356939053845788639982095572474806887301726535961006267399930560130734780734381194799303782873623750698256970712606005356126603717995545054865742441607499346580799849052801962631853646792047808228916142612660993830685927861466295108611338558558204238961803715473499601838146145835712158210112178459833663261822563499882074180419588122767302819302956003724841774298671578099242271479484562417731615470521661749509723896173456680877913445564733590691873669246430427225604368079755959281357165471320722828038288993001966058903147659106972327164115426566093345299986175863642281339403920772844257833078070814702156580189544171867955200349372904682306434483326994769672942476305521323205164544372437041396639852853746859065142630320983620542391192310556865171940648563677211793193751181762498594633156233386732986054137216167657671081524980771648828105825728870444785537835474010179729449596591798633958044143163664443636163150279753614322649791128277996666640343140450938185794336142985036177652204570467426484525602249752037582458936395724520072125198483840241643925405729903706636280331678061391900796688399144660938624173265437763496913489886321866453687242388032000956737554651033286201082140694950572482555352043567433953534772420745870452199201970784887296872039940976592248542834538063439479266409745126694253406625367428652100455470881697375303664840350775112400211374458629457250258233505276069401552065581423064741405563438882792260485099515049194644973437281880201882539467686899556772161623934787736397327771136490048419473081568764890810421597986830911540651118389710874107098971399599235605565104494752237927357108822434265353634992247175386316680855887304609355720290175699112493097186281308728927982229450244224365062240412098445033303124560064839549201575625205446555682868020388354447236647685908938856042339108420633161689679611817944273238352241482489973376397515914167473328302906339909974688716981729076260919223520678536688987522491656625540458525105367436971045143513008732203960402536363849763138007163445077990536900063449616412297286325945784888722455220377483546179292533740396249577501956427748221406403582843581335938659484292337114685022632878617364575304376479989335477162508535766955746483277057685515891471306768202284942448754516079420717246632106792087367421213503514463075641680372771001057188148835831823481128374456796391040253615835622627877319141510981594731798657338361279995758410100918185263713376010919727324185729856861746569560954194767580704142086759932758124497432567969026742536138871295435936169258602855341755488464826336627710936356586377884291849293131290615386126357050511291407623087427217664191483421541881996520699146918018001791386679412958228010406829955696443098915092434288838861877685391920163959096868)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [55660805509654696436816868863805648613869297501200990381335310990289409025,1355839155108987043776473090147559012045826,1287211731689061390534399006215223190654449637381280772,3208615447412287347126876994508676026238155687256124066317590441235465,301056916859763678071493648,334986226650931676194563843172215821330,36348613619248819020208302120735763,1287211731689061386546065902521368541196404962178274324,165503896132207434928657393520369767450,84326752191332343902210412220474017670156943880339473135957574855208993606579073189613330850624274760223145694236,2068999877609126981555367684919829447742493,170156113057150545239565824215749497889,3763633925145079588652616389666,2945653665003042088581688901435088437089319,50020483362165007774503188529337511382985348969897910511997998,371667483073319901951898605832054864040453714202483626895732256503172023074218729762503112871592314740258959163145828172161979439,200727544564406592507241439458740343857,28559851265248772599960081387230259,119642852593410636267825210153010730040,196734749796073853808509927370574140475,24015403003335005581428613681812540,170161873429866846452160176057565844542,36997412994932088985341109347816512,32453885830526723783090145503745090,265862395022569459364706811967602955331,34401432944849288871359028661457989,766338759883098166010217387220954806382442467107279948,1355847794928472533525049162239740463551567,2572472061417366406447857599774003308606455190527335485284883231410397262202664961658279689096251931417077077915195249777,83124298388952141289530998154917877112140594415298413362155441877784502585720393666559916963451273184270794986631,285803329859305104825625751834766808200,1341090720299871455868478214488672755377476238050759818,233962301564951795799709984695933473931,281815159470450015765102546134716814477,34401264526974473646414915732411534,369546073282943220349425811689477051536,69726994941170335139052682296350575160384126471594547186669872015527619649270317992047309636438693020,334986226650931676194581820187061523613,128623251075944565642997677676344786301946883216543,230707052462633918465669111984994388872870693011810228008522350266621868151974,303084186616800300898129499820508058810,571203542558067385459119573371703911713866764055302530553199591551203589719604184658265931344449873482967,372204042546194121397460360335843202265,6154876281482826839552003768441090460240063201800580568284,32453905642403350847595833979311327,18172382338862000828409720056595581813890195166029459603548798686611458841001806401138896706821992193255130085443067546133062500275557603,38332820853847557441806966064390607759825498687629684580314203426046728284105532686283993663197741364596889982314,754363580306989335672811100198463914846197767874680187,6369132329543115513714793455353839324523502807399842839164293980241474951389589372621154458017823886198298687950235389807073567539340655897935451564,1414231471828645395331046280045637792331982138022764215527963113199148389297005333985623248197545525346934759291565554865422016288214,174183359489690004505417169581043302859598223370875320782005505950998529977703700764793199120157496166604549287472099549564499936792373466589,233962301564954217783582020451196474846,24014927625896553688260121381279199,4150404648052083754099597222325850096422857115959248069994809260914648644218394086,314022468434755028940882561617561742422828160407795046722816408064325932885841090243442122550943312689343827676337650,413060214937326738601648618615516361235876377205824258544555857405,3049090862861173719900363721000858204313086,343785484021810252525863402466601225507214682292208851572764815452371140548095]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 34321322921478916673178822097752319885106625691715971348104821629044934010232750513096260823455161326367247902478873134961285701909663757981285747917305344653610397045577624987903422621302227663064387956889155055339977657548554573702434139029289801208393181810517875257888469450925253655810063551171051694045820022958546845641526450665902687658888452519344635888437593061074230627035986837524958273210138394273019338424166517661740490291178846964308418334204655404182823934247960202214672353377884251817331440080733016347806851563112285282287315281115492424151821035538334861513630446865331718037611399399202049239092190940506764488692367310269577944538349134268971787618853380651671265454679961137737907435602464775180089538914291891023300008659611066407933630538870561193012258020255434253432633278873462940378591191916611341944355871293780308135872813190317573580364945518982077465596215058538283632388214775370528323181012592725176272907649995304310583921188188656824629723771309103264241356452005170004869350116841943579002448895686769592308744821452029431799124831835751721726178697872712257376299554125580918129373291853254683142465357802805732632339610378346550959662488714429594089251799122502674431135953813189355352257440336521885328276416911215558794301435904790444808801081250084705590237518368341294631528540487840383191586098842340738062684565162227259397949425587339348075478157787452805740138559012964728944667936244756834419520494774921225081589722495328973565606667594191045647811100912813575935904701445803017401495509442415393405259509783883297392152226995237467328493965872219171198657037715256411174161506405307931326972912168603270645574509520324924215840039641748687167037003586846218399665059605683232570703009109512929198065836570382463145021889529850753737141850391059249683743608850971145145440804693823250743256862828247026881683453265443103378670367321243762778497720222287255333314287706068149708196124725620291634764759099269676653174048773402870570039673683134096247401187471862404310411694558929716750415518937500118754382394746316536527457116864807988801043505884325106665554087687019352660038280949847789011884688978833096518427224331242241598169046988868238364131290944473514220871013691449327088195611855265336596283853577378083942264676116685399015658365940267479144258785019718622234049247399529116666247252720760460796606392045610820779316741202782764197730819779489322448081611779149812086431277032877980837498906355130223071701046609878031499595773939690474315748184431278849675124989207178746470051928886406102747512459900830341451151133069890833261623403940029062238892948641224398132896723859735311066029482171936652152489148349314625777013190932985938933253646028145424245204963574710909537840059844929257950396425091642410437702552129813568827455753181342852982818301975545345530207404429152194309232364038844854478139816489339974540018864646942599758312373653739450622908382655226284339287673257995749468132215153)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11280532145852970960674608749816073786152906063209134560812,265862476172013705378482625205320029741,751327671079381300143742187551609514912241527158019631,36348613619248819002193903611188788,244597423605431250855607527588131935798,34401264547527393225536329593558594,303082807254484882779267842521732224580,1481023850745019875295676635358312045745733,30831689111159943445808886178027121,180786690887019922300633359198328100548,303082807254493345407687254275701085910,24014927634359181999515117696554713,36348613619248819020208301852235482,3666789717468756055520180534594975302442822852179804280407148453795556,5268825141150053860269454464741,37484250253795169763518807280129767,41378651200962255605622576806565608,41378651200962255191273814338541289,571203542558132592495681015022483669993116862305897601962962033210148157881380064518124535460250188355306,25962722369331634437194090674427643,904041075565377917918433631717740013201130757940319996,116933333724601831631168808249352161979095040956180,40891873363221060705815666282469141,34887794776707664004217072038156054,265862395022569459364706778965074810672,305741587804222453913786439643521488729,341258444614200906683808091031364788934652587824748379,2931567749430452586125570873181,334986226650931676047007904981048891231,24015403004543931401038843735185250,27499792979874290287869627604148513428107796535488972889228009880261498752,4697656369090224588371456874593696538421358214679548289831981358203838221424871338102993411957742344962414485,93912854934406232617874802814022156838744596682649,769334107622655857605630384652469509129240510636529562,904926602834774071402106351838748774324496820022876075952048916938767920430302214302031598806116178433970,285803329839493228493781202322612230067,38332820853851932243760082301042158663892277729113090177595762998940048728789779763927998409079227802966424655836,50423787250448788489774376313974907964585693849446322002270178,751359460033561707995598806883654226865834365970618342,24015403015424263777570506307540986,111397773327556421451970325207172324402642433302437886992858867006910944320715830637539979310411579230820787314432038192904579819628245367911702867091512702411286960336361774539246557867382783]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 124558178396089688409392123302325586684755082533416955073900233876725487121170987079410819352416187733175646279589902619024889431326061031139836463670420348978018699127851805168748876530783605420004033311324034434517205891333442943751802608336760712520285480716316726054669118084476424082495912962491015525795245674477220892366488469812826023256911857502144707080553555420904365378041391707515137490376300324738867169840332612794832138713283707007621228010492447413704552090785684997940032462386628232916713466994681756793563290097528970359230684639336000775828707142173047456025316032586732824911020858302264730312234258224982226495696845587027339968537963464604271506806940912426715355498121873269883207092355786531421268526320729762596997354164637708821723459990233018130818082810793781723201948585649391725694374698183199128403292361211652875407560632103166756101664097041288955136883230246336025373212736835329595970861933087647438301218612006454927793758920285654761278860571509742165585715364829199701619806635544338961467516385015288416101352755481448184407761563012252114517790344784364407946147608765357259199211861406539041351682758998742074124681586971227730867754809566311737672344771598736112731375663055066799247280962562136255927057580970431424666631016934568290122962135272499291472287635715603957689680560541422007280645443718399401194256212574910455289316654199337398083228562161006703341825130726626750064099571693255636607576428437139442716137427736511354022967527884992784408366005575681696876614660993118137302666011257559160928699972167909804303517925619068357006234482494336688038466430944588322118806735881002275421032901117151721519861267452872169436543944128432702814616981882418763568332400444009278794006161516735420785279472263578163100562416326350976281738129980933710543917661327011346366049556966292901233046589928290445723049683735327973603565657206273059468299402761155548440307945730362594862848848651081675879179228604185358059445070597395406521318527691695068936074858772302309016709110736252115989168974546521557337945038098621688342121061561092744808417918523051610995997692964114309713979002410767224504786309008030214428932451007710885208409164523261374483826133682422634682806500809423469779321104245437875233626370815118876624018119533768639898604973007408046264093021967418540552908964774350295090036069663163854690168008492725639178666125306267186944078514738128755602162605112676319880616836588311388533866837848965114123263929323065181158212333838028784141047982884615941613812000584551494503478896483556766104107515789169611104347651654982323058804682803909658734308737639699050882796886439986559880979584409356308380907713963879505130660485633822594874917061938636927928485011522566061220889783399625692072757807114137366034404823633506842870687461638214495590889584641957346793942266833226754741306041880927376822856632220428380764279499486547145455384760974207558134917609421049905000789568290351424780827928691056)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [30830500677841897104197927283628216,69726994941178294982382936404111776122206648230700390864619356151160169915060236206513754848224188710,36348603708474949747400941826480423,24942182689189759611727714233440916141411536947675326954819114510872243634424510497934342042193813136240412786113246100741990494547056938,41378651200962255605637966211029291,676029001627746631542736974059005686993910563368874952350812300416007078931799463516786534324307219863034622912862508,36348613544294680244259755021211949,45191318289781158529746954191280431,172635677713470004038940423290519451256225331090950423398879528795799254159063129387032912300641187388718931316578692717734893873,36997412993724048717548217946085683,36348613544294532688325962169227573,2439425823195878592472441344927449115695417,3049099504547007381474554782094345973373247,334986226591506925170187436274468264256,2931567750906282192812317612353,36348613611995263976402144514283843,36348613619257083251623117523523909,334986226591503298392206174830169168200,334985658634503496390561780943600490825,21073691127129863037735018184600611768912562486947046839275846058317303715267787365505884704583453393244596487990596962720075,159521477289350709563507209665319049549,22150768283195457215260247317846351,233962301535226727747097546739365714256,245260739499398512666779906751748643154,2814859607507293618933214021940750292457812,446096283949101959950211415,353583896776798888393265819896591227225,19797969284462789248712895581133146,314022618778196461204410883314919377963649385759200963081191974652398729801872217280847151704310347455910230018333019,52093929536524157819231,9927160217373637742910401508274628854984893575057897512429239495754431555071657045449262696655966918194338144,19148843016445345784024781799430499,86177519972,28559851247114885305742838762871143,289791500535351403848500148974770362729,289791500574969112473386972039515609450,343615741612568149783125404800753408364,34239015205649089571513020943800686,289791500535351403996074101564446775664,7258713083013303670230472422430194903333420135508447861107,128983942544662694295178733459481759675131256478072,180791640716103037802978328794078910842,34238985495088146722386423364819323,285803329829580036330057194135986018685,36347989618887069809970807240137087,24015403000916416018380015402785153,4437085413632196007489959270786,371664838849444740957502813851222711609277089220868495474022014736791818911151433727997062654396979866647512238761328758136871302,186104251986539796595883853344057596296,244597423575720690355480296143245973897,371664838849444740957502798166721170530896456036201587592169856707732935085804825862650484246411813368250135383059671498126104971,364893775406649245656377290278042671501,334986226591506925170187458264700819854,2989209807968922211905000851186354768157071,2824649826625991024965102476935832753012731966070958092723123206728206462979211267537293744850249074644254418422831618451,24015403000916416018380011912567188,244597423575720689470036580605187496341,10794834846150292915268020629002363708123715990,4199335634355046747838459713945,354244615769565360657607717522465986971,2824649826625991024965102476935832753012731966070958092723123206728206463344586676870019474401170282823361202133833718172,36348613544293647100473243922864542,24016086405474498940258565040118176,1101598100833398757870815965617958307343295824754350497,24015403015424706445376282910923170,314022468434719188922911359779911685765739858393683900397075549276854748549418099496311004366533903270032915887659428,2824649826625991024965102476935832753012731966070958092723123206728206463344586676870020204567909968916492599343605455269,244597423605445758851427173781705496999,307072357213619646037375237846517356972,24014927634359181999515119844039086,25962752021862366931282223063636400,2824649826625991024965102476935832753012731966070958092723123206728206463344586676870020204567926894615836967102849325492,34401432907372293315395946845313464,24014927625896258540359344638302650,244597423605445758851427173776336656828,252563705030939839788697532302248221117,334986226650931677965451300636611844543,305741506674584039602324779197553580481,32453885800303577860326058170489285,2824649826625991024965102476935832753012731966070958092723123206728206463344586676870018581846395912697179134973993654726,116932263533857540553524040141639520911905914100170,24989711416483701102559725712349644,34401264547527393225527532158753229,36348613611995264102518327780743630,24015403004542750683297541253536208,24014927634359919941346655232825810,4437086614293820233901189405139,180789044280397931634582743388680100309,372202663164052316589805480618274986455,334985658654325046490110490913550375384,289791906767859638938543304787067804122,24014897915335315691232747059419612,4437085413632196022885269641693,334986226631124637631780853866942962143,37321971167507476194809173950994913,303082807254493345260005092149665470946,348267877318712142683245419468543039972,10055269136043031574304705452286934046011670571465091209884347962242535449539118688542269188370436210829662694,11280538133259982205459231384879482356524236259778277808615,351586159847331051444157930458828610024,314022468434732631766967411533990720783522430571152344859620761314219755335521027245008181579332132512248358110337513,34401432944848993723449451261204970,265862476172014913714006429475520649708,138078713597989782308073758513728019466575541625346469937101756411911027435734315720950431546926537200,359053624936848659371366899,41468604950067456088568,233962301564917944991317048532981881338,2703702151933648721566110947835,119487082437334180950774088048954981857015941535311028129170586950280365067655536593297850361398270462,10074011321139267653779810768842379472524217383729584543834492181148223532897455477994105310379813110347307519]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 977037557258405204160710568152355225389482107564568290183727696337033296938765425820812915032292554871683641469369499923916776300316801260290628234280062464718107529485337534817224951662691018721968170087999883167801517685203768447502589008426727337827343153290193644792924792613047595441032761385293372999643158278977545607516262632740723433485338260285874368318683034788720362212721393771699537993499281821185476804710737739048722070520803623681855961370558676487871958068865153809067249684104106769650355274385631635106205262564118746113778848442066721593452165158023355780624440689237165451673200747404554008708045215725409065685121213263910604776892178736316889140817239875647792553860899560516688159332037664470964848066600475560351945102326203001872586262113510762982334396830642399246965046497122705400152752722949403447568125541640714963755732807563296798827675152883881522269349417230158099096083260040927776466484142793963758951623210191107198252901732557768822608880159611932506570314597141737807467695060172544812068057671353407260756535726689458520947522510164811601747405346432388557542512445778966737303625117713743522357541810059890079481188299376801567350348379784199017395494594221587672827412233513148165504104238047043751514041604039650320932703667571591346769728297908583245879034067447689682341650102340398726309372136326436171154994043819732339286659173004442269246809970531452401315984210806189161636414496911738152107359871893530956884424710374099358505889066206222213553865533697179183563106699450016927460982283866967124537318865543530605353119317754493681533989192149307386059445874529489024985544324813503500884606414511735210347542372569145809182459698797435324159260998828083476398798404670547587408826211056076307418228232732299793246688563389307522407440209244675608504096393930394271925067211120166117693583633387873277082425052282565658169060088699074220321783392976790601715175286187425341716714782568200606916386509173365860952848058742192778850226590571930061684163780291397327603127024293463852444138441486204441985843781909062551215076377903736732522563592384970173854436088015059838661106536215251890335730567517911296332372813641958036558819840253814771886548650899065458971058528304574233796825858561584180789519062005796285085370254153758393202942268281363523447242130001381145166346132005086155879854886458436239563598536073089960067898568862748801413410646100693771869697998520379127586858915036349499108789508068737060357635742778994733749574540756866928035687573738698392071531858234730850313307595181151015367609413691778830830843940307385486576512017177467315555901828466754094669202797700753549677109942766194833198208660200239461393057526087965237257426375683731999428660324383489118393619817999755867429799205935356003326106688068443527907799360602152730270091789814385718343710522517308023684275045230937599130033763132494863636183462034603239163051167898232259444358259808100965519696289046274301024332665279557819793359441484139965419580795919333518044371794929723046028085732652028201768450516365386204257452095779869178457331733315979904403216835543385314759591581291382239786463601978053954633798529139760533090813760734324450617115830043422056006973)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [14385576708221059815368006759990689669509403906391366250187605677787113713395691114816678817536514,14385576708221059815368006759990689671719066316890747150166472222518384316598409730397793654249991,3238213283663347478777183281945093184888478918657039008589229156010699985329622489562325646872524483739717942360762587660,162184233775764140360870569237741705746,25962752021862366931282220647488020,2931567749135250637747737106966,24015492194255199235868844431809047,2824649826625991024965102476935832753012731966070958092723123206728206462248460448871842042359502295536440216628370709018,281815159004974888111431000675795245595,204715715834672573900997489475398572572,244597424051107799771622916636940868125,334985658654325046490164494525854915102,334986226591490000208712833665045633567,4437085413632196011888273791521,233962301564951795799818071074105236003,314022468434719184001230065503129806590960667415804524772102115877453803975984802420891969923737030781603419334482469,34401264547528721481181629229079078,22901638199941333232437460402550353963687887919804619803662892,35537218121318102841946314344471089,334985658654323837564344945868183181874,36348613544294975410161736666749532,2901971893276794588750624522022908462209629,28559851261621995177147189905332831,172635677713470003437676826122562470617795731607505636658870279282462122102769136167588266826489856357985755986712725697234836064,41378651200961074599653096927500899,40891873363221060489669272447752891,28559851264043978941089957041674940,21073691127130765043256779348362131778064308223964918775486025860232547367427853128332595003657405913931313724088254539602621,24014927624687332720740317417151167,40891863464536891648431033685908165,366235503505424212410556863289665421092388026098103535790000947628766836135605843208837467537834507096312867392310862465246272202,233962301564917944991317063940371913420,25962603507745050016945417319389902,29858083932583091976322824780815056,30830530399281401352353118770600660,25962722349988821341376621411343061,3169277630613869768457377848023,34888101777375073651259213396515550,34401264525766285696563237355789023,265862475835275876673440246468148992737,372204529363633854591404245344308796130,354244615838900884223001227105633671907,2341300879343272075559443289259857728183012,5620277838513471104152997434859958932336876261,1287211732179710479923571814735222447685150040179251942,334986226650931677965757481639330192103,334985658634503496242735626774791330536,34401264547527393171484336630307561,69726994941178294982382955402355938679342186503518189099787903211791570403534268651871812982411467546,35537218121317955232211248051067676,82973991663654615963043854097609091969526062026339135806677911133565676841233696395448039874975954125139126360871,2814891514334511264904423498508034680888104,305741587804222453913786512211288922924,1238660052619079359910539969854958355476512788517386084838871942937720239446593316965033865200884013701935,3049095516132774056459739129932759820213040,303084186616802718602122595749840821041,83125069013446640569443470051317285811526474751760214478284825313533870763680185214073802504995604454675656579894,303084186587093367470663023254363708216,36997412994931793837440328041503548,359054658098656165780101952,10000225169259269858026045750799683959432553011725052462914645830097249300512995053148588743095793194352352066,4640294272155848627069381402107278033584708783558312741329332642143429228018000928600700472265597049018217088181938002755,265862476172035466043487901105787509574,43834058116367349390151,54455112777958980426568,27422946905149826026989546490665802,8550734043953544736025779884298558319762924930726720314828007870210338308460931788039408051738234163979983691,21905774902143333542426947486849868,32291636405231357677767748917238605,26286983396404664655827450216946510,203386325559850936588295129537867520847,36835133924361464071286379633548112,4199373111055454801342875605841,29858083936209869489209903001541460,4437086614293694133112160033621,29858083932583092084409215837707094,4437010451524300507314308258647,4437086614293658086721343986520,2931508511770089520916028693338,29858083932583092084461992395840347,2824649826625991024965102476935832753012731966070958092723123206728206463344586676870019474401170282823361206534564584284,2824649826625991024965102476935832753012731966070958092723123206728206463344586676870019474401170282823325173336814754653,2824649826625991024965102476935832753012731966070958092723123206728206463344586676870019474401164237456357337242559159134,2824649826625991024965102476935832753012731966070958092723123206728206459690743358773261856938276699394175660272730086239,2824649826625991024965102476935832753012731966070958092723123206728206463344586676870019231012255039003316114766818286432,32453915507237153225034192329907041,5308427139790646515001352919906,5546268806876909395149768039267,5546266388730122256313482353508,5506652307472990087516710378341,5110327712200468000577589484391,5397655544949697129464526445416,5348137943378281918468561476457,5556111869978225804651614346090,5516497788721093635854842370923,5467011623058127387116320529261,5159874335076400882013458013038,5358043881839388128300522249071,5437269626206829298261298420592,5476883707463961467058070395761,5159816296010221388152397011826,22068687852418981315028874801879923,24502874092334789106400322591857525,2931508511032147689380639906679,4199393669877974005338281745272,34401432944849288853340232105466746,37484250253795169691344663130610556,2824649826625991024965102476935832753012731966070958092723123206728206462248460448871842285827650537574028100105628916605,19797969284462789248651317559696254,15577564092362419610404890259659647,15578039514540277747539672810265472,19960248368332926362065668374272897,19960248368332926362122848886070146,19797969284462789248660119022214019,15577801776853504394489991856003972,15903310803448929840574241018223493,35374988619123491063346348387081094,265862476172011286936547585587996531591,41657524977319446616675792362226858838780171885448,21073691127132568852409719639955987702175943655161605811464547536194358255577670461009587638560944442906385067366136942795657,2572472061417219609098512961987379366322334287957403178622539801893563921409329565483921724901348176567766495419739249546,1377018815095212671564847581162046185396555404418620300,200391847895579231455197851645456091598061453325471547978749776268164014799583094247708328133774521962578736985447583918179064717,44708187054823611381212000483569645023972731454665133539168170390958709522260573778207491225948601124623840180822888234982286,157130338340949876287351654427621723573700173142927,163707363317855402327695093332853109212567240612752,45367538330292227469481634778090491820543809245145753654458212974747582228326076807433259667553945096441784368031010046188433,110356576607101796620902541725073395621210079107986,154937015416500935859068806712253161830527730719636,157130338340921962499440171194290743612240146373525,14585825492838645135592540044944085180253407455362302447370140828520446812687626166381331513187224,14185327923603474495143473475037294158765400357420430053005070527053780614103756063252026121886617,43829788191502278695834,330041766593454182076881819,8762595218031459423623622881811356,41945072953197184699051416328706973,42512683230651694453989080045820830,44461359499843887198057044671306655,43161958108293513674419926818986912,5546251880586926886283386461089,4199335635830786269336103492514,15745110173908939150254142969809128699843419043,10794834846150292915268020629002363706244438948,45369243023613859980163917706548331527709204909559241513042340536200557609338782488468168435035242481815965644270141905673125,6669938462343471475432667843990904493600036108279608351654,371650874001753926227392981492259376826514782686121922642544083321524766801484051423543652753925080403205516209543066314678049703,2989209808131270643389437257821858554780584,1617136797513722120375236280231242420722609,5578428951414004773231665221858170817960159872604998566048571917067032451678812216181450315086379406663785807248139328435,44708509887774106641188707245598991185118264897980913370228992335050772659477966975670512754909790329995285650703481363864505,114098215866,388070205934956382462778301,44708187054823611381212000483803309347243916610517357891060676700316777806440580834481692302393063189032290531217139319282625,45110475893359664259779680321903554,5279133646005376947520297606085,567673484587661815623481616148582533529245779040001742796247250777323533100735470075015580318025869600323606939802569,34401264581377316174745946485431242,3495972896744041673226151107531,25962752021863399894898354881600460,180786691213895330479694563797010488271,1481023850745346749501718801246537436634066,335002858236710192944936065747017931731,4679299420636222197724620453734650076007714498546829456226601130659251695896062197209501577373315317612256212,360820133009094495587274269553415995779101477804430805036767997624897949414481231108441504929997410005217157482656092448901667798,289786876145961771415217476801295686615,4679299420636222197724620696523810107821001335840205308499671313640486368277559383604072136649196534056983512,10385623761770341198625959405951962,571203542558132592495681015022483669993139902583772361764194777096851690469955355097742033648670537259995,212690516020814649356227553649929001950,291121134763639718960558638954847083488,4679299420636222197724620696494154667111965998406071971694515714520700844088980648797016636480612376040807393,666178500078648011739667214033969783542640628551258590683825227064945648488925160863932967760585990952832965915286498,4679299420636222197724620453734666360374785556081225200396425661452407575558746004986298864594699772472957923,4679299420636222197724621182324440125065811987358063735482532530077644812395340831401134640350384749845519332,4679299420636222197724621182279948822923272477272282666681666688148565798693512312600144006814241548734143461,4679299420636222197724620453690185913740585079504178197983264974043596021784456220618349865114276675830520806,566442171894024490608754961535792059151178432323732345591830825352912937099031435333517950076537245560605433646914535,4640294272155848627069381402107284001827796118290342806713709511522920228487261779095585918068034593758225792058420993000,4679299420636222197724621060818696990166514551478624576042724747953104986695856796811490024527039022743264233,4679299420636222238466832860730014283133125852351456548715076765944172906362852185129944028908329177735863274,4679299420636222230318688955421718140658279043939038556561349577936545641923225574007959320935258485118049259,571203542558132592495681015022483669993133318958605032681035881678159368726772821632076505546424307522540,571203542558132592495681015022483890889474438414440767810677977376473516369433060334982092630144554474477,4640294272155848627069381402107284001463545700998018605916310403993510433491810496773309757833319766932181238582444399598,4640294272155848627069381402107284001827840582452609936132752162781163564643877434769697524044625745470484830700202728431,571203542558132597469217247251422656817652293797666297933629901315627110277993171661924831092507364400112,571203542558132597469581497668714981018449692905195707728625352597949386438227886488750875645983340993521,4679299420636222197724619967993320082463564403607856912874925723618136199536660179367362984391505424087620594,4679299420636222205874257239363415515415618364787188885810470415083974338147403003262792661941928998207593459,171205863518815768438144819350837629859191110561045214930574311954062601074776696352054613376141055552324500815250185043872099415732110072820,33055370911573847460792849112150694615123716216916134426718526853032761689385518756142704222532872597516326997457489952349173,4640294272155848627069381402107280520565185713946114848457015135035282861450821853335675440796787493354005742966573997046,2562258202244863016082773328699423867884066122771871686585710952448084708359392023787118135248934694762565330477506124983395342719991,38013290677500711952952372446062870539492043146165981777511040810096153895848239190624426466592533611487877733133067023916024,566442171894024490608754961535792059106707937676722760819742340571334117863415035519625571267039625464941359115901945,4599946617810740680354914039682341954066590399125888232149851585861825950617355444106317484074785865389334601479273683962,4035079456979229426366314588885582838578064413339263462416809930069080449359989563097139147666087106941994901886046673915,4599946617810740680354914039682342949016649713556076910722092657252393932744001903664777338790631127207880849847920729084,4035079456979229426366314588910027270415524690389977766516055836472973556170831433696144929167863957385352025835277753341,1426910080939540516908377453207908691068310440539878775452484806337914804398356622648556242197526684919869916563589057073701741722879576932195326,4035079456979229426366314588910027270415524694913437630556217271350330225853541662661605957120972059289342485946760797183]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 530235150340481455526084073427283308525428893700772336394250067379485456532313844462001957046685626958298739794089083082264940874274285355093700801029588203678507937557811737716603232236089859681998787775374042466819468269075859480868432012020005660023838003224809160685745421635709796169006480834648236320795182701315453169725051267464393892558957703327091162569379173599163186971178082529975740907895051088573234771042948476878295995944099000430635689399069051833335414324620908269115849523676624026350903641021060668001765979152030088314398345341455255531252267811253245366571847733687515414339287808516245826939556893536716419147457280235273356880054845818686416606903150168233028440874636509814826181021324598660568950987199961671690214225150100928489728921192130789711264217811377108502311030479546384091555179742306683867354868396182279103019353399394404486824577504284472698736970764590176189656982919809772037005279731156399370000620705056573148400428162915620074945357301841123022502714305214481219961906118236751903072616212217912800273662392125813980309272749536864565480757489533012497176147582120726798132577523605268111255471523650034589236873979764685887268199628733710506129819245923113455907220316413180396981512593490053859905103585167396726119622505101234070360566474715957310158544673052399691796913505032103785356815858645910460094305919911215386310285390773897340393938123894697268375669951112873124963602496021435681808958494975452651494386367719623053693727839253023982822374078968636531891218458973506191072777094065778213283057574611278177952036420383593987351012520286358103111070288400842370051502754256835340066590896174663006625635791340205228532294954213651549173052945114351201698000872390970379899616605014838414141991324117466259585219990823451822159479900288920773958164567372516055834366093651364696706022556536363342652022243784259131741506223673217801052262252737931999996571230562971518521359875163247196258399563271699834974807367335334992185762646768440160206010491183665418191802862011936802079704334556255145467540107382953001097224038906827636166430540824655015521410572688761842873061749288198589778449443377560581102738709642750626747616292091070846137616762253811568399944515919826406369298164676401783131725631316323596621011979783056427527904794849261444418235686569242895379027221063542759792929077719544154747056232878501605821025329435128295934407575506556124894927662595279437680582419028321984196461371393553499719371042936633114487915568999055753173391546002424562213959640261256698298150876807405857767194729820008534255954933724316089737146742122107482180693633544320994371510052798058174531209325916158535207559580769506261696168983517967156606593157769880477767917137239632007438867522466978466067059916870783431784569204016924462342152143266392048518980669030325886470657181878856881383671230426069816587343015457374119396859889644465479861928946078429631433508559084463498228609590225622263895623779462197163818865793997925175998304218417194584647393959834563536896142346603349777594924171827604911401854679925577747215829053828869938636506217488488868830564539114348867208001427730904852987119815275777016094863109571191040226190938485912405449195200273409316095350337856521498111249653739243573864939433949146890474764302774834829206353590726926427486856207532835958025972213519874556185085445428739105514208327484214734158196925574075313184594606518956939625672381078578990312740863952372444277849362245713582089778101661831401889566709462566069199639526899937038464446318026339903621796138226074795277852084866439954476070376090569815661541875092692456564215585105021166165241762543578625118909437681327082981594390938200772487447361150710570767909432266974143295299860309739244)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [38332820853851932544145497359139584163027200614422033770214169772596966105689465314418836847051953259032577416192,22478475410929869877562204183025570872851895657201372563264875320631830902261238893115583034459552881506229941148769021172737,689573441257757238147293856209764170807921081126962935804683572506869536721171704566404876181939715011188352524327938,4035079456979229426366314588812246062167264288777037622196875458483405700147547759018466745170019967733124543406328093699,4640294272155848627069107995766686125337331073142776174644618559317504693219837259838989284900218449906964423754559626244,4640294272155848627069381402107284001767087715408288773247476326934685262654686565375206558028915455953885033145758227461,4660468099328402600426615083319754279662869308432253174520315057977654753022875278603848318812017844183279388616604883974,311421651565644003200113407811070509018036875365887603504469443487960455814286571574404636586151831207402797390796805046561512455,4640294272155848627069381402107284001827833171758898747896243648167334282001283726273848124531250013257488764316174883848,3000337309701287785305029899682549687285079643493103474123648702739534688342967274167198671553504272444704714607038083349592947137545,4599946617810740680354914039682343445611318576230302899323442408577579823079473512269758482204587004381310807369870056458,37682762693105587653456256268847461296105236102030126450147004669928630937798639468713678337987729557343190191469946569071627,34401264526974473574346326309706770,180786691213895330036846605238414875668,13202983128245516506623520665225158532456881175,5538029581334500441439486294465460843558988930079881695344481786734854190662619761768292922996385255679092417796904164380,2902234423838578786295684908552753237826591,46359122283477600514700144686710709363392147313713068590191332282320466735821952451183939783960356163900736661363558755441697,24015403004543193477223899436588069,44378032286231179330261060315778772135723949250742284089511579558124518678597616572269423480080007003994917407837282046680105,877108569188086326858592598543887985618277684290802119848149228588,33752148201164298551842643976756272,116933333969616434252208668891460359412122296523825,5279133648366686291943709842484,4565910936123561205517355424830,303082807224774321836418643356385811519,5120677323338031513768032312388,36997412993723310739679069849525318,168452381477771430566845769633869154943893814484039,4437085405367838472092169280585,244597423605431251003613896115611933770,4565831178013690097371721866318,2528847396715896619477678859409593388525066110617986709573690469740531428781347810717858800510777159007472478111782237786157715922000,21905774902142890748511584419683409,28396621437383835144348461549067409,3044662113743162328773092332954406948897395028988541527858961734210241383247745246996069500036276473783012364152172688440380048383248,567673484587661818084305567750307594035685785051913499725352595962708612164471980841323809840392052574056309531450696,334986226591489999765774803113902611842,2510157358833558414312078522347233103420807,1379932315665032496883800639805377712219851929939975595,1379907834219060528928934185358179254338471658357104061,25962722369331634455210688206872007,1032592053138908919361963274278456923990200780873404135979759594900459212783969256057824380086957079895508,334986145461851585159093107324897467876,8458994099313941867413203142889126360321045551532436996904028356511278366778397485934695931680271768848801272,37403289010290953272840354220842490,567673484587661815896887956738004468296561732161719803105030895477989772935638152449704221118745696112991753375686143]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 108613672429095170754570903540343374048994001812352686393538509708990269635631188581621545177947973938997508564483358876664927660228763766449211030547241964167244736361474533521505679666301949722995272782406652875785817022413143125738241263013223938549819380095158058392086366334715752392452852036364553339488023837962986504244351483102823147818626079979664020481611823231841185821562054465592192214046076106469160277150816314811416201540588736454276500142023018616929581048981998572036950850636038752011894515173877311964435431953112369087459029161127939830219647737449568757144672949588715425339888729072606219251112465222405929357655659965112363996802704817568153396380178093028998851758358041706196429083236042322724628722853262863273950279952483275367969638922650655551657065550466633070079403268149260297446449518561709846510219488422899929376780579994424338859046160723030882688704045778130792297145062955078560548994506993578381279007500015186697554534197527233538612687350896962705187874412275648537346678286373329700592548831381311815314356487984253066353023552164429973422369882110178745262484623474107808628890854322696111510555718156258084949062300208182972887648368970169862261306626405579732119732988341146387316903865186445367414018134197277871596120977430424384858842669744270173294497256079602751613566874701253824663478507578690369009437561625521285146147048685977735081259351966547774092601313074785543329050848501443112824078929151470201036297319903160426633754905931206904260536426316340826977387913787460930092348989503835507405773882145872121374945262659267750167690310898664363438024799836643566189926811761170735169892621523304121785370896031583030279266591894288398528211145500193235728665119933035349511051000346838125722334860071747258592180519419905902395429031768763579393826617893666609806779006402275820391623759101148147146272818505840977524814328318035256800323708482502244760609496452155593456321332155674073581717507303792478945977039248500194440395518368287412852855445702441465786044733078539005440864869744689469490856488505965835496146394890959700536140455102745545334054978787238314765436051192082573265105766178662471575385734013640138717022738046127527435120746155581551649874736544564124575572379040176940154285884546040022346469594206392752391672795500556688511463900825641499330998619159267484168802534733239573019199425418622637582174378884653393788131936329288290336195202583253371146004215828597860142651940008577794536163424922353756614334391763671047459929894448571730419629359635443907313616288538909830428906646968259599709586776806916643338309620763697403069217196307206167484621264663907126069302334682118196486211496543313781550086811977448722415523803864782149780770888296314573548837596765028987076195936129177518857106898079452515683735122932854055409455054488751611620863889291765608273084657273380110875868121224907710086702716670677772245694302686477802218487000428044201306719270463715691122764682783850)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30912175020749988866352323087867513,4599946617810740680354914039682341953641498177416463894564449357504978633531795981866956210493428523841367834871766032023,334986226650931676194527776991533080236,1530005232583052626827539876662878144667382,366252113000645481604617907676092491123666948607838849352421226840822565992050601518543817043314447921006083521647860907537178359,5538029581334500441439486294514358659416481999207107610171855459291996575552969592116654633567998133323682437440487923532,196214311653608058833038974610208112332060039356245,40891873363220765341770689896259415,34753566459996380427636555832741417969961038425321494710165343,138253991913213185178547718289151762274,10939509404958747394500925685353183807125715704902050682037502016749680990550937469884270511475262819489878737229562057416673887347607292487464492906,44706482361501978833842707702751525803578552122600620370299011224579581537576431882603988968499265118433975460133358111137644,38332820853851932243760096227610703157180310791549740074107666880686633759032794437872662566583224010156286254957,314022468434755031401639914366071898518687068301741711741610859453032206489407000556478090349383156828576043407351662,314022468434755031401639914372040141606021800331807096118480238944032675750257495441923892786927896837279919890341743,314022468434755031401639914372039777355604508007606298719372709534237680298975173165763658072101070792726443913748336,314022468434755031401639914372040141650485962598936515161131497187368832365913169553529869378079609096318561672077169,20807172714433575968076117054801928221497291968065373077740243038435938309217450270097112035460591453711726542374816966030040160786292594,314022468434755031401639914368558878995617456103848839424103751306665639310331735531446621539827492617230828043345779,312758719854168261449276073765377023887833697407881976124914920907341930054400063818033996212705137479219415971451861261028007796,2572472061417513217242234178535749358773875719811668643735081817820899760336805676046866308904732751383041694223921422197,38332820853851932243760096227610658686685663781964967985622885301867398142632980545493853068963128346081755242358,174183358352892722065350742576358168791324161397533232823727985654412558256377739945300798747694887282735755616756872432554752712396100444023,314022468434755031128233573774163651140976652765175027027528033528497408325738238845290724970784045575911616028974968,314022468434755031401639914372040080897618918277773629885295650709066843175043775062563853667790092496521007227576185,37848026685303149803221115314038417265133502392577972628474961904351910334475236907510900628343432793432878529802350924767098,314022468434755031401639914372040141643075268887748278652616883358086189772204673704130356002347396100252177644232571,2572472061417513217244421529401224449232127871271155925249002438884210905990413708321533172106472287952946709714375384956,16458891953818143569227199245614054489710501763,446097317110909466358947718,2373971977172277084604386249459030950322055,2373971310124390039708249346681830655827848,314022468434755028940882704225001908108644551064117628959693591671296871930401512088104350658537913494784708471529353,314022468434755031401639914366071898555740536857682894275747503867085720511354178818684553564802656091548301161242507,44623850365403197942471525526390450558520572071155822707425033881703140913978007281094037805938050937445475839535390990114701,11585384217221089529655110790135970934673327248950032367564313080210481692629959535085689679656601327229347130370758181762346745052897166,314022468434755031401639914365574210935511922845223384630632246171979722762224472518855650981393662832719893253693327,4599946617810740680353546907818293615186468320532411186241148491478581810457928679977906008656238608269713303793322532752,368966821544823440081992134250106286566654248403583399477994672630246399133210642699485829611793675490744412492928441673410781074,16227710442316818661999646230486932,334986226650931677817625082695322967958,40288013329350044786583,23139531379720118476514119491058341912680300266053288695587825309517467347721411774009298114479808182485117268487509999984536,12132547385307178685761299984929150615064682394,8550734043953544748247995742305474837373599061182989281136818232205955812277774484165695850318254401080369051,281815159173344406336611280158658568093,4679299420636222197724621121534503328926158921956703734131683563636687156719776229493900648145303881132384159,5659072544369824263661649568230673812478565036568441673771365568472979496915806345700991545494659654608427623090697117607,18824324472458768444223765541560236,34401264525765547826800286557708205,46359122283477600367916233262945679867348495614827125856316728667394708352657650712493096628653355867001689959869160697733041,52175957023709096948504645339121080024672492294892007250461534941420076550513327537505755622036313802394767726770142873450829779269876107109211719180215,3027307474466250518573297273148168377278392,44715231907040337174457,102283124666,36348603708474949729382141777059773,334985658654310536576153805993287622590,17201266187924727652883608269266881,163707363415893943764100342857590378020980091428805,2824649826625991024965102476935832753012731966070958092723123206728206462248460448871842285748406658286148937391884312520,2297891166231496493352251137993,42269215117471162128203851665416138,303081509101040876746742897576557944779,5457542365090772873680917509434373637588995367905220346168852303442771499677553642728387029123394953527254092108938715084,5457542365090772873680917509434373637588987957211509157932345194899730943651451033449368428127296428241877585668641759182,30912491999896868960610888929026001,37970849813664483375029323817426899,289791500822561956476607513468725764052,3238213283663347478777183281826940123510848909453763420949908494299169558693158211439172807830272385777444365539743997916,196739779833653141571081780636580093917,316837683117942509971087892473174100187747769714968494225334919202687977242070184671022184416621399505706826679053632220501745632,135574888417,689573441257757238147293856209764170681939288036762915183838340817417092976813961250187942507009863610578867476078564,107677697782156332955455546982673157297491663838976164132888550,307070978168239847861471785584301645799,140912771868636766658803033198345428970,26043871829302538359198280382488556,47371563053654512607213,84176445466034819109764858846169202463994897555024415182540844492616622648179831008450688750586613794022097002479,350926332983410195683655685715863609329,2341300877963998888197227455792690379530226,2941454345225658593522458632180,1227449845708377877722742349952494346201152049606249183582285370733727636344250645292108938001913928065014,1104537541719606767881145787784713431365877260693381118,34401432907372293297381548335833087]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 16577354145357419744562277112346489492827853611015715856373234255083010870195816856303751319091443038799125235818379802787920328469731671776388183892666964913386006520639162477115473974414485301322084804377389713022774090195797318433592444407221888409235644930954529716272803218779984361783388851007101402174915854431426172216745858927885570946957659420647068767836959554176559026480375476194410850529085259048674586522433770167207596601140920089339193132724793246010897635340808010439541278371392629154007649416170294099470553643673408724904896013119841388454956842015047121363441312741312084051578489680581985917351587199761087378512211284386447696686010753866754814346597078132948335273464914015028659346677382416466220802948711625226786080133904950853893851774647583800951607148476731962513453542929635416998896723250721763795371819806324927235289900632048984737715672182316007339147292193295365578199748828170082715076423540233012165392091325744911443620368421350916721047350579041104586800521298675706573538918731347081417764747043477099161477617053499994723091880992443914623440017302789911143250749571144749709106346225625808111819678303569769589387206139490832541800977995574329303089946349450686972909939394914290717499588243782182902925269915281956768954682901166746390260274404341722766936917318736705476570828034448936255738429160024057698742983021986499981219783326884393173037590019415071511954588550333547791087805353229704632821229658212734787890591007847201358467954918287604548017309851009598157690269362105334768523731046524304834924897568930042913580776264091284453214999163695433930096004054473516088440803542133707647632794591714073586367259608888492460368478963872663455976075247506807488243507994788472010295086027585465803833772963646291967919467452062011047221553586234228294192458786251417907313560686767847656325925578409315828059977682940105025320047730381892162257777079942217131757862526033147951755380836078964920373531591549207178896134235020413807087198597556526042341647577063730751638937531126962611368284598381883054984936678532760621256791089851625103229411382375468921200376513963028845635385012291830684301587522400564249074178630041610693324340782978548897677922798404618045134529838396094501226926220245175205927359447596784184286792696075659913986074823251069895096161203707057830729362208606097610365914435174514941362682085212488401490766781495371131916014007760166698672422777056015529500316158915237919015332759256770897834803769905341012130097660471741589890606213337309014912568292003954286373767735844464316050846312774761998440496820596221823864286900105706530865996534194533358974697196969796811088388550209549519352952867339108937348323632165806097535796302145081161052052460707872818652512313245693492906664570549825629322129248672974946661957684393847179104036286561771350849750955017686819784703624450159320192185777658249123503230170625973361582442397128373431729474256088131991319186420431372451074381163443932781728303824552782914335091455477294289631884441018315593364683760722158022040787739774850836479902306857152063177840629868204724746130701287594036756201176809335985016848081697667048)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1742442458415276322546730273846432054681609,37765394689204368581541334258519656349579234736291470005616294328827433066585603216765636892937057163983004203543857039777804,249064842547031804167069709,34401264525765105032823350836502542,82973991663654615963043854097791239419300939838856126162254120412814488937449427303967460692381699897656380334097,388068877769407265973051411,35038538817944593257659794580946689646903558500587360824904274671138522864067707729354783421354356680523689105224400994672661,388071239078751689385287705,1263250449834642461330185178694444932931610,4199393665450719392253900005404,23139531379720118476514119491058341912680300266053288695587825309517467347721411774009298114723197097728937313574876210110495,354249403002612062446896464730129768481,127612784288133923303524505246169735202,25963316598693233331240442138239012,44866799730080611750315052947906597,115709616166,2099763927886437872923593252905,3773497558581160744200061100074,157130338400839574731567072427987345139819391393836,52175932043620924293243000566106139415084973123675783249114598796123333491608461385002816494654440780487683556371024554428925085875316323478171329601584,42270255077785405874425325301440562,23139531379720118476514119491058341912680300266053288695587825309517467347721411774009298114479808182485117268487512415903797,1306811905006323076987107808373175211171894,2703769857682865580741826781240,426754503997075399563649081,189559041062667210559603666870749936948677019779508540994255464935567092512533805252684170155812430535460144866925291611107729477,87700089654342960473470415625929112378066974285898,16713943590071195630857140886216781,3000337306230703599036698752023184872938149575886409144577134761476273948646042416253890460196078234837264170481771640472830147141717,316820247726415548841034786660598818990410832951501503638709639379259421948032432523197839136816920318942056334725346237788299355,25111423198109535113332885581654124277511383157483258131882078,38332820853851932544145497359139591573720911802658540677889954796249284272223222372769610057061955542623769960544,174183358352892722065280113246533401991406176689455383260832523572236265441480289543921669503469001141103394790228228188673022969137485422696,777481973821236555177448796920167414962934003232984790618794896664353681494968379949217414144967742315531966446733027611621947215169850945151083,44461359549411616743750903688962158,2416733410593332912086616514671,2248356640289046589891889733744,552514816676287322310942833,446118420186129790085996658,18824324472457735318339504377700467,3169277632975053034082530238580,186768216868048416360783676347496112246,2009142084206316353665429595411869469876343,1922010519275993548615007686744275989667960,36997581370494353021875997641023609,28559851265248772581945684219928698,40891804031323239267053499924095099,680960565358154879544881008527608742426777328198852364018596507120117318209681034317018757620756117483116035928334461,141578684861917544822378289598755250304,1219691643706588112381437673259745670078593,45367538330292227469488360300896523307605888590380704027389755474483099665803183693755312812993782939730303141831625660276867,172635677713470004940854173751437905732135485909225901786742852545666025757624951741140990627691421059217613423415474079125315717,4549891071638355204385110300131858758770991238,2539938075492379878915541632666251003600743648445480112028838261527824500636724127463723887780656713939095944812684132116703907782792,44708187054823611381212001304789980005384427118249930516865579100908863549604105569279556053368795816938579392052896190275721,666203901988619735556752625663375627421969958769993959129849393033684226465211514667576838838869765451826156108095626,5457542365090772873683105527808021161098611537593962067995091026367357546617370096195878971527419606700875243216991002763,1101598100833398757870815965617958307325277028198359180,379111964865851286549142413105399250976903342808673738025265227427758088866218941946691350300415612676755839219241424401777926285,19262640425305411345830168209611521401936457065834712597515790016150297402752920500734994623322964275371112396941215642904287220919804046,6369135378870739373596758464248178713949278844591309111652587350175849466571057914254878762041938102077424039120426221277425694756928653880423719055,2060145019191591904061881327760,16458891953820091007365321505732923084446474385,234622372461494951896500310352523796626,2009142086154061569830041111404025210839187,2923821086490274352327569886786342701539476,4549891071638355204385111628441567045143863445,37971087502988172222296006550790296,285804709508811731431063030512051757209,37078542593447568322761323724808348,282480259840127418054408643319870988448,8238818232178894969704495349659961732903673862134909179161819255810067362787205193195527782858181481509003429,562748233813112505995353076733941679441619436983637064777239704550699175517142645367695172610759069351648208401572009,8032388858218151860399957738627243,45367538330292227469481638879652917218488356795327932339719413232737947477284731276761128006296455965875199606087590648848556,343615579006593158382684746884321714349,198362965889591158927482790593818909050177905591718424515567440299307823113300382261566689206168497853016969951191434218032426979063077380272,30830500677841897104213321788596401,314022468434755031128233573770682388486108146270087351290500287647794215270156804823207477132531929096823882400243891,6369132329543569860010952611185502032833154522009266427999341439142909380213672731118610350715650816886403922613948728694795861103551810445101867191,200727544861498903604052904536343158969,314022468434755031401639914371542818451129644512722315448527391550048506728162216929094385893812876481838229781323963,15578673360393458889242213577302205,289788985546274739647263435732494721215,172635677713470004940909217718221667419888678809555056868498797135706200595707352833667537821182058156223238996721508299516780737,289791501119667565757524818067067642051,314022618778196461204410883314919377963649386090511747673806187089061678206256458629174019512911442676192496370950340,372204042496676520563914927684375879877,24015393153007870083274670648598727,285804709201811064316636008327815831753,2572472061417513217243874716720034663765524897795268021549780281934786609900517457570079680401759959415070938463209627851,14318020388172696730525442357800960131483148496,37682762693105587653467455813077757512416407830840007133539784039030314362817436424774516211883074594580459573207453009027281,35537307324328882912408855878770899,5051103673118555361937637220566,25962722369331634527283676212896064,353584626953448140462850116347560534337,233962301535226727747097546726480322882,233962301535226727747025482535372628291,4679299420636222197724618875071613202551525607835080239405451129765047964877252303288289110422585655452344709,37682762693105587653467455813077757506447800359672878789222355676670577628121933266828442393617923454705822154422737271103879,371662855681538370211559120433713090614284745410804016422105883692309331536463728680708258580258488802397662347684320231324492172,289791906777763158809924318839562707342,307072357372092896175060613997389095311,48102831394628740729374287241242177435863376280187487682582678694986197057354530287747613979096390442363264278929,2572472061417513217242234178535755327320638470489014979772395148982534743347828889576138936146265307888458315429899772306,2177945404801116462586411520497713007829396,2341268976410901087159471533793017685516693,2177945404801413604465975783455018405339542,676029001627746633457248976415522915713968236765797110772742523478013953254034155829849328419757223722270833221149079,281816538674303064078691374547804266904,3763492480381030438511077400989,334985658654310537019091834345407390110,40891863459700450500231559374447009,2595534300102185041685707559749780715560317116600172155846934876576860789850108082752976046039684145698541898727456430385350607741346,1017796326450663813898155357799849828476367701811503525,273216176219428579887158182430895334496711638258636005041971976090892082717096,334985658654310536871517881755730977193,25963197756447100751516811624718764,921570136329438242433468261916099306944085352131808833627187749294,34400779250852296318503275804762543,11388916193526560896631182449946151365831738697613757788174826414858281788215317999932379339375170818962824827780432605456992243931539647791655657906,24015016766041863045010915011600819,289786876145964189709578563828674339252,24015403000916268444427422236156341,34239074626770975269766216101765558,265862394982954168886102676221156925879,338973829449213585447314549331494150584,334985658624599976076242709947388535225,332934946894930164532674389519950816254400453669990413931778572437278433583551,36348603708481443163462066356265409,322235618232834642928312216610212811624909255681593116998272507374765275439260836992541316116875692702499962695639830963626811843,36348603708474949729382136676786629,285804709508816567281951479211538981318,34401432941222658986463332766327239,334986145461851585454241032296264901064,22068687892321207279888501615796682,40891873363221060147331911912825291,109644454175810627291097828026152649659129071423642302917987393285512134840900325714884998609433108941,18032255957216191292787578984677162781435333805673644965421955954763004558370756731368,2941483367563356061683125035500,25964425841325466393056656879297005,889012816660039536006311880263509061962860440328446451,2941496665747119588027217125877,59660640207495527456470687114188113810496836462630271270887931,30830530399281401442425111318012412,508657097647633445147390375035616933946111619221712514276875463387127154816945090785349126934892829864283728307731917539418789399222235298161581802621793098042984997375]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3592112855599604169665281318666120932031721301732522077334770185207603948288340686729549141020315660685301920535045193713506057353896433344197864439457039912880671830757007646521215117199096415093676911327045360237322502070109980504470155304966917422651561108027535307835945598755764476366722775317156866987901809149000460155581431741459700397708970732737343133152946875167069346052638795924448531219507448397168859405459911039978275639437074369549534648670501637029179642976129914557427204893624662792664856715693897825317493735923753314839750038771024335442376339705068560099953046903303360438132715470173560860423606437800031901868206402552586944726092523741758484335697544925821854343243402225814179806827237133862044792941475535283593278588820134529831858678473655751888840055662400418506598672730645877937941861090103268586366528887542023954867370906759084276544183595777847379928470527275658281900021243429786077057797728194197967212217674550317350712434363951436841801221342903559783972256783861663154586850105717982863557820716489602669533510787322672945326710446571709034933646550160156987950558215941872805846361626655847648116791182507264824142378932632007733681003852520888616534781722875119303416714858596255950064401057335793078056413391162348964876945712772201761007657282390105440647399345880254579386148950879996774324377762258236975172706206068663367275783846957698451232153587132250641733502592306434340024109078154628350316981422673845132506088266280123598967500405722061416148642273976196284488938086568612841774532819205775198551917697644550645361049522571551231438665612628593872903156135808014498249870623937891780601681368124333328692593816915266129897640837617229740462845544772702371403140956061744997081531250618689348608705920769284326890070561442890278958234177728273793403026538577579694428536377205759187168370223927033517326830803823451628192792477111351549177055249843867293909984144559788460102575379735529941227897794627665010902123841711106392686447475673038926059760003499720079066276481685377264040225798408451325942166362552978065241008737216659572588733279370819684655856508691847858495975363683412514319636795069016272833087511276040782133402351953229329980893052088678994045026761284080477880755572113034070246263725890630540274425346024380277547451709082540479064433629990735088065940502780559980116659309011371789559307510584474517537110785218898612374153745760624295670152495921027702472301459226041458166389680233430840328321617986609240434447833273201980434040140448869733545786624976566757471677530601177196281063791452511738666241844661111196785169033507990719696925276684860828780776602287283368929921232956380941688160825293671989971266750388387715454761062665983204078532661782181612427689834302727279430666953712923509870965497032068836476217647057663417736554269174309522002011883860276455420842084218222134543051688394498055197400184769930660741083923254862656129117631708401700528816190939884453377404639294549954166566468076173029958108458290688798633000772704646021636691506342662421138489705238592905385387063788412974097047457961201713655395664652784009723960160062499464346622747392111857948467610893109151613260645777642139046203891634313160654052278577929922546489494546867878723746361042877841643002534738552330728721017343981239130827296645100734324342017934546884239152675767104516567379279673939789427621214540514812102718777663375131670688737531358124583923440424019075507130739421749583312353175154828665215080377784251662781022219812908827022879116054)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [108522206243236855642816376481875316316218940891674,24096740666456999769035195000889895,64786877902654051446226982598888901550619883414784905366823615549859204114702346344665438784240990773948587287215,83726295914636741875783189021370814117973897133372906455220048068958699245947143269004730595684919125876169351863,94907467507473810923184000588630362877667284720558333423103682300073470435061771876898945705437574219583394137297045305074802076371323560794,1647138433985477494129939321339967562638339043787439872225583439346802935774287783835348876898143977526539815305807599705272883454813,201066703367367858170158608559820708655497336980413605413398618074855575676033048071160101383284180368118874672509833152093594535,365738202831140107746039561789376327378506734940095135204710776210141238998252512096686813150646053605434391003243475,5449923915134968044179806128252781055002631531126744498417910497522776148702017508953710283868013769575736284,898207368608240658768673407202907597240479186349528301412721001454000678367486545715157063048594081293278,314022468434737110161391121415244027223310136692984253361562460459117359335908250031681955107243325733660787107537887,665273915421749020871306568164976786647986762565539575459143596277793310320664943730449666424313676407784,314022468434755028940882679777585827584128373571629328924704542007068920986613121903296049386503029822148522081887211,166736078161826359070601826335639673482560178321303418253682418195734670277337413320343909093918249710174696320175734997307959739635854320639]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 8026822920204332376965968528025674048023798591053325507600319711491074826789194958192292427834181544519565963034380559472885296138771451300833044129205275598991839610810081616743028216655386953445101288546974877579963888137536598667359874994529288332454428323714585565478420149866322329078217196587985133376009195852210719589642491289071754065711904238769554593679807273494723590205731180762740161930946470314746718390965646601355416393213828014118305605883778670047155558331742344287847598622800309300586333458229489897681691041728821994788110021587609958308670614752814353755921641095519732740209599592246065404991328873148017647960469803603988825636679608710955390511611370279300194214208708557801309700615613100452770488010171110037030303006140454133086139882204200880204082356010381950858257250295904332759689843592199621115154079665678064233780283091880639078547138927032249885977807191642957692761219993582066951847614436550544474219312409511425127359765951867794967620793252306386254353590572540867239893735017033701634911477656146884109041680770249358172521650033413720914610087828152959328155442680589667763184720416526479539148851552344280022534572036876908937970590747485524969237420673469382973720876230374062826635382408477512851206673849969610186699957830676939066166138829318873183413460035268279713950813570916559697584700465925374606314960371621783202571090090684561093770023061109435119100475552417777155041008758927378222368041720081351074203200421044717278906298821839403291029859379595619347161761845612392857656013086947467749593984854844948471577461559585529364259442109148466751992691182640217305845931164780369153785313084156397766667206679210120665171938219810139572771803853924060559972393109199326374092970084377021069041727731872701738454922844651101014387502289007994450126414213077511972182055715907443982885009094850829568178707667799579565753102300075546934914630646464609979593499354017759416112845552923222906750344360019737645414408740850550982781090650657156424710241405378808001110878975921546905958090158158451069020534619005630788343897667089582359480466701931456870185086539545233895409093099572418966310894388041007955059123608279506132117440180163076337770386182006027929175538462470319087841239450575092438299652444611443990504464218328014251347402687478213078146586894467961477571148462130288877478785710279407563948041386110558598793827307573238961491634353894659145907338754608884949628843589887506432785529609520447309289502670553197199202232001795053182607647244595171179872199226329698645535751192222325457138836771740300448323827161259539323858298393212823045333999682870877479958792567065890841915655948402985263623609196987651857836332101535241868043986311325814183321384783697354796079294716375445111651559250053982245142328917714423519709390588)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [252563705030939839641123597313348871198,30830530399283615249898735058953646,173312929573678060991853142935621447210060000291640811970137115929539257810992586576020090132911885420449319078760405038096557490,33055370911573847314002214080258387755546458556502389825151880467648484504592508125446631969365509638092086946380388466009537,523346227616718024595189121431320832467777094867885795020176419320086461769416518986294006594425235487550811435804100,334986226650931676194527796782742382021,5516518345920857878089835914697,204715715834672573900997509266607875530,84776730046938696971980846140639459486599932552655,289791501119667565757524826864502842832,2674044787859239593324167931345,16714607192427304960334382330848724,23139531379720118476514119491058341912680300266053288695587825309517467347721411774009298114723197083221089572407581517915605,344805887039305545039685360954081146607999507577021251553115625821314265098967695162751691514740362902646291523806680,314022468434755028940882557538515464616255163994875564589535634478759632022920285397159674420825842668774010912875994,348267877170094058631378020885573543388,2572472061417513197083709911355518686136362303446020625117475917649998905531762977973532296283938254997232797450854573533,2572472061417513197083709911355518686136362303446020625117474913264624515672491188940761545145397164665227652103235806686,2572472061417513197083709911355518686136362303446020625117475917649998905531762977973532296283938255292542852010686391775,314022468434755028940882557538515464616255163994875564589535634478759632022920285397159674420825842506624630433883616,2572472061417513197083709911355518686136362303446020625117475917649998905531762977968215140872265639650981469158421669345,314022468434755028940882557538515464616255163994875564589535511873123109823302146423286975915373361188125015896335842,1674865130926685642725723463107479440441864561739526641132251607652315827746307325093819327240863145345887664835084728990488896579043,2572472061417513197083709911355518686136362303446020625117474913264624515672491172607207932940350917095044893274254976484,314022468434755028940882557538515464616255163994875564589535511873123109823302146423286956103494963146114059464713701,2572472061417513197083709911355518686136362303446020625117474913264624515672491188940761545145397163337026049998323820006,2572472061417513197083709911355518686136362303446020625117474913264624515672491183496243674410379330071393101832219895271,314022468434755028940882557538515464616255163994875564589535634478759632022920285396916285505580399112029982374864360,23139531379720118476514119491058341912680300266053288695587825310521852692180082710177692655060264134450255814903922725856745,314022468434755028940882557538515464616255163994875564589535634478759632022920285396916285505582022461552659265594858,2572472061417513197083709911355518686136362303446020625117474913264624515672491188940096931147502287548934917210371106283,1335383376261466225020112086279296016432794387056638473326577378888967323072884168320546913672710221533349705367352100058510267133542079412676076,2572472061417513197083709911355518686136362303446020625117475917649998905531762977973532296283938253669031195345942586861,26444811223671361471273696031222197111822323680877408889998903422862717904793496178708320455328317278627523703046399500330478,1774681239915034977670546373736630179758477112063981433871327369954028626543151683141456373105053430922327163494601376672929284204015,2572472061417513197083709911355518686136362303446020625117475716782743373157978535228270753638612939721858574601750160880,2572472061417513197083709911355518686136362303446020625117474913264624515672491237946074842044677646194288851251145844209,2572472061417513197083709911355518686136362303446020625117475917649998905531762977971538454290260879859675484756327376370,2572472061417513197083709911355518686136362303446020625117475917649998905531762977971538373160622465252993788967322232307,16718799163748237919385598600036163184277979874967608673715465414995039019514608483757914254568457869057427199150178000049105375894545908,4199393669582826097960979572214,2341300879343272075559443289185064362354167,23139531379720118476514119491058341912680300266053288695587825309517467338739387997158132004851036482408327736452983549961720,11107077948028596720710208405034489996519155196,40891804034951787901631410705540606,6179746449874856637831668532825816390420052114429071500799]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 86038721147395315981632894742327403646327133359162991584737284597253284349378599951289319751349171878137382229403035469403469718541775214200054423500537372274833180117585049731831312053945683036981864540675153427243345244461440092414050822101578449288228869666261707561596275671078440928292725019611183809246150368988239940526221547925314120167352025875956888335086751964403252490315017078825366282314809581418633727821056196035564554933166612437143455728748561243255009788917083682949227092823942970263260888262556331402904421865631457780425605715398745587603189377079517767059507194756298861755548859423998685538293527048689890505209954159211136191539122911939366070293577193785331227216848348029851388181140495174586298664964714240811929224091722114683884930383592659292357533452907666531830668893908722011817145277425593745819962019375983681725479340184433146222062577532358578785676453747905824797491686864792514868164387600541632420212120442513709528705605752461815076309609411681869811850231713005737749242162910255151313367712399272451091813048242323954470669749444248680794998020023495517280000708652729664591136670690868168308464394055101547164485409490973818076094063100344555206052798745435972979846964596953609197791167232331616052464585679528557417981304393327647328131473778120241643352116727209256162931757894124488580634339890687245446654783552830597246684547612940829809526575034390204026344248425080942327814415241863337526968849082155970403306856574102615742001512601773648590848805599665403777324976442385494751480180772358736049053412473717751241528825786352105414491579278747571116875321733754140372447555191411718561690469034698969338734783084033106561788245079285352848465173010421313968191473512293912153010408370932904244208452978671516493307901646616005294795980439709604944549066251804263822946129731582508055158643938717229156357867238528503767011748172703974132594641150023622650147584496116760539088400969588262398976243438817698990335592474309786348650019564434783074786637432466259813821390094024485697344215598077308643910233183759220438471040590830557561516379602571732846933178908802739451913343624065664995145137648702318128584252103904506011085262990362245404517572933985011607325131631939520650650577050005808625241025153031337945021913279323564801454230093304408046826379415551127759880706781741044432377229278628565474230983811960213709906646334828327199942504974305124589343329038851075506721937001483772030855013778862090481273602800852739978752420543909072134634042381027745305752380336298187295715934278774584516513274913503031197255225140750424289356492401177352974931410528380144509070885859861299755826501553809294261073463678186797708552006483191705701089271542834789676933758605179478400912930137399981892105168441859105707114862223539626317552608978025620357702189272774389556266448152536041022238379669807787846506777077732810243530001363156058899226058845030229560879397822548247150507242553520)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [36348603708474949729399737456830010,2572472061417513197083709911355524654197480059527798622403536811744838081703158545256189612706131558884515006723966215841,13986210987389466444236766153230152547444909618578678027912316422110041824154291454244076551669383280381690861384466186507204387154938882791313614499,21073691127133019772585612215935665066130636833460422550658187449602392970043218165178785474321691575943747683018236082890405,25962752060549764136460023461881510,334986226650931677965757479436548843175,3169277632975053031883506984622,3169263123504034410500541163254,571203542558132592495681015022483669993138255070395359675084507347780225838951927107494547398515067299597,25962603507745050016921226989840142,30831689227218593304485734334768911,289791906470754029510015992413751486224,4599946617810740680354914039682341954066590412696378211707789459171350605371085744382318786089539780480136866390610126609,980516218044207988565208049426,666207659656752173689917248832330490338971726299712661668759985910739203964401109929210985292609618186170896375457561,34400779250852296318503267751667482,40891873363220617479515155763832603,13384332785133133214245340335223712115789386161536685264274929924120448216936015856993415339288353,571203542558132592495681015022483669993138255070395359675084507347780226082360654231631258027683347539746,109644454175810627291097828027698681303769431902894764202729624938654832046744630951585824892696766243,4035079456979229426366314588914101342246680517780161103454124539872307704738658331613631753029346270730768757049903916836,2743954517935775131538355002810738631939928671805841515726267680903010256827309228630788585207400330813992066688024160037,4035079456979229426366314588914101342246747218547021702034795169635946534365453040415356907897255614751078657412430931750,492563410275784842085731761341556063283145104359550492008444702428619544395586540039420741191103176231656876639627047,492563410275784842085731761338572123849861378581453059374239704713623233788463481010555163865067415447068548507215656,1747805223165612392653747998189517231204137,40888108580347525053297802847783843158780465599981568988058979524716887724805176478002936759214468322999310329642,22478475410929869877562204183025570872851895679433453696829584841957460023929317200943420090262541177082086070657094795765547,33055370911573847460792849112384318197177565757178089925763421748899555897031610115138112821704335018967233126413492404987692,33055370911573847460792849112384318197177565720121906388451324128536394759729400514927334321256318028359282630752229648344877,33055370911573847460792849112384318197177565757178089925790388277584935821650445750101862681779992094333236233214049409673006,22478475410929869877562204183025570872851895679433453696829584841957460023929317200943420090262541177082086070661493916018479,33055370911573847460792849112384415978385813980523519659758148194859268245377703620007645379062179386626056821764672022751024,33055370911573847460792849112384415978385692534074980706938268054551362292015891904173905988587611771513441000641222160787249,334955385490206925236615600929045243156729574195049013150179160266480744241604005707800057931484924502025744643368754,4035079456979229426366314588885582838760219264760270315746728376990056716582730918731335477222993998705820985615085315891,334955385490206925236615600929045243156729574195049013150179160266484398085003760928314806782167372240107665438648116,44375954377106854717844398761611111567167800802625269416944365715956450332633498028577997987621014001156629518148314668836661,68694852760389710204510873624748666058370799563097684647448702434795097675442820221031182511888390238852918388534,68694852760389710204510873624748666058370799563097684647448702434795097675442820221031182511888390238852918388535,33055370911573847460792849112384415978385692534079504166869685044385061169254077255393763849058666886760030395204315671275320,33055370911573847460792849112351016736517833746653062224250988030530668369595156929242215220254564950835137153130089039374137,4347773778153816013394961051148852997768662369019788743223407476540472595013992258676298573538249207176960920560045500218,35121170814043374332517584449986825477849457168338359517202790603270208426011238394970074599160207088454566637479830109660987,314022468434755028940882557538515464616266924791533343692114578572158434415459336790397545340009300858270664106288956,216635893544315793172674117887772238740048475593747733626871016840091385076068320695978561170050467612170242100641331905587947325,285804709201811064169026026941120456510,35537247895951966520913191889479487,2572472061417329717194431072798111789314490749994944587906898104950954128415161983190693731882234528804352152997288060736,2824649826625991024965102476935832753012731966070958092723123206728206462248460448871842285748417539356485303994580838209,2351494690212958613880894134919931882014085154803106395008551915862600010264547338059223284607214942907374260071805963392378975921986,2218308390974365355203844231961817088089778717736575770796073204336009864765416211572543622889713972624605622513529652482014988838723,1414231471828726090639735890383745508617341246202237190010182191356073674459233478053627393527039275692736737065927066620635023255365,24214229234569233267514989086159534796164295116176565492622978552161599501135300569038902490987365460573360579839108628086447145178212167,777481973821236555177118238670105228617328432862092117243648945578677782515455347461506678444964851522210097031125467547089326679235325746849609,1263271719916741504847717972698755879937867,184143670566337494036989576667345476590402729405918852684427959025316516901397370058604510729475239244287378668934030491912349516,112496354532402129203304231190930091179697918961329848215578445,2345663468711097371873739748816150561861351091345124661756692143384398,45039895208108330088124845924637648112238338134034091017420768204532970257675931047542880636433021900850872986203219927607120,5416986618299176601299365083204481392476538183914217417679879905447040021805679996509132407938793007886313709550438557521,46028594299082476215224187032293883317715920921450899927496005793509631999012390236588031480684931895085407910544980150691687,233962301564951795799655930492403623784,5885300754190618167478526868709591219836968913400846460798,8656052692076145239731948247483249339450774459603698689929,8238818232178895002298564337014234760367852010706108644024408286452235898249972226232524637521952541281200026,8238818232178895002298564337014234761251518187556037196029566346168035967296078020942066989604946796467038172,2824649826625991024965102476935832753012731966070958092723123206728206459690743358771268015033731008856125216040289413087,18664326275658574955217524122143568267998264994830195268965932105730288507686059878133697627907354957240679799445839867131456488116040552028974008225058201083205883128126628058980014991359]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 93599319966025984329437941713457923332058818617784227369865976830983073263517021611446228624602129650372915079347891194970961918024066116547795144471015929877866430438763387321951890707557820942992639745526197414689331408567332809187632812687923032514234389372490945597872377097855507846882247525833903750256000404991079097552528239619160317484626315452474915254373580380071363384054429452481701015521304066473038213911074705346914562601730364877882489027064021493057303281583484722505166680301342253584629282139580197606715008396927344976086774815886533403436485010543272961326432439788011834469168230691359232239740759445122309892508257374930147983182225233253138204392926422504714029458748054111240010277493767351303254870238382874605247717404949711198483260117358628073810151316677323302949169965396343936292838773889996185252361869350112012675914071063301631830229887444718631016484567457524803908074067740827754451324183287881049950504690031707255578139519946917538247026491808322215378537446398146113140717541936696695647636144112279768758217193445391468648182051505975019574218774091765793698384395505743995169939772852723563603831295551182552578060026221364478072543746883514178184056642724864035618880707588538800840218497221600300157128056963105172421601930250309151036552007158745928176889940504789066269250666610207375083388993482473167556589009301019312018163867431434965904650501146931223136904860980849111990722787040821090868128345036775609723332687587311025516009118025108139371923006561422388510667969932325995034208640821902808859323545996312941488521656619567111355332987350429310289563560578551867727623831306386297896534352629571547241800730971692825237142198791933879438826409109291041329909547239339466746774575709947768346595545423438512496069236645517220367557099289405816460124491910324017387555916742698603439267800668462299901500413570500903652188046961074560933231107000385653921969815183116304977379249062097731235537817971720401928260197029314920375575256127799396449338741873834537912078024921522069691778829442451104320461379497988642594522039343584205613560928426424407840483365168571574980173881531295268456681767501658672906344314737421138801862305309300781842657118216147015506910001357472140472734691408090670702454783242547246761899278838001150011645873024718505354148421058098515537790336135130243386004193821838176532509756212826501834838402919846112315514534853493811512954606660847237555604473933794403060514482293018748811364263762230915410348835246966893302125983680429032042983440898346249457703312427430628781217101650322726835824279488641254524366573288436137102741102717128424547767901516752859691810012278013278180019144847731222068430243853776943539153095339129000488639965081436622021042289265251508809732360266346961560700685191716303996494620862283594921026542053050539006804051698155067615615615788464828069787938426869443382306920272317788548701359566067145573346749298123775320635320702990558862954198632525570326380302876487422442440894320057417483026049017916331422405123985185141263604131567311290880839327322360003413088225888285912568)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1005715116232775268835273966920682954146466309900648027835010777154813952423092312772524980166253971875902,34401432943640362997688000956508230,25962752094399687247799226938992713,157130338340949876287430885008577976994106300606538,21073691127132268110509751593824409076829079989829800960962354489463804032389048221216132151382310120580473959822995897821410,1005746011282770171244366305794345932976975870219982468041339498496867406918774614852983766138041634236795,1005715116232775268835273966911635592652741034906588341560959725688893710329807324712220508220605411207645,1270792609760335766703400719935359790070670298374735842981240839735623951485637270853674725362891973585635716057590233309433069332785274696369117293175068741956632747667916879971035678876710840831]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 232930797830683049126397938969393503920253538995796675135787677101659842800698327853323558511906277206808993615576756463783161567184955221870953318020607813176809596750583287649334768363017723799083883383334259732634769759939058807559335912109472626405112540067395825990201291566099784801760781799901977697036620201356672349320486571930778633638064761002144985779068171875342326887867249863837625410990299071823001753293913743969513945167075715964486971114087359034725329467555315090400371173281145237878637746910691450468098920428456929136677103415234599181340606593101994353355476946236331485941233374698466388275745517353884546243850704093365492876395388019277484429335519206453773763676394222738631430273146428834328622965076673115160631156336711376728983114768362800173052494180677982271047249738765789045830363218869485294909328885812357764890731752201454897632479513362807434943294011273481902151521609451378963529224112677476139467846104508336789703717249213662647944865207339953724146270703398826081822605466117490143591944463912344995186499263318217082129752658021725881327628556292911473722783601995346752208593647739960997396344452539696827175050033626049901174499515595812432580314418894810060424704674881141233908678099821025871712102143423779774981074536218516857818660936200383868552163646116328801473008273458939446715647429905332626810834402921034383837621864785765989487401025488848987636366060138737227219732586833631457546150902549743849864586634495882937745592081820128976528401295120835354538538205156506097444387223951273206285006343532697488733942005199370264574757749882115715364310898325096934731162718331435432518360140292799064475269827661880490092254394807832188300846244181429484264478349909455607534067819991641474670414685678598134287171280469575325837878940557396439053988227301348671606517209669184926904654746600423463582591187706112034015039008877410062748647604377089104442527223846021823280052685950081502537145318017351904272693559737917906367938646760743042648571039444895372722089249688665215954884871192717537721038344933285389198923236929019504352529321936481645710143318429244781733655553766615207235268638589436986003008898734914062093868994902193607285673973994517487143337349444760934547178029174228853591649583875016914931961428726817128896577830214547866778871048687923531324711838496895431942439783658584288405672723323705248821455418145359273867742178389396107470919942037060052144749199759087830874310380822896398951931063180108257130396472057453727646361416732805502172786111180584129179970771839000128795231401255540322277095597057130753751016821379149900396215669854262785772656060285529738314415180109913566085454103463886737087610086380775372604043776736232440885829907610814780943704269623926685352354734820204)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [122767958524508699808993404164018016681242802112620647163203091514757532999244058192409730007397673527,48253138119926266055959213999315204076630606073358060102597044011441895227564588556705096818149102975707726850618,117291082251855400330199979598382235847565120023134,47373851183566570334950,26527443219770142546153884990024733987126824044373426648654782987597941553109099235862186853739368471458919780510497295674087,26527443219770142546142685445327080595325157452855356799125184655873605585782355422169823623679524460605003902383525720074997,29208918073456638319475421128960759,252573197228347327122024266126348167930,676038921945012710251451230326405149806590287345156047606148812180883816399646635920715690583252729853347941983562524,395289707478435971530584767312179283638469164736947902132320072198053169604161521396045487449795277383698534151334741,5890275649405061774409083740150781747635572009046451823360091101311208249907173160578813471155898868182395738,48253138119926266055959213999315204076630606073358060102597044011441895227564588556705096818149102986706064354146,7358114763638707509245939032986717630876118325868225311944265570523049272388631821380908452125203455738489705,1414231471828726090639736349159632605592125896915328609244955421347561835913044734051763602399134786673652963593781992384186420407148,314022468434755028940882557538515464616255163994875564589535634478759632022920285396916285505580399112029979958946669,33055370911573847460792849112351016736517833746653062224318382960684873005463698002052216624887142863683891683593258019171188,26527443219770142546142685444726293491800874362589676164948058713013195495251724194122704004205817119530984497290669629483895,42269215117471162128214846781696888,48253138119926266055959213999922362228671852231068878395511582755947601902201014003220691739545875865174836095887,48253138119926266055959213999922362228672514839171254326819705832848142880634354124177598617391008736276084009976,257256626018881304966715438546701891703123115041186549776202581688810653799159694829608176691491047424560873389508209870549134335]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 894805686895601233380149359896380431835152922912442712374632284969208772408360466260646755133349739038712646035593705209372137407877841226318929225165343818945356347138914660516030746815257043169955442066192874070231355270163472017380611504415697700822717489468472921014471879657825662707469206077755768673564776717056544391874205821187580090086648150049466090204116538076224776582081912436548966161192495095062901578220641017074582968692456594101178324068622814035143881423713659500128721072696288253115707033412980505653607320089787088606792626430454779028748589499217762663754217439591861845790806621537393096090880696222349633770330939403918574328124752445946549911164756231341599924910678353687725828036899174783833744008120087001313794450401241267642045661848734017823276225895816479416646455807889703162091505682117967686723356902200806687068720640959366323993744580023459833169845364618568267448601610755974127133423094283139400146461498270869648578117642133005809964736117951947480848858768118138088774460230395144698365139327128885584718015020142109638101743871456167158361936060485474383003540585023690650629800555419134645563471513837304231253783012109599298790223026723484589649091216555815254410844662533356535619813808478890556803973646023610335356774396360920388522838508643072414865622654629871269972472239723859773629973964499976091142241853156566901978323573458722575784493506914163511516069933207529294289935660574579906289666907366187598780094095129728848228976557214437504315054737418679029947443765777088128613993751389119887888045208782844725401198722264066659149737167217335129279562510004746005668233128266566437152520488393833355388484878025258273478147203762130531869336560673609496814578231452520005715475951682198872933276012722703792972486046838733346919731259944271727869549847276785155659042729454815794595271167083508702128048465466843468890840784637828661726667817725513761404395246618536796323261595013431105639453015748092455627825824637867814197379982871952263740552337641347121065050692876576742247983182950406167587386950493976692122207591396230189482353980401728960036230165990811690058628468724360339247249247123062307307253452532212677842464500773745899747112970712980278444083792583896170098016411604364002181776166588873044040096152611059915864042601736690889219422471657899192204167335185621610843396072456998798863002587323336546842672340334374445821297047658413041537440734580469335279143676424788199506620531722948990228519553388838540191296549886766951806134645779505675184738315312358728715647753877548431118263726806880638788060860556843619086445427333154620174247430976826535312056306034662392353875222852121600749469892407393330653811842248423989266181293026913920058242549673796623344520263526777940965424080214396352085248009102958699771284135491775895914352700961098706557577574485253)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [5094205383538313009674417249355014964422566263925434243310896289202356535204574010373983608110972730951445098698587089939,2582563900555343344684860054601299565819645220444213823350530179773067289073369616087730658091248292891209254795217054873,2384669249873474457298427959759315256142105437657209693651723854649260073380115633076997177011794912905040537419876976292167434742939,315254382392009685630476080883947700868662227161350083179835679224228684822085394403107130719364397737249975149112476,38483200975587119827938974717278720202028337674812596350346759805033438403906677670970738662222731129128472390813,315254382392009685630476080883947275895016142232132194109440564377677901151078687013577495953914972710884430563093662,4679299420636222197724619482259400782962129014284684887003948340987343031369448642620712230087980978377174175,38483200975587119827938974717278720202028227246871047701326160848939641971499438453227183936037848528740891602080,315254382392009685630476080883947275895016142232132194109440564377677901151078687013577495953914972710884430563093665,4679299420636222197724619482222345505044365557134939657905571355929304021693715517939546501798098265668955298,38332820853851932243760082798365454375513749605354972927894802926610670531062150126790745211233266904670853508259,35534340886376417537010132666816101728841574820670634160963460478314168081549750455309035449744316191730044053998553765358756,571203542558132592495681089138469026657974421042755613833149120684110873120000478004354051445056249900197,571203542558132597469095808185534018573847790023714608402094840377135471343716813707153886428444686920870,4679299420636222197724619482222345504823455754144307315428069834306265167953932756541249050887935283286879399,362230531884890830047179770784114715817,44461527909256959555468289969859791,42270492671591704640658542677896400,34401264526974473646414918148336850,2482854356947541183366868096754384143396051,334986226591489999765774822905111915732,157130338400843564443795387540773098955725361032406,433460400981193123267313201179404277669428922371212629820049893777095048670423263462381073388030243417376974950214871,4679299420635955187102522043490497481546344548841114859786602761717348434422308296063146166076889199225711832,291097237868849395358819692793235148946987221795893194062799313601065852114556844136952530670972571403322282396873686269506464989,34400779250852296318503270167588062,38332820853851932243760077824525909893523402054823052552130594232166978451003273466287668082225449592086973230305,571203542558132592495681015022483669993116862305897601962961765590304111944173479184933565305231992007906,12357672544497145865429144469986460829520520472930609261975343568262223991348680769233612900113562931490842859477266414502631779619417359,492563410275784842085731761338572123849861378029272877154192919431790304302159978795757172040812906736798316609252650,38332820853851932243760095730591045819795623230513857276676445991425743477200425578586358521663625199696815959398,33055370911573847460792849112384391533953976520246468945521432359369915157663564039004669002125799547863761403063158213553540,4287252296636154093324900445550946398646588573182003805314076820721417259355734844335794793562573386149117462940194286982,2572472061417513197083709911355518686136362306160118612951611886363649704520146082619710007115053243835296383055255678343,314022468434755028940882557538515464616255164326186354120069810347125208071306894851038819223075626694598864125668744,4952056379684330959547406396809,4714346501600092891179363773834,38332820853851932243760077824525813551788960448593208568058534164199598367102313607177118095768612409770181242251,38332820853851932243760077824525813551788960448593208568058534164199598367102313607137494343104923323940011617676,38332820853851932243760077824525813551788960448593208568058534164199598367102313607177118095768522317986156096909,5215248346573636867732496397891746089794529907088637672960882265361164371707025357993289166806272183340214779665092554126,5255596000918744814445870134954293150330931560101594290348861317807111990801038501659377375451274336956400766727166733711,5406899704712899614621021648938844627342437758900181605553782764479415562403587790407208157870032413017098218209944907152,5366552050367791667907647911876297566806036105887224988165803712033467943309574646741119949225030259400912231147870727569,5336291309608960707872617609079387271403734866127507525124819422699007228989064788991553792741278644188772740851315092882,661253249304098706213301401758359544980046163592946870105075357224162718076304667884779982413000120554775919238163859,651402747755000086410231641733323641528776228775330508438088283873101287633430365231926415849278891644574262240587156,646477496980450776508696761720805689803141261366522327604594747197570572411993213905499632567418277189473433741798805,656327998529549396311766521745841593254411196184138689271581820548632002854867516558353199131139506099675090739375510,2572472061417513197083709911355518686136362303446020625117475515940013762690976823686383773089310197552507024138456640919,21073691127132268110509751593824409076829079989829800960975857501669575696101736549674523538152848961482969590544236693007768,38332820853847557542037297174539007129469578728825343394187387182168619386642225960862515903865818823395352096153,5366552050367791667907647911876297566806036105887224988165803712033482908355545484129490264880683121107787170352736611738,314022468434755028940882557538515464616255164326186354120069810347125208071306894851038759788652900523317552826396059,2040857530550633204190074135414366215288375071300059825087693409693038854110721033764504171737904060082778313079296273151898234760604,2572472061417513197083709911355518686136362306160118612951611886363649704520146082619709276829461639907754310619982048669,38332820853851932243760077824525813551788960448593208568058534164199598367102313607177118095768522333379587321246,4679299420636222197724618875064186224583613336009913155280582783715771285046669141482976947572096593035373983,2572472061417513197083709911355518686136362306160118612951611886608854984311616809420705501877909459302626982378688589216,4679299420636222197724618875064186224583613336009913155280582783715771285046669141496275721973744263256714657,777481973821225461790491243253609889050006400889052682575685226496271835002122741544508001700799735511356938218980316677338378921799770490121634,314022468434755028940882565691633695091800331398654797003570235766759367863138366920132060172724808871003251097578915,21073691127132268110509751593824409076829079989829800960962359426379676391704118005609921091487526585796609666003843126767012,2572472061417513197083709911355518686136362303446020625117475515915487840784194092481679820738223460180250214364189142437,172635677713467540361295885056609559157383823276685729472203607977689893089449304000811205979833197924355017312562565191234071974,21073691127132268110509751593824409076829080012063691677299604574095403753818895980560693164563073311553744281677856449342887,172635677713467540361295885056609559157383823276685729472203648422548215758557037687921507280057377901364326741952409700246072744,5376638963954068654585991346141934331940136519140464142512798273934393367387074695646029975259099260961493515739838131625,38332820853847557542037297174539007129469910039609936008399823845117023770883574287730324504961039105661704711594,4679299420636222197724618996555115209397678545096730497359598006556223007349365611058492176327404269235973547,314022468434755028940882557538515464616255164326186354120069810377057493202101661306238464598004518855348985557790124,777481973821225455697868463012514383005545522029404350295645871119422886084255519487156604772956094667645144761720588641633993643463811839143341,22478475410929869877562204183025570872851895679433453696829584841957582629565108649731995938656437436798792675912817863404974,39335402615081209150856203062128404474486574079435998072054450887051846136632986482569009012463319443193684926527132361928111,38332820853851932243760077824525813551788960448593208568058534164199598367102313607177104796994210762099959901616,314022468434755028940882557538515464616255164326186354120069810347125208071306894851038730081721391500225647397154225,4679299420636222197724618875064186224583613336009913155280582783715771285046669141495066796154129634082008498,4679299420636222197724618875064186224583613336009913155280582783715771285046669141492648944424823985138675123,314022468434755028940882557538515464616255164326186354120069810347125208071306894851038819213404220047605440134098356,19535210494963502754188721846348310578316094341971921877492083710774244459291744275540785096825937944315994755875323287706158871454264757,172635677713467540361295885056609559157383823276685729472314224653677164126991347721716428035234022752018461418375587961021509048,109644454175810627777068898572988538886513312415706652755362235578912761144601188220629087313260031421,60277676143728292182753354654998100585780460645384375780299947529182822838716028216347222196165359242994782416321,2572472061417513197083709911355518686136362303446020625117475917649998905531762977973532215154299839062349499557474315714,7358114763638707541840009113210822681390782818358380149468618146025048234813393063835112228003379207957753284,7358114763638707541840009113144117389745373602114151742552147958518838894591649724021925022030987582381338085,3044662790664474369990062915970308070754816279399087482336863591124086163226842774437924089697521750543276090460918658409331182120447]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 111537731882476516373843975073454239098803773129368661086644588977722746221045564739341621316093040762784545339083418898028663018622840657746201907050858619235286828899406334693100514201112451775241739438721252838907041364587933514856671075683335761286671487491164520885388637395436864609524006576680784332862846738224667027551730790016227897868125835012220728459392652549543000623843447425240736327074650060806269766690409364157580430445501902710473008710372894721637680749272757634733656952914077012670725256841887349247720172928645276799239606871315162528546241713470458435551999041474108617517761880291791036995799955137295285345174598955028316986112609036946477805732310244176222237119230118831431255045446191401249244753951853781013778321419116875033106810566349204828989873231454391333915919572085642979776198795194355804678021116108359644019866759880108629336434217141426888165647971263216835278353159213999358455528551751126456523998637779581655937573332952132612511736948565811048683594419363851319973484416824851835598154931636426483862741754386208793682595811891250172944062709772725491466851165099003377449785532820419717518617441997170794827448803364773072248466809188059064284735596687513554224655875256847418239355244698828103312104516901507073579849967552565504893229423044855398972379248077642362562813088273991019426906648452526435845658001220494517011654598665709905707266895974677883719941038272538030671236696920874833238780364210796324798119539444344579211335208700407141414134917319703139279152250837558484577109285009630582645277626314179358336508978246595102318677491165967006186538741231548394043803151932355979818846392761473357503726841654828183164956284322597039248655333858647454515756457007275265949318507190962296958179290453730034341833686651648323121031110732772581446562296119380959472633931713949642642566659116078927373735732522217772505298037444667346678972737764059308615675622027271301298373595171551151543169138869828201423082732719688466656781528502318595746358490490996584085125850181623035615775862535122416580657998447138876983255404473512168600744520421665605985629144106616143649606609000572723205699757516571188158020098599714519938550960686478472412438457309938954057636857419153947298574572962158059641224948373205286922185618351060111579128109196188742855647488338933035054085705403183847951904928281942329281940434973022795983154980462295376065532520216125727915162446504120995416190587415269313922850209061800410981324660433019424670020625111003982952932690370089268257886289476463550821296925102957874158469219716068631221321892539980729634777263638426195458178012906340634381792312471801458798043034214645751532778338551957657830394738663302952497447322750260210252951376266516201686208394186175686558569280628382244080689414962363691800132929702906574573856555028105908328442316226589403090059650878458437986549165124800737256650228857829222336352443495246297624451509406212031350995751748204158024243759413204358573236108914419713992951062770245368216740761486431682787338602164602451042338962344388705732625860897611712195222801578897430043895375859910902645826891577987058492)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [315254382392009685630476080883947275895013426367229867351226363309610637442038396140698032134514026438619993309556235,3722385135804642839337668126577504850736900234156316708610838692574399034711404117195862748104463792136329389580407123469,233962301564917945138891016515552587279,109644454175810628262758390801312288489123785527261372544648467876297815004047802653068650945259351652,22149629344506439408336258877435495,21073691127132268202256426678482072799828341419587042580837354177179232660079428069084247383254430663397796444271963095019120,621853948702156020118891485930508362794638630123899983538409004929706828510636048152572191998009484310471546824142450,5009572180864874313950528516354780362369691053205831871844856986986629865489194994289598343614353392227430255,38332820853851932243760077824525813551788960448593208568058534164199598367102313607028547155248521097288278454130,336186848563965987899583548721911566303271158484496146971130965758719992269507388867568919834069366465282171421699996,336186848563965987899583499829067483994781314663985953799171804678491729630412484828856875673629067342195579783589796,336186848563965987899583520200921099083476866306543867579184007875525893285884330659689312576568112599529230782541813,7428431793796150505761982904543847933307628847805569806816794680819877997791348236815088426196295328692744493278341470000793050595641195501407677590172613062655]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 28373292348927294238413657399461034691038753008298870077252106295835198987725299477456252938681102607100877108536983845983539741543874557468306595138893127733405663429288039008094549646122729873035892363484545085804593219002567709527487138109884961911456708289741988619622865473311795501713519108580411552719103573612142932296090719948274075893107408921097685443692183151872377057638527650198625727890369089449901934237647875660764069869897171935549900034634425277956542461556612312006966058694379743692342520063417882359297759245260227820371188813983505188744290962349780821281421522976742427127272948407137097162135339954687056873325744990451425308846249481523467245526048428608490696210725214763763829170670151458841058736749270423720109914638278349531843852046835163410026131880772405299131117567038965042745180873007823969681609878876853424202754382002730723856540084072126264604751415242977043936753336986002050452126967394166712008443001567079942472880258630651193041992400783695135926257517603992968537285466457526414919035982967004434184908691134352823614115424226416242131247633907215231828045386320071732459791473207931049635520423478820836251224189962883008750471756329550237671350692587408795167771631450201490259652121102397493625946922639410452301705071836412231946187423919922121928307190726794789981148560709923374959690557862850758966696922076435321182176482075309561896639455782447252747950049172546892122719192775387863206601888692244846926858173120891005636370472245468974210751686617334351601988602084877417670739039170729312962991148945966104150332451946284353383064215742130616344251033135980704696486574720877771044931039688273518242137359305281528445308996349393358473769138495080175216011884878128063172609219988330901498182995408666271496273723183773086097309510785965376795793573398187598673298043947191944719460645426992796815710668388241068625161921073025354484974172755463558546874796455103980610169155198072057964807909219762264032116196035038173519790972779644511339259101348079196761304772062644180968060334422944470912391829084044098292534617592237638187772354445390747549901920378394669429186425060918433381118133943218065741183768528653265772752257766550784909215189545097301445605443763597809201038294219300052302401261523989213734371434021949285982045429028095590498235737662480026564991517886867479355550579675427673904218303909870070708100441560090033813601654853674325777659155483474619030744234595463938601670641267794541562352898169705149729751491256761011205788401409349737878116382420800425426191845633277899754610625304834455233449685209649859512823994515110442287930337860831601701989209835971894540604553870608767309278976934811315116798773235764335965438354936954539190506315360725943613038335341895718502969685361147630811583818782011858373948272997554444675243232919839342021212977643149364189190425321)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [314022468434755028940882557538515464616255163994875564589535511873123109823302153070157250331446943356397703181480133,21073691127132268110509751593824409076829080012063691677299604573091018379429036708820663048084954824087280674867316160311494,2572472061417513197083709911355518686136458647892241151525802627663121894731442886986935312221492263984861806300613423304,2572472061417513197083710745766205757331608964028961530981985179266335216042823878652299718570776587672525162324489777353,314022468434755028940882659395288606515216484499364656219295277545795337343965004810888529130909112170050842485960906,2572472061417513197083710745766205757331571907845424218884364816105197913833223667873799270553785979722029501061733134539,2572472061417513197083710745766205757331608964028961557948513864646259834878458842402159794227851953675631962881494462668,314022468434755028940882557538515464616266924791533343692114578572158434415459336790397347253884913344946466979950797,2572472061417513197083709911355518686136458647892241151525802627663121894731442886986935312221492263984861810699733676238,2572472061417513197083710745863986965579832309458695525708431138978683562136328748184857076415144246496220513504107540687,314022468434755028940882655321216775359389094316027718150591878211646769517067087324064667648595766753319627859800272,38332820853851932243760089760890719648363478732408659091034875548022251871407396742413005041730721574026760794321,314022468434755028940882557540008527098987481375883398970213888643790746233392409645880669804606114525837198910140626,2572472061417513197083710745863986965458385860919742705828290831072730200324612914445466601847529133880399390054245576915,287035709996602107966749037207114881061337757902469439230371030193805042102233308959988080940347123626927578162461455462575485140,2572472061417513197083709911355518686136436415811107586816281302034000226653135059149879509233196688128732297974838833365,38332820853851932243760077824525813551790396092716472618666330392109183877715510778794764963141555169406725763286,314022468434755028940882630876785120053963464608576948823132395294807181416552122514612722778637087222279407667359959,38332820853851932243760086776951286364637700634976024886037160551711644748348367876835679005969936985698628382936,38332820853851932243760077824525813551790396092716472618666330395763027277470731293543615645589293251327521042649,2572472061417513197083709911355518686136458647892241151525802627785727530522891675562783706117751980691467062023681061083,172635677713467541112884647350125340629057435922510659689539844312818520915713140564098006402310146692653744406795018835662581980,4679299420636222197724618875064186224583788585536678786458292284193015610072694186864595332414740619386269917,2572472061417513197083710712464745097599598439001260085943196964583443648130710792756102901378621304331082342090103959774,1414231471828726090639735890383745508617341246202237190010182191356093420916072688365037979582316957879992170741389632543551932969183,38332820853851932243760086776951286364637148454793804839251878718782158444846153078843854751461226715466730418400,355404762512764779064660179350011535420827186641587413288388154702237942159675095717937278708297481158355097127764264818143506709,21073691127132268110509751593824409076829079989829800960975857501669649264868261235074427649213164984784518619248427312197940,69726994941178294982382957211607333012407739996814829860536463419135080804168081768396563106054123898,2572472061417513197083710745766205757331571907845755529668957430317634576781628052115147597421594580817249783328085750139,2297891170954205177217217212796,571203542558132598463742280996060162489414569357725013750453027711536274930693160618411195899792578425213,4660468099328402600426615083319754279723607354089151960932576676738051942959860929440302082835531083129126173290455478654,4599946617810740680353546907810142984300564508428302354090220819877156602958284168226488843397060364988199072731853074816,4679299420636222197724618875079023896152285902793539761847051062071224836656635555832088063018260153575256449,28559851261624356414425208422183300,314022468434755028940882557538515464616255164326186354120069810347125208071306894851038730078091957674190955247415685,2572472061417513197083710712391407823744115460636899188427510825678896519835762637325274361098290049794671695582317359494,4599946617810740680354914039682341954005881996243834198683618200406335452410995787640676581390341412309619619717506511240,4679299420636222197724618875064186224583613336009913155280582783715771285046669141503529276891432038304952715,16718704890270787208725087317314488035642368637054517623664284763346059715092554637227141077931236777183366464260715800819444674935763340,34239074626770975269766216907075981,10128661091754713862676251720921779440694811138050926270402633419912785443167421847347881751889428455815754126,138078713597989782307940356979454763462517881697903333838789637104764965560850231940697712366094234001,40891804018022546440055358974865810,165507709651093318032273053469594235284,165507709532251074260876547076057084310,16855311718504612098137250607937958868818240651773038977033640999128318110904583894029102615736727,4679299420636222197724618875079023895600105743614172585836084113165313372543448636558557200912593507145855384,6369132329543569860013660544370011463376667270296386321509796484613032099277293858878558996286776423343417647659754085735278250140550817598507430300,13986210987389466460872784317874337775833465861298627297312877115911630988072253757680191962166212765131513016685330353633588817461434494987058393503,21073691127132268202256426678482097253212482802475974929524779993958575482455444600004618519077616117198790501689615857070496,1355818552075101895181571486076257497788835,4679299420636222197724618875064186224583613336009913155280582783715771285046669141503529276801355647711031717,21073691127132568779013284438789266307380760872558371791433325835091986157852058044529169325009454479449725224060174613983654,2572472061417513197083710478767824774155328876150661169752493697111691171892865472736116174997113496570000339508513583575,255319423428191810197665287797603999298487604451459839768549828229735507430931240995110586808526986402364478669123973786320067335365882572577310655322608424813049062191564192854527]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 21574161646606559112460035661940248701411355439539340039809416011584706436732699832091816224203022410402138466377348239702888025535297757724103583332271807879514620735091816009821359262623432777335918678795657586813913769105485924245742886342610714852093814321895663222326402894509556246024397812183303123230240126380547862338737390654320100594715344578435355256801871463829158780200533891896419646249126046857270969007242825618734507800095678208454412318339446489120087257118790746974139750891188670381849787468149198677122604082901018063420099275198526096475470294072700341302099244129167201686232321633314852818445500181297351349894455388268453729496886439268370778154278667441711882896506057336908869268198954150749780772994103358091489706950632410423107616481113138556854494770188086001615872138852219971622233865743304122775712818935892309379500103706415927775085975546583546461495878263420129630046638649012424420432535606804534516439129484493490834286441106959773939111546683126008390271601868558759691317580882959182643687807536463695235719114673473274077213720145191894167351756573252611882861853053711330345240317896412396443573488329523512501073368708562288763532167716686372709813129641515833643680453308763041443545677361418556432078438711930662466209119407341448747993526899267523992294037915595565683006067238164180043453405037158150375308880624274698681628767900062335696368609477852482648744275300837318829934661558501146445330706725762720431800521140898381371725000731047928792802196167063593718551224082355024298406958358017381120005921920822985442214261214324592203375746202622007828181210900505121295559417832333229301933654248950236357793249675046893859947050788299893293666090776648803190706161488124162133515963437813487598528239289556402128272369244771418162192301183131325248480426903053344232647444134809143651301816869129756044319032194509802779725105911383724077287734726936639808283630932310199266082157812044247673288431629344896349188888548193505152577639484600844884505914485371211540878426781793712352538615361560856344688859336420987070459509431176440192398197781599927916857007834506499925615618761334266734881724733765076113310601977262528581425511183861248392928626569171884161561317772069095995556826652728298267490934140632887046246194509165626717855307628853369265881109709111436993272653432252080774511118807625688451079156346575258498306205401201057194082134459989685229290945092853474856729437086208869105734076757175716364246602136432200914341773670428994257501034056392703941437750550536815687667383592760426731431667582487679828244101384595261055678112276694250266716085909461990059571748184606596883451110579804998682957263968141079110428527463122310553458018353889499421047888284601872291696963684316378985912698115189777250328613274399153478675142973120129510308470909204627973712648434549826477354494317381042340501649407164423571866478935314158519219024775037657463855817170960993333230695495324701603979855273899253999963623926574446406862416062232697599211828058165101448)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11585384217220924134520716414023643206592825592075136989890903708084106069514393177085095111776612822190623213880721908869451044494619326,314022468434755028940882655326190493390714540629713295849430653958193294942256649978223028634108909737757604262818516,233962302505789856566290639591431779043,38332820853851932243760089760890719648362926552234667772288781778878267571920837035159791003145312572619863732968,4679299420636222197724619482259400782630602545180813726696583313506255868472882645431316285767550349365850859,40891863459698679828973265371280117,571203542558132592495681281834599135950109401226492782923708836517138783405982363801301635244789671768834,40891863459695875563564084185314136,69726994941178294982382951783853150013211079516924907578290782797104549602266642418822312735126172515,2572472061417513197083709911355518686136458647892241151525802627663121894731442886986935312221488637207529076396795212646,38332820853851932544145497359868092408305560204253339093816029918613971279613036235884365025989418872424827564903,172635677713467540361295885058524004357193972058704872222706727273055851552888950891962830265353983608558045529957567469067547565,5648985630783547299384308172049212625972443760604974084052490766603918278109149830909278799567076259748115746312354378670,2572472061417513197083710712464748082024736011917117530800858131177129340514577598757075569058147833208032811666615940016,2107401603209532760819956075833800224170849561109079422891784919627786475694267596019785471354682666780689290821648059940093984617395,172635677713467540361295885058524004300155471476731339842995514350429616262593922800394736942030069932051688348137206683034301396,159521964067181197203597397593489454037,1414231471828726104184627192860190641909503359326198915201708615176028823803355205797534146184302597218624004020713055007836089725924,21073691127132268110509751593824409076829080012063691677299604574095403753818895980560693163670607664030743368531972647400421,11585384217220924245480465964351040193394070309161174171379551893821400383338018517115746106404691582714214345876738942848915019147621364,21073691127132268110509758155910433263467296444708203612413317912570662370707285315426803661300091119441162597284211394196470,4679299420636222197724618875064186224583613336009913155280582783715771285046669141497484647955488479016760311,287035709996602107966657290538592342808820551049475177235721904880532230933337656847144510631643089269278801957222295136905573375]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 50209053131476153065306369856344742475568482562672538458755227515476844763691181466829638580030327239552334176977122258266335850332307876873897962046325372100709137448785301068206132053430670045008446420673430924999772062166910414099264069573566448965098963012947797066214528874181713595125349191922831741415352021715444764943867042480066317039384625373393977787554338145804708383179403943927381935402423757237958538952656651159083143147220905818280522572112501276369486634890416457311861060067912540730112461490441239075209286487703787740043403107531757269635440876164387399934835619968205131074681486401337159152690810232704747186292952996346825795848747019236062652157863343297814257196743035937678489824515781783024746789069732442935057686556804240492816115860436204201474714828653581407252859029121475776665012683702136468229246419243231612236349215287329391383271898702762027940438233289792934314636231778425491072917430236532042090202514771886762136321420541113938134747716708461225472847712163348082897045048693592013220363869341818084289346729464929151622097485582978695882375776246946933025683249783478543703964142505543319823483032628951487864586248586278130824800799386578973853529076769082069532263880262610690401508704860049440249615767374972313916221523126630990788470853976671001764936677174443022519248665748169912161703822007408730838008871802736140486630901614167849130870407738290614819458623942717076013521480206806077787412281016854209463202549415313008705408234517933060716436204821145531139557323497282933914263626674467376022592327432648648073197665112501423891175080390603245796293019583586212502725413534941354971298887580111799357112869106367886772223644305572734617088621696825784509840951061858208095887533808217909898824632503982627484241122020984112190128490385145444665457596518918002221143971606656081033879027883602703947827164405750877455203077617587482078069344219367714967999300418052674736116584776235978641574519054825331294568547295020523986184257571234663974142702912304696282405094318147130216164800311720875875122751972289706607567364108252866534298662852860376035061214455792941103307837367373871080262672765629122340462269053846867220716157577546115701571500806261620495581858146501884835775335839449361687948507470415514074201902783913547474020339549186760370254345404678948541708454874847649599717987299488855948479248660511505693606196323207237905627170838123836471996627709941606226917720809931505108199893378044964987432888169592463903867785082507274216141804854515731085414330822230170873014511283615095397756414186715693496220849562903940136025717115378542495036467079147879465867275209172354080632685423634957462438519500731183527032836076175251044982881612354899825207049607837003668029180321186534376084389284214998407596583764320874351620862083367618595363406044934199009110004811783144131763008400178556284825017403267889168698051004)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4679299420636222197724618875064198889674940604467643309628496296756317928249969971141988744864743284640166926,571203542558132592495681207709568405602353730191824910898156268708261591201812967938044124045808198857894,571203542558132592495681015028818037616704944227177208467773225475826138859233709046499540138579126760637,157130338400843564443726053226871340721150593774782,1414231471828726090639735890383745508617288280282609495836291956553235604188768698374645399424907841109722170796230146133330808124608,777481973821225455697868463011280364735761836034289846035958213930360845805713420735230860585100051616159970696461416208685037365054779580069065,4679299420636222197724618875079023895600105728802221015753281918086925350096928302618049477609258746678195403,314022468434755028940882557538515464616266924791533343692114578572158434415459336790397376980162629880964575695844562,2248326416552882041053756667094,63734730825571374694206670093350573062925934913971944856007231808124131428555889374135098311091653789446710605015,5215248346573636867732496397891746089794529907088637672960882265361179336752996195381659482461925045047089718869958440154,165507709651089690663923809714752140508,620619930414066899525805527884876303594516012184572516482642733562515665201894524587157403719937311428357520778966237,16855311718504612098137250607749234302018781010366246015438872536831555271329556750780728730563806,4398208346085200955749211573805592081646987347694424491821495639725497208680144762937437830091423435302002960363639911650,379282642461150714350429521041707233779659656814460193399389287457636370602339114519634787327473084935514690318087395,4398208346085200955749211573805592081646979937000713303584988531182456652654042153658419229095324910016626453923342955749,36030122771129966229497541212615426629637557806633754459502184278781133514061844401965845775567301389392340334394805242148070,536890667246728632020198587845189191941217485920698439882756031935074203583925250223392776145682457765533221835093223,4398208346085200953509466831627802293524146407289212694433815127598648332971617045172924097386204155777762121674070799592,36030122771129966229497541212615528483425728259095175247598439156968848105202236947257473703260853231541664452781169709266153,25453227270485988572845823069173069079535385875448282352253313375654370007794944242030475389724329645889679438531422805144811,30831689111159943445793494357423341,172635677713467540361295885056609559157390288843046531983664818280773122670419029341435300241982050522458772558662990354333152494,46278316023663487127580860974780182004016521338942192690908205156069742612583401420492459303123079104682180314349432029164783,172635677713467541714111548541320305754843766935837795164198818149635184985721350594949420855066468312706333015525514082049438960,257251172266788667092279794413305691427105659315050937849003501583186384717745700621982750881337648364075414094374396523687556337,314022468434755028940882659395288788736764148906912129511260101777921174403526793190781595769151235086911304334685429,14652575087711173575667384473261883683834741971685947846430985878764891179118271183569549078410486,15253321441563929536340984328122070216066752618598756437978591330964890476994076338263507165361399,344805887039305545039685360954081146607999507577021251553115625821314265411189019637676060272021854432204347402204408,314022468434755028940882594210137424616403624208434870135963251935022292978978011025124803176375409549625617002116347,4679299420636222197724618875064198889674940591303205116547783211947678977268080640629471269047658679642469629,4679299420636222197724618875064198889674940591302803382036718464378793486744995349978840718299212981433644286,571203542558132595479802862537340088647318089844457495646194499888596230505147900962003303661609943151871,4679299420636222197724618875064186224583802075385048574435148270765655735438496875523122006722922788765676800,4679299420636222197724618875064186224583802075384646839924083523196770244915411584872491455974477090556851457,4599946617810740680354914039682339466843287267903581179393743463160073009880336273768843676383217395121559417484283589890,4599946617810740680354914039682343446036262575017258757114060483609143471855294789754376800486223918440943106877915510019,571203542558132592495681311459280362291589660965471510616598691418971615813064861551645060397713353454852,69726994941178294982382959925484424512006070236759791001659303730150346405118801443183688291518100742,571203542558132592495681252188205788408497241685334027418082928959608021981196702073927079718781198644488,4679299420636222197724618875064186224583802085258075918362384523695470830782599905419537200524401968857330953,4679299420636222197724618875064189843417968939141081046678486735720173363101673839924814814486329761053390090,4679299420636222197724620939327766195328099863339613793656508539959326706652591386574828955340539423109526795,4679299420636222197724620939342587582750476336353830879737620592164545264689793378771879526093552303703438604,4599946617810740680354914039682343446036277408165919718811947020511452597900481748381071794092541070985973634546203211021,4660468099328402600423607513440630222740007309834989843008921586931259991331040276279973738282879337867605958816545486094,4660468099328402600426615083319747316834017557008992831837675079544718517473888047133907352120745650928617418586033599759,4660468099328402600426615083319754279723607367659641940490513344844043403470884573244734128978333106567683101107165443344,4599946617810740680353546907822365199976542564364695058328092309687166772340816595862083841902498038405805552123361998097,4660468099328402600426615083319754279723577711314307207986548242565889718855450492324227678851136981987620147529267655954,4679299420636222197724620089424947233994007809090451847981293178818209650948008703055841917568264621051196691,571203542558132596474449335375006991234748621497539411404986281583476754014792028986417516153996149110036,571203542558132592495681267022257970545301714776873185015460374099617463755993335816313505982527291110677,571203542558132592495681267024067221939634780330366481656221122659824807266393969629430030732650933761302,571203542558132595479802862568098466684315584078350807689399219910232723706668511891914195379794896598295,4679299420636222222170545050009648764854148534628884306439191460429449800094118444592048661376929886076253464,4679299420636222222170545050024470152276525007643101392520303512634668358131320436789099232129942766670165273,571203542558132595480045718418040196263055767579559407463470448553676999236215502364895524560199187805467,571203542558132595479924301612276088196123301210382937531805298126236240516137264089286843042373862274332,4679299420636222197724619846576514318355497471142291205427123553605479739824110682430348477206878995179746589,4679299420636222197724620939342600248614758727758726575358422591736122691757797547883572783259219304114140446,571203542558132594485156389732241919824553497803269457721640181273671197232134853787546478603615361676576,310051034606003403187932328206329468212981402094573050738215560900672161136018860715917732358664228513181757171987716464881808673,314022468434755031401639914372039413008839149193243362085269054358069436474444813492227160350577927926582403240408354,4599946617810740680354914039682342949016657119726659613125935882062192886868233112425437163785145119701945480979111064868,5538029581334500441439486294436942339890291303484701038797108087251757370678016514518064615848776965933558020497442190629,5659072544369824281579607505624583521499496262523570890961045244589600227960055945516329241783783426782115981683664729382,68544546035092185144944698209797485903150913589811274512122639904424492792351705556894430508249080869672596911400,620620080794188634713423138603779213015055121180041154175086229406467946053371688416673674955671340018941697498133801,5608637976438439352670934601840282386993797433840403804276676885883746784191974976849454797539446369746839362732359267626,561516921119475180707386967734661065101033373091567406416652506045780032978367311584789551986462428406063391490290988,172635677713467540361295963453418103278124243634587367384865343690825390650764586736100948620422713998537621527624439724962329901,5084118469952036054357148647491872672287568048257908127164095592295069707242871577861680848757710580744549195731712455983,38332820853851932510770699923603961299207880304192172605665258429104503060538734325615364114091428355599608427824,568904797281299145559889536538055942274949037236310343592166633632148332370862925607781158872314334183182738131105073,38332820853851932544145497359868181336630094463091422990261727864310711491744428649320270122486317389764660147506,568904797281299145559889536538055942163779583323771731342149952762533536654625349127032322367306345111687896422790452,561516921119475180707286843342352090404640784821249148047029256053069380385446231094554721261706472376081610717639989,571203542558132592495681237365009114637691161914754649665269975180842641268803871210239801955776962082102,571203542558132592495681118781243871343515642478901357837357624083970229478115881851315115294335382435127,571203542558132593490509916910859384119455935956134480879967131118768418840806266188110959828424967959864,561516921119475180707386967734660883064753051463725845802401257827554848484037498669921387811352439901863937065465145,38332820853851932243760077824708072160161580149159139641678465330105551079627192924154194766858835070745940440378,571203542558132592495681207709568405602353730191824910898156268708261591201812967938044124045808198858043,561516921119475180707386967734661065115854760513943879430869592126892085183585869621991544183512999159076272084202812,620620080794188634713322997908717225184089638585796071304809994125558288869767655393146733146580144815192600951764286,38332820853851932410646307614568467586269634581687823234911101644423573303373581384624839851221057785952064353599,10275445003178078504609968120870247689172114392853683074550880454751746987412244454873727043454739860072543552,522114914923080701495107927634515508530713343147900534171821913460838776753137010656075461925053466438012816790238529,4277165383049877106647924143181968951037898641995230309033105274114750067288177050287840029319469517291271856075114132802,21073691127132568962506613006767322475077177119882168371524701380178494848714034345637582274709397036918753594548610945627459,21262616986437099861484388824039721922779074302912033421568315393541966983408124194126608828321938519506098476957339338929859550173574468,562748233813112508182770687737788610267204538589560016407668383160983843544606803604224944659553012280017137784960325,94907467507475165426894316243909329665198216810951164652380721464780288792293207284558574838626052987896619720355918815521143672474257438022,68544546035092185144924326357518041338462518552055393887160159654114654393929662758645179211498398731077421217096,568904797281299145559655912956002092808794018849080413900717393230575834500242758117935564575059930388088379622405450,4599946617810740680353546907822365199855029410534096829241581805103550677795467083231434676307059074240348670661411059020,314022468434755031401840175380863606283288515954295598413776638609402330300717619647453459429358275556532013701903693,9247957623214526483710078726051318129384355538135998956450408813028332220101559449717751836624186462468945230,561516921119475180707386967734661004296282424547371800949074393811038073383233789592681185836574133366382461444011344,561516921119475180707386967734660882879476660439304868482705217341106408232806348833961107598298524684864636118480209,5084118469952036054356054755110729823810560064818959742219665207161915839654680529694898588590576569675049670966094443858,21073691127132268202256426678482003540605146047060109453683951549330871552566127737190090869180162579905335757983679556728147,21073691127132268202256426678749120080615575290766061999346309664449074397512986810720170483039431202893984423227326134859092,561516921119475180707386967734660883064766621953705403740274567352209602214337774671223402565267530704128848401904981,571203542558132592495681281843645392921774728993959266127512579318175500957985532866884258995407885022551,68544546035092185144944698209797471054623615776282330569660053799539158629217329182237400628938215743104242267482,11585384217221502689628216368354881505795170772029278764112908722919298606597795756168395186468170623647753639278991571600635722123556189,38332820853851932510770699923179002479033502069928540313547613668276476564496078805341530149461043043210969068894,777481973821236555177448817096457363266013998048430921300236516492298475622228856960181006236724537688710863327108205133688429976920925505959264,94907467507476519434883268626856395578635944627408768182251026145543726795445690380583063471779291870781271751365724456711755831904477230433,21073691127132268110509759796648862252852415129796912335665629240479553441899633320161194587062160942048126050257276627957091,2107401603209532760819956075907714809067043572362489959774571697137582019905926349500445261644801925909418391665738832637883307898222,9491237566253353700582018850069391352298551904567459873031241333072548494606877903864715027629547346261181588724254863613131513469991350542610314611,2572472061417513208283255209775634699897419112331385396050389496454609352335262624356114084358937284948928894595510678901,11585384217221089529650185238729616318551288666376311395157337264130095835771285604920521494598380818095009910820933327135140593228952954,171940924583997257407628910849552011966262749406364454294259673874804272459975324300034150792692774342501762899591813329738916529626289386877,38332820853851932243760082798365395073678919951900141505965166204190202151234245939999784566187056744654195242367,314022468434755028940882557538515464616255163994875564589535511873125667540392245667680677499784441009005760436352385,1158556283561332715924774590702421490459042250431929550078306557039022942431031984091306112166961039375118394259027680035654641545148805924631943,568904797281299145559522401543045074261962678776235750086142599183255278984483583529465472882644733703016456655058312,360153540736915746979800411587238081805150897687888658071196200839299347813385327412197998203663986381824648380919934050663249289,2572472061417513208283255209710450046585132351479817119642271064770264343323436554759365079717570063001246877682313049483,314022468434755030308014551974564782702309908520202141479697299047477457827349375161129775649719677214204756966356368,1414231471828746280474876127774611366676907380419136625482925038220203773940447146978280777759375550938265810660486134938841494173073,314022468434755028940882691993335997813441139846263302321447502245986537221275719135327027962239268318652633758938520,316837683117942509971087892472627220748808501944721742631002526866695011342284397046762613963579985021703886234507870808456672665,2572472061417513197083710745802875886350506142417787394438167803154086597767645615177058490831599353725646488049939494299,2572472061417513217242234178507234336549972991756567592168496698563888988553307181003790432904977552810711853629586912668,63885037550868900020791596852395023094414157442102353316765166051447198465936619105976893511336453062410088068509,4679299420636222197724619482222345504823267029579717518197162422244649266036367264304876742360268024238421408,15991866165975180318189308400728982344689593443906394563438413039684518837419798721114510209555812303127378639602740635138401907461174702,211367616681540250388628359942037779887,291121297052634362819298852684756268464,2384868324317345355950835000268500221408689,163010666047542263796400401157140627005956346076249813638498215196407143929795430703191761922938259464519562686299798222729372960766988236210,2572472061417513197083709911355518686136362303446020625117475515915487840784194092476362827566009751758109953302435313075,314022468434755028940882557538515464616255163994875564589535585438902324314476817929243509224366424775170900988376500,291121297052634362671688844905486857653,291121297082408996682977546849325266358,291121621620776950768963656872563160503,2384868324317345355950835000268495926441400,931954771128463270822921672109449746595778396257013639758772125398765237333555142120132556101264828995116075374173921255934236940780036353032548750721136059,172635677713467540361295950018777672768389307408883384255851122944425859626539209411300768711392299552601481190922922740123022783,172635677713467541714111548541320305754843766935837792450100870766939556704578477266233715729572767224646160970973188121423885763,40567245845448930172054969484490180,1329276907406738541078455689249834374055367543510180694663197456874674801373115032937915222421946666375804618719235750232274690271452341242803656,628007956956012599565725442325273683454798403131211852008070597211371969812229401403661231214499353505127561127114186,2572472061417513197083709911355518686136362306160118612951611886363649704520146082619709844736932961924698856059245278667,94907467507473810509993751964887376792039325238194328582813792646168600999394905610814111475387093256464042993472987778476388576074164975054,291111202716540207683765021667406275857380861302652561939026228755557925083087770771758051545474871432644390294165189087067223503,4679299420636222197724618875064198889674940581428168903890824558882582361717614770567337037785185059709498862,2572472061417513208283255209796017493409577833490973487147849973021093249856953778303299952303491233303036026254365144560,3235562218792990783958994937700381924595741920536798645891693715961341,11585384217220924134520716414023643206592825592075136989890903708084146509434393903044787112299243350971857343102216853816157209528219135]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 358892159690244758362645026280126508051650243761856450793735722531762215166678148070678568125241996928763266464083323306791244579919248032904294804312402956021424023185758899834302058914163913893696221041438938222752745489139326098061000566145008465865166815026716513558980682175561948793972596542893022353894660015765944464056227118574476332159014285282739445426141493552787158961070361808409577150954795416127011297118561423785082548680421649929565409294060221566198286445318674922938757395816795145089875574271062297125735079896428936151055431842409294041689336030366280893217513079222135276920955026100237158369185864287294753400363786466697230448445700281039176447853588754540729115937522799828273379295081052175072871794314481038170488312737293907888255840617307418174454382859644318748200283286358753006246270081752382563652216178483806538947938327890643496540936290972541781166483226011424532922217661158420606462666962523363656122060047130518225386209291003359142774772307446607944596970945089740150659741535496209097166635762596730531588913050914574561930391592748470455723211456440120831146345175867258484156504939849281914226859048410554757053929041346169768099776230481978166324127511783736007057926691041619280959614821140310766340922160709257507364622491135362626314762263153305723522339008327974420478548748294916772704339366666520172357566245063140914171071997627865111205708351448055646316855829607825294436493260284173644489281836332577490847571023954499238498209750592982778502397380101731470540005207263265688269284960086927735518400257058484765943674414240749588236427804263902653641920107386808405403772608993793890117628559572857921356672824202019853330573419249121448649045711280241563072875382235165397804166919331033672561350369544014252351899981621514552006391773502177115286996998759030420648394191728930916204882842479331779839064248879824275730473931841712800225522162028479082576898773377486874870787404904291170926495003587303516749028462986361454150797531822113282510433231067418208267965544620456818706633275249866885899934905570056258763964773819393241054204690446697914662789965943148917310171797502613977003373040245236977891230323672104691532895836243346391954478528165237162610551073618405035159351949689225014783102536740531309918127246894811926308260476873009485975457696147803349819322269080423896227557066183162521526811472719049116765157193354856617990587563232786519897664378236192492622156921430035007786297023467338499702945639010516571067138158729033552655646344328595364449944570095669741339896610215138780400129380919467854242644582445254789188977057591898480301216075693940951907336697716251555317874383861705557464823121093292613594398565549403827453746241209215724509160783268025254252160121090856119820402717281969065797909556051400703174176216710338735015344079765659592002995292236523648587593926706331644438516780379470517440388559541256309198044760835068828309761432402683044942291249665932805793504599925663304517739173559001937713364487309795942702391157764657345877305789708906994112008409175473457309784831969902106240955763732418703872047677325392246926407629464834003393770898537000280056253627433561977809051372946876398720780575351860845450705769902865500221432716643007801494592979057500119444109720771867485506637179763959985345720938736206649356553889878631410683910489319326040523155420726299569414768095400916125819341530292750639118032174636167534630024659978908939545836045067267010782798100560410767181613502440101527021926248900320973041992681956871132346217964527328693517)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4599946617810740680353546907822367685681928103303359225561793152807715210221443434049833345926796347740620594059531105937,2572472061417513197083709911355519680965115961661377068581055343487400213720893639875416351698225059781846365326899525343,1695174925296127627270284114367951523213768367338394487596037765982510672556837838154309035965025445605050132632021078937038647177157839515924202,2572472061417513217242234178486859500695375234167941636445470041801108503013565001206833984118284287964583097029384845103,308697191981920974057278801175988868718904602856384072921185871750827959232197722801464111294375450143394116208998778041889044272,38332820853851932243760082301042158663892277729108153262115707572901634495752979816767796627801256613353873323858,37848026685303149803214395532999202661722506280707363893673833614702318297022044056323829884201459913011851657763966557468588,103123243625665385481049021970360035849026037156867327759993217823123080706575356977552546869204896430872693061660634195787008529421068721221971564672950,69726994941178294982382936404111776122206648230700390864619356151160169915060236206747948625917229011,162265247486174138563207777084806808941605391911476726856988142870751606265556608813354282434553781338570604367081926437349708534593146173396,172635677713467540361295958977756641475532077503724925080066842621704271662138297446090597866658145498936642301454134838655301592,38332820853851932243760092248053336608784313136225835307992233358075517352359332195061948666903035341835086182361,2572472061417513197083709911355518686136362303446020625117475515915487840784194092476362827566009751758200034091075745754,38332820853851932243760077824525909893523402230072579317761771939840712360590356500497234551629282143428692522972,162265247486174138315342049529372777131131567118993209669661493522673236933666226015376475565059769016399301565243133919140935080184740165600,21073691127132268110509754054815324294324198999943998574160280295643203119751636391728753589772370631952960526870850507487227,5568515652917530649732546146609603993346001686496074349458508276214865946794801991502144969289761559198594572641340864511]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 895637364176464836088776418761088345354014231834445611979898617663962621680388470918033028091771663603917003740103730438748565154435728236981552766659397222968235716067994933326942631939811179531737413648264177244832529096682502784657030845930258991254365570231889251694710178170077368709914346999185942623181948593140388878420789044302412200590074329894264522548328875545646278945024385730208225394412506151122881796709517254370143173611287407555299835817472372826953425794374904389710242555011002019279738067381011692916062974948691652163407401767517877551915131029967343798555970767297958971887413615808914958306633432466859206329587491400489365447718779807050125165908853304262429236873987957150909395419173594548167557577486278792503594932420236280787192555153167720050476284137827065546280333903013471079108687592362513842723248620301568448224780609010961974442338832747027750839916739194288136209510867737527217896388893310280849734705940500227571419831208129627879250535722878905582076749103956736794153050005502785360488894912034886929861396729856235137145121925736228623025088471219266811941320441962095691142725742837844165712133162007784994439302916011985317436071718206026149720631117239580182846351923142565346999322348973607857954077562188512521742245156263405961281182715494881131501040418597978925243982038435234617936433627603690441486753455704482032938594370490999126187747652835658645843489867058332299136653521049200114157221948211122582001166363735053724932125197145117742693977203297993463982269007909944226384741404486392068862606711411059266943153590590791071511648767842883765992395785012660374692861779561502280194135391346141930703589534963073949769909321872061995722025699247975943132566065397935575294716915352758074644066733559173594000359914828935255602922712189148904352180075768196078061568127690792636049162528535212906275993363320858073183344084863556958630932759099907519135140250152626138568565312264324096428638312617415010420640063550108610288138899059338455337890620698943727405656064654154429350958596868676855206269541391800319373335979486471717094955360524340826115902162689818560730507491860229883195342649354954394538146260317610463521437875008436835747486220856424791693031469562089377000418189459783104483548786719168148388478512572228126120386489649035587473500335629937730562387948355408063232219181430734127750886858095793339930847793219617945549999379755518091856407464715231425647445981449314536251250312865727346204260191558648336874748497694261013216886774026063446568523198566485250073256774761096914448769250646671176061665229281476368971835543827892960265588275760645968921822175753406089003359982398686566816775438941355309291759590551023494276170045770215769625234105973815696697642130055474976429417737333307239979191708282415958699724903601308088976945)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2528847396715896621940454590116723264924179460765926386311191997366647193924984023019111338839458662867774144725584861780347661170793,636928167377043874255970351311410623028842415629305406588368684269819830625609848640435791595806763266870307098863488992201135601526977609197071901103602017,571203542558132592495681015022484332601240632006186885973184240892376165527180652663344751917449355573630,208422095869631238342925101543158802706569399344213631928366033662304843596374392505933618403929595112938724456760365505169574879970403137922,38332820853851932243760092745376573018571617899731854962907657260118203436486457102341028084878014693039474325972,21073691127132268110509758429817408044107869052436256061228496729857475741045732527246860068098847417903694444526339371416046,21073691127132268110509758429817456937945626217693197619901432728764295008416891811463414829363197965286955269464151304550897,11585384217220924195045898033076217133511996402664948636957080769167588868233216912076089878341138570416133771150993942976098235039463931,208423731251212856219624618640387955677525313419901704340846925574569062449798208630843799172268802232435534065270173839617526317719211850239]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 32183060137597461594090531801445418230184942765634240860539433153588482038061564638122017247648029893079466691473578637805031980163790136135236315464767628980406547867182067180091040120945043763168742500011833610058440684550709095283059568485361996241647213536423395644589458439105950709149291057569155388643044013907959848299996878247788445372126685921880821056665089132145620880478484241984752485384114672662160490781842654932995207511369731065620590965980500959748779815288093892804689061808032947649473058937952718318256160981389191391052825288406625797853071280396848896546907482115721338704816379903429131732114723337406445306623750842708120173323416355715172392278980319700946939567171407157883380120046856789926466059101994085076854625300600342164820550273959084541998858770940134468334709972667466310997883142364229119860818250756546173672648415812494462567098744843149464598898362314025134743100505500152114343887774502543534466353250831473581463921755883457429761092745526109675499057200429620598727276961224061958494208400941455574251894485563379434006215928903520450653194060527770458662477299445410835403519120826377148938596188238905084391094044820656566132124027089069580642029119653500723410812031745300710838330390797544773350879706673093162584970946143665626803189965048387683564264719584430810420050975584805662365410030200843318690556341798166585459899354303403475660128418576866180057209725490690122288011810478324093887350862895474390924465303637096626350776673236384354831381437616489818089396912746519059582232355831548730776222234713728123580588156316959438766362545354095408945155454510050227810711604983197782143938660804396089808703208910399027780886259264999856996864982432991549021266438869926807506393423326478831285381232140520640970538164832023971903069664149976342777106911830109111084811352803891481905936684189147574057300011294377956885494051203575732547774052979585703655903941145826773400538603353835858735411116458951123438531234007744284783412406968755148498446189435092834465450255557815055720706076640425766241410579376462298849197871308911637672851905366209111618416070798503038779046624025667283666379484022442235318840848469152388170627219672821751933623662703720104194156655943002228232543561202053873912451664354932763314651318365720044644139896474299869897024729800139843033511295804890299882206613975247461409137843778487429096260886079730971091165892423163332000910010762740317525196185164962399329345645066409286878316471422362369306404455275137610244671725473799864815203341332227508761401455677104644483350497350194307429104826989624467667241107189521021086798782822905768462222718383078810946117427358582675084907209172412407806454373525892518983370920090137992290509813488896)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [172635677713467540361295885056609559157390288843046531983664818280771314865119237977375315534626543913770579802929680511639075393,1414231471828726090639736422517987224493762531852677557846857196297475769613301598850474723227206023011083106658436708663793562008210,561516921119475180707386967734661004481570576810378003141090250525500506616205008086433080169730022860896550084786911,69726994941178294982382936404111857006987381714075132171873174844508491938465433836101046186694261575,1536655322684675387536004403225883716159601981553682258435409748491856207513721957475030083416485080902469341435748279236255737830326997203663730,21073691127132268110509760617568791460285655920896423876732978586071656044729311682281965237645865409935321400996652162071464,169716298408212459066825287788729638682596918149903285890287736957130889684006291072969421270448178022100703937941739757775726581555134577592,1739031028900861936758702254432441134621775303184799927699177272330102854119510248836980573725469758834199756478256254187181369593010398447278314137133888233669083834670979556790191592571485803987650639676217021420793175181991656668159]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 750215474569058888402239104545690958119369772272344940192417731838476606296957730762415264926682483096776018725945751182245410513468936825093139588290399830895254391114934860287033627989956488355780618405980233533241713772865197985839221957390284778503073091732516233622502374671576370586892737690709842516574427074772806382685909756295457591621345309567218245700221919216272098631103521033964605013727795985004857357476168420219650636268157571836700031778201525127605659904637804446226548053317425860901262558444366368253725471709208194046506715963893719897428300992569814710622609052961895476895386229104843068587975912276799402566117126758613706140004337311058494558366281424914787358636475585806710364783642592575753217583477545487415169925717890756941259495416527035785923659770782418664836906951288471286224825336188520186398661068633943636879687606714007950039677180391778478653516603450807957347557028511160424454633464086199401866362088920467623589856796458591996790981792520659032424836806716021562555990206698361509419723793323682277811422007316255675706916279073736117561140823062509969405684927087937714928574938192644165198606257242717238372247244132688022222879507657085542745470409620175307978782969252851056287005562818099075172961683135129828326364598848908804880142396528547862644022774383996129445416718540363870251371057090537626070460859269541706157665381271556659474650765640212470840016261486258634402899035350772730248997727420681913695729419282087362706141416417728847408993251899731517254463166033446256060602293264904881886483358855168062515386268629249742971815117735054856811940056926771927120843706286072376518091112945233196930416626689453138608583020412971754697771140434596378019617736324295979472475800297949596356373232714559131875687349275934652006470302690956892012539521276530618886112473641245639278650226718370093627322674502360837190179290106015701107108716817160660932231911954408652941789634956893665025082563271905060858006397656959761424457132680038989618013736972347554907630287813601951345486329329399267332127990722448050101231407643677298593405666849965957934576369244407218118495214409801856051579331565384196736136311399112888775463512570152166536984219896831012652264055910813826600126422805383218928209227558387258711837361624817741009901884503588849799495536096669738854633074018154966329463861837966545014210550026337727537854103163434115494497060334285621859341333421796672318410379666265644459081298418494915316431543590912301630509459541956980353072390038412181971628534613990824048531733411177911298316294947165469533286924746800932433788720510372447050902807936637594384329123316951766000268509681774197364775607968462507872071047423078686077216747848184957573101873695021226009749715374148456172319330710205876928788)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8511596062155553586716667041517550796167803739099168806716229998920919179084501490052946978782412]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 205 s22 15360 (Replay.Compact.unpack 205 15360 75651166485291749556660503640591334582232708740823141546313970961468093165987095108579016767252966505958653708446443493284975213665686722566780051594881654131607315582613607695246646254034304970760457769156561141864675174053255199444347267641763568072221836505699682432412938225157663002883326806237240225184122894205193115481270230140641971231346318364496060031535573108163099115766363748650398807658829319144585615815458756274073352929789562307117386070887987380764139302673873111810166255650472725581483765315164746294887433467211136323890836197034668729523620273489610863058749613298345944130266117803254791942527245219460094515850473992904477098328200208132123373512892257766624353599456664463902288959669436807006221025720310058346471568808181439654307979321502579453316623286303292190127972054423145442466287813737937725434059699673542918706207979432938876748956534940430579948878585310537379303042298186863110999291222081906230701000261163913992009524377501279971359274075463850355767423891885030269840027133763600435718992884798411169432423476068510370654357157096224075601152)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62420940194195059984216347492749425074183609580555180690308645108165602705416 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15564
  rw [show get s23 15564 = 62420940194195059984216347492749425074183609580555180690308645108165602705416 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62420940194195059984216347492749425074183609580555180690308645108165602705416)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62420940194195059984216347492749425074183609580555180690308645108165602705416 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62420940194195059984216347492749425074183609580555180690308645108165602705416 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b39,b48,b49,b56,b60,b61,b62,b65,b76,b77,b86,b91,b112,b113,b120,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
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
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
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
    exact eq.mpr (j12.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
