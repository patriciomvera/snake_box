import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749874179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545744547843) (leaf 37934023614467)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (leaf 13745036271621))) (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (.fork (leaf 44535120011273) (leaf 14844413698051)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (.fork (leaf 25840603766799) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 44531361898509) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 31339638366229) (leaf 4243733)) (.fork (leaf 4342037) (.fork (leaf 4374805) (leaf 17044108140551)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 31339772583959) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4325655) (leaf 4342039))))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 693292364427729395758477246472) (leaf 35737953378329)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 85214231765019))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129237069845) (leaf 18144022454287))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 52231030431771)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4210975)) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 18143888220177) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 54428443107331) (leaf 54429248413699)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4358439) (leaf 4374823)) (.fork (leaf 32438747504683) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 4276531)) (.fork (leaf 4374835) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 66528305684533) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4358453) (leaf 100613300346919)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 772530199529286403885239795752)) (.fork (leaf 70926620696633) (leaf 4374841))) (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244527)) (.fork (leaf 69823350956091) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705583) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 60, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933972287557) (leaf 4243781)) (.fork (leaf 4342085) (leaf 4391237))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4276551) (leaf 4342087)) (.fork (leaf 4391239) (leaf 57729796874249))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 62129454063689)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 62128917192777) (leaf 53331750363153))))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 64327672045637) (leaf 51132995510293))) (.fork (.fork (leaf 117104230178885) (leaf 841863304062539150880236142612)) (.fork (leaf 53332555800661) (.fork (leaf 66528305946709) (leaf 47834326425623)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 65427317907479)) (.fork (leaf 48934106603593) (leaf 53332287348809))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 48934106505241) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 52233044189211)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057693)) (.fork (leaf 68725718556701) (.fork (leaf 861672762837914890463374573596) (leaf 70926889394269))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4342109) (.fork (leaf 4391261) (leaf 69825498701915)))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051153) (leaf 871577492225609515379708264480)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 124802288115811))) (.fork (.fork (leaf 124801482776611) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (leaf 64328209031237))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 61029942616163)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 66527500755017)) (.fork (leaf 62129454227529) (leaf 66527500738633))) (.fork (.fork (leaf 66528037642313) (leaf 70926621089897)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 62129722662957)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 69826572574827) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 70927023743087) (leaf 70926084202605))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281))) (.fork (.fork (leaf 65428794531939) (leaf 67627952005219)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4391285)) (.fork (leaf 69827109511283) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 70927023808631) (.fork (leaf 70926621122617) (leaf 66528306077785))))) (.fork (.fork (.fork (leaf 66528306077753) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4358521) (leaf 4391289))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696187) (leaf 137997233119347))) (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 68727329366109)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [58, 54, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4358525))) (.fork (.fork (leaf 4391293) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 69826975227999)) (.fork (leaf 69826975096895) (leaf 69826438225983))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4235779)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857)))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 74225961426947) (.fork (leaf 80823031193603) (leaf 80823165411331)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 110512261111943) (leaf 110512261111941))) (.fork (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 113811198697607)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4407695)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 4522389))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 87421711769627)) (.fork (leaf 86322065858587) (leaf 102814874558491))) (.fork (.fork (leaf 120407060602907) (leaf 87421577486363)) (.fork (leaf 102815008776219) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 88521223397517))) (.fork (.fork (leaf 121506840682651) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 1030033819615609697566438064160))))) (.fork (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480)) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4571553)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 101717107876007) (leaf 92919941079177)) (.fork (leaf 128104447402121) (leaf 128104447385737))) (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4571561) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4555179) (leaf 4571563))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 97318390243373)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390046765) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 105015105904807) (leaf 105015105872015))) (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371365736244199323451438)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 132503030833321) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4571573) (leaf 105015642841255))) (.fork (.fork (leaf 105015642841239) (leaf 135802505322675)) (.fork (leaf 135801968418983) (.fork (leaf 135802505322663) (leaf 1084509830362490931463398277174))))) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 106115691389111) (leaf 4407735)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 136901614297269)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 105015911211163) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 106115557138605))) (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405495)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691421857) (leaf 141300197744801))) (.fork (.fork (leaf 141300197728417) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 117111747322053) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 118211393167559) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 114912858284231) (leaf 122609976598727)) (.fork (leaf 4407751) (.fork (leaf 114912455614661) (leaf 119311039013061)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4440523) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 122609573945543) (leaf 1143928535577245169356555534414)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563)) (.fork (leaf 4407763) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 136905641107669) (leaf 1163737994057486516208356474966)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 136905775325399) (leaf 4407767)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4473305)) (.fork (leaf 138003542139035) (leaf 122610245066907))) (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (.fork (leaf 139103053652125) (leaf 1183547452611514839355532492894)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4563499)) (.fork (leaf 129207986053219) (leaf 129208120270947))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4473317) (leaf 4588005)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 131407411962027))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 132507057873069))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058063) (leaf 132507191861423)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534422098876556561989742) (leaf 4456943))))) (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419347177)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4588017) (leaf 138005152948451))) (.fork (.fork (leaf 134706483716275) (leaf 138005018599603)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852)) (.fork (leaf 141304224751861) (leaf 4473333))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 141303956300021) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 141303956283609) (leaf 136905641238745)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 141304224719069) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (.fork (leaf 1267728283084220674326203465856) (leaf 4456961)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 138000722780211)) (.fork (leaf 117110135758901) (leaf 138000991215671))) (.fork (.fork (leaf 138003138699351) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12885426187) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16912449547)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 16 1 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 1597587) (leaf 13691412556))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (.fork (leaf 12885426211) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912449571) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 105565196386356) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 112163071557696))) (.fork (.fork (leaf 113262583201856) (leaf 131954281152576)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13826023502)) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (.fork (leaf 16912449603) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 131955086458956)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 31 0 59 0 (by decide)),⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 116562057658446) (leaf 131955220676686))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 131955623329876) (.fork (leaf 136355548954736) (leaf 138554572243056))))) (.fork (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2891787)))))) :=
  ⟨⟨⟨⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3481611) (leaf 3481739))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 4071435))))) (.fork (.fork (.fork (leaf 4071563) (leaf 18858770448)) (.fork (leaf 20335165456) (leaf 20737818640))) (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 23959044112) (.fork (leaf 24764350480) (leaf 25301221392)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩,⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 49 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569656848) (leaf 25703874576)) (.fork (leaf 28522446864) (leaf 28790882320))) (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 30133059600) (.fork (leaf 30938365968) (leaf 33354285072))))) (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2302099) (leaf 2482323))) (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2891923) (leaf 3022995)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩,⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 35 0 (by decide)),⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3481747) (leaf 3580051))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3776659) (.fork (leaf 3793043) (leaf 3842195))))) (.fork (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 4137107) (.fork (leaf 4169875) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 37 1 (by decide)),⟨(endpointC h 8 1 38 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 59 1 (by decide)),⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3088419))) (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776547))))) (.fork (.fork (.fork (leaf 3776675) (leaf 4071459)) (.fork (leaf 4071587) (leaf 18322145326))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25301467182)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 47 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522692654) (leaf 30133305390)) (.fork (leaf 30938611758) (leaf 33354530862))) (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 20335460404) (leaf 21543419956))))) (.fork (.fork (.fork (leaf 22080290868) (leaf 23690903604)) (.fork (leaf 24764645428) (leaf 28522741812))) (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30938660916) (.fork (leaf 33354580020) (leaf 34159886388)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 21543518272) (leaf 22080389184))) (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 28522840128) (leaf 28925493312))))) (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31072976960) (leaf 33354678336))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2629699) (leaf 2629827)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3088451) (leaf 3481795)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776579))))) (.fork (.fork (.fork (leaf 3776707) (leaf 4071619)) (.fork (leaf 18322391116) (.fork (leaf 18859262028) (leaf 20335657036)))) (.fork (.fork (leaf 21543616588) (leaf 23691100236)) (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25570148428)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522938444) (leaf 28791373900)) (.fork (leaf 29328244812) (leaf 30133551180))) (.fork (.fork (leaf 33354776652) (leaf 33891647564)) (.fork (leaf 34160083020) (.fork (leaf 18322407502) (leaf 18859278414))))) (.fork (.fork (.fork (leaf 20335673422) (leaf 20738326606)) (.fork (leaf 21543632974) (leaf 22080503886))) (.fork (.fork (leaf 23691116622) (leaf 24764858446)) (.fork (leaf 25301729358) (.fork (leaf 28522954830) (leaf 28925608014)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 21 1 (by decide))⟩,⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩,⟨(endpointC h 37 0 61 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 33354793038) (leaf 34160099406))) (.fork (.fork (leaf 18322456660) (leaf 22080553044)) (.fork (leaf 23691165780) (.fork (leaf 28523003988) (leaf 30133616724))))) (.fork (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 18322473046) (leaf 22080569430))) (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20738605168)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 47 0 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22886088816) (leaf 23691395184))) (.fork (.fork (leaf 28523233392) (leaf 28791668848)) (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 30133846128))))) (.fork (.fork (.fork (leaf 30939152496) (leaf 33355071600)) (.fork (leaf 34160377968) (leaf 18322751608))) (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 24765202552) (.fork (leaf 28523298936) (leaf 28925952120)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩,⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 21 1 (by decide))⟩,⟨(endpointC h 55 0 22 1 (by decide)),⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 33355137144) (leaf 18322784380))) (.fork (.fork (leaf 18859655292) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22080880764))))) (.fork (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 28523331708) (leaf 28925984892)))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749874179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545744547843) (leaf 37934023614467)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (leaf 13745036271621))) (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (.fork (leaf 44535120011273) (leaf 14844413698051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (.fork (leaf 25840603766799) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 44531361898509) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 31339638366229) (leaf 4243733)) (.fork (leaf 4342037) (.fork (leaf 4374805) (leaf 17044108140551)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 31339772583959) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4325655) (leaf 4342039))))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 693292364427729395758477246472) (leaf 35737953378329)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 85214231765019))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129237069845) (leaf 18144022454287))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 52231030431771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4210975)) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 18143888220177) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 54428443107331) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4358439) (leaf 4374823)) (.fork (leaf 32438747504683) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)))))) (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 4276531)) (.fork (leaf 4374835) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 66528305684533) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4358453) (leaf 100613300346919)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 772530199529286403885239795752)) (.fork (leaf 70926620696633) (leaf 4374841))) (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244527)) (.fork (leaf 69823350956091) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705583) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933972287557) (leaf 4243781)) (.fork (leaf 4342085) (leaf 4391237))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4276551) (leaf 4342087)) (.fork (leaf 4391239) (leaf 57729796874249))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 62129454063689)))))) (.fork (.fork (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 62128917192777) (leaf 53331750363153))))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 64327672045637) (leaf 51132995510293))) (.fork (.fork (leaf 117104230178885) (leaf 841863304062539150880236142612)) (.fork (leaf 53332555800661) (.fork (leaf 66528305946709) (leaf 47834326425623))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 65427317907479)) (.fork (leaf 48934106603593) (leaf 53332287348809))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 48934106505241) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 52233044189211)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057693)) (.fork (leaf 68725718556701) (.fork (leaf 861672762837914890463374573596) (leaf 70926889394269))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4342109) (.fork (leaf 4391261) (leaf 69825498701915)))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051153) (leaf 871577492225609515379708264480)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 124802288115811))) (.fork (.fork (leaf 124801482776611) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (leaf 64328209031237))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 61029942616163)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 66527500755017)) (.fork (leaf 62129454227529) (leaf 66527500738633))) (.fork (.fork (leaf 66528037642313) (leaf 70926621089897)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 62129722662957))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 69826572574827) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 70927023743087) (leaf 70926084202605))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281))) (.fork (.fork (leaf 65428794531939) (leaf 67627952005219)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4391285)) (.fork (leaf 69827109511283) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 70927023808631) (.fork (leaf 70926621122617) (leaf 66528306077785))))) (.fork (.fork (.fork (leaf 66528306077753) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4358521) (leaf 4391289))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696187) (leaf 137997233119347))) (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 68727329366109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4358525))) (.fork (.fork (leaf 4391293) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 69826975227999)) (.fork (leaf 69826975096895) (leaf 69826438225983))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4235779)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))))) (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857)))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 74225961426947) (.fork (leaf 80823031193603) (leaf 80823165411331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 110512261111943) (leaf 110512261111941))) (.fork (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 113811198697607)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4407695))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 4522389))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 87421711769627)) (.fork (leaf 86322065858587) (leaf 102814874558491))) (.fork (.fork (leaf 120407060602907) (leaf 87421577486363)) (.fork (leaf 102815008776219) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 88521223397517))) (.fork (.fork (leaf 121506840682651) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 1030033819615609697566438064160))))) (.fork (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480)) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4571553)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 99517413531813) (leaf 95119098552453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 101717107876007) (leaf 92919941079177)) (.fork (leaf 128104447402121) (leaf 128104447385737))) (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4571561) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4555179) (leaf 4571563))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 97318390243373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318390046765) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 105015105904807) (leaf 105015105872015))) (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371365736244199323451438)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 132503030833321) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4571573) (leaf 105015642841255))) (.fork (.fork (leaf 105015642841239) (leaf 135802505322675)) (.fork (leaf 135801968418983) (.fork (leaf 135802505322663) (leaf 1084509830362490931463398277174))))) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 106115691389111) (leaf 4407735)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 136901614297269)))))) (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 105015911211163) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 106115557138605))) (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405495))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691421857) (leaf 141300197744801))) (.fork (.fork (leaf 141300197728417) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 117111747322053) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 118211393167559) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 114912858284231) (leaf 122609976598727)) (.fork (leaf 4407751) (.fork (leaf 114912455614661) (leaf 119311039013061)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4440523) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 122609573945543) (leaf 1143928535577245169356555534414)))))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563)) (.fork (leaf 4407763) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 136905641107669) (leaf 1163737994057486516208356474966))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 136905775325399) (leaf 4407767)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4473305)) (.fork (leaf 138003542139035) (leaf 122610245066907))) (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (.fork (leaf 139103053652125) (leaf 1183547452611514839355532492894)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4563499)) (.fork (leaf 129207986053219) (leaf 129208120270947))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4473317) (leaf 4588005)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 131407411962027))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 132507057873069))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058063) (leaf 132507191861423)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534422098876556561989742) (leaf 4456943))))) (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419347177)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4588017) (leaf 138005152948451))) (.fork (.fork (leaf 134706483716275) (leaf 138005018599603)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852)) (.fork (leaf 141304224751861) (leaf 4473333))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 141303956300021) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 141303956283609) (leaf 136905641238745)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 141304224719069) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (.fork (leaf 1267728283084220674326203465856) (leaf 4456961)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 138000722780211)) (.fork (leaf 117110135758901) (leaf 138000991215671))) (.fork (.fork (leaf 138003138699351) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12885426187) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16912449547)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 1597587) (leaf 13691412556))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (.fork (leaf 12885426211) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912449571) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 105565196386356) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))))) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 112163071557696))) (.fork (.fork (leaf 113262583201856) (leaf 131954281152576)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13826023502)) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (.fork (leaf 16912449603) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 131955086458956)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 116562057658446) (leaf 131955220676686))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 131955623329876) (.fork (leaf 136355548954736) (leaf 138554572243056))))) (.fork (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2891787)))))) (.fork (.fork (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3481611) (leaf 3481739))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 4071435))))) (.fork (.fork (.fork (leaf 4071563) (leaf 18858770448)) (.fork (leaf 20335165456) (leaf 20737818640))) (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 23959044112) (.fork (leaf 24764350480) (leaf 25301221392))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25569656848) (leaf 25703874576)) (.fork (leaf 28522446864) (leaf 28790882320))) (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 30133059600) (.fork (leaf 30938365968) (leaf 33354285072))))) (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2302099) (leaf 2482323))) (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2891923) (leaf 3022995)))))) (.fork (.fork (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3481747) (leaf 3580051))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3776659) (.fork (leaf 3793043) (leaf 3842195))))) (.fork (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 4137107) (.fork (leaf 4169875) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3088419))) (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776547))))) (.fork (.fork (.fork (leaf 3776675) (leaf 4071459)) (.fork (leaf 4071587) (leaf 18322145326))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25301467182)))))) (.fork (.fork (.fork (.fork (leaf 28522692654) (leaf 30133305390)) (.fork (leaf 30938611758) (leaf 33354530862))) (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 20335460404) (leaf 21543419956))))) (.fork (.fork (.fork (leaf 22080290868) (leaf 23690903604)) (.fork (leaf 24764645428) (leaf 28522741812))) (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30938660916) (.fork (leaf 33354580020) (leaf 34159886388))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 21543518272) (leaf 22080389184))) (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 28522840128) (leaf 28925493312))))) (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31072976960) (leaf 33354678336))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2629699) (leaf 2629827)))))) (.fork (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3088451) (leaf 3481795)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776579))))) (.fork (.fork (.fork (leaf 3776707) (leaf 4071619)) (.fork (leaf 18322391116) (.fork (leaf 18859262028) (leaf 20335657036)))) (.fork (.fork (leaf 21543616588) (leaf 23691100236)) (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25570148428)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 28522938444) (leaf 28791373900)) (.fork (leaf 29328244812) (leaf 30133551180))) (.fork (.fork (leaf 33354776652) (leaf 33891647564)) (.fork (leaf 34160083020) (.fork (leaf 18322407502) (leaf 18859278414))))) (.fork (.fork (.fork (leaf 20335673422) (leaf 20738326606)) (.fork (leaf 21543632974) (leaf 22080503886))) (.fork (.fork (leaf 23691116622) (leaf 24764858446)) (.fork (leaf 25301729358) (.fork (leaf 28522954830) (leaf 28925608014)))))) (.fork (.fork (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 33354793038) (leaf 34160099406))) (.fork (.fork (leaf 18322456660) (leaf 22080553044)) (.fork (leaf 23691165780) (.fork (leaf 28523003988) (leaf 30133616724))))) (.fork (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 18322473046) (leaf 22080569430))) (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20738605168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22886088816) (leaf 23691395184))) (.fork (.fork (leaf 28523233392) (leaf 28791668848)) (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 30133846128))))) (.fork (.fork (.fork (leaf 30939152496) (leaf 33355071600)) (.fork (leaf 34160377968) (leaf 18322751608))) (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 24765202552) (.fork (leaf 28523298936) (leaf 28925952120)))))) (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 33355137144) (leaf 18322784380))) (.fork (.fork (leaf 18859655292) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22080880764))))) (.fork (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 28523331708) (leaf 28925984892)))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,37193103907136902041603,43893531317140859200334999466348549,29856974738307892275596510602104839,550807456103278101172056522559492189647176665143087121,9991822859531296430643897508932768241090924569,1862084285640941804983915515934,168167544608841383135934990779227934754,29856945013238511299420266272559139,170826000649884076161722269654402371623,90988870122025473993134858026407634555990868267059,249914984625692740376979467474434691124,2416681423240792168138723168342,244597423605448176702958263867608043608,210802525900645049830789284742508369192697345729133006735358976180897747931248,29858083935002714665165517558812788,249914984625695158228834904699001540726,122303823980213910698657047717462380670,1644360053834124907879560590187592116539528,3464769509201671747809725468045415485338818533834045292291730668163229,20771693305280312827445610525757615,38133366582021425159386365506031792,1911588589766211018007340781758,2535586541190792238241093783743,3644649027684030516660369002688,170826244593452073187050580340874055878,11419244786779790223205491521777705592347332816,35569087906677856276690,186104251986539797038821883895200616659,1050918905173635235550242280267536661909723,43974660955555465882030788471492836,204715715923834479875035254791665914105,745384844551846867493296170711402332502250968880517380,252573765106094788093570493781053444369,244597424061034291742784208821217038615,111412123033861912328733465295366330586166653704793301149094761599966070095246315137110312,22717804197570936019325552790081839,2795589178279578608743152335584827031729545696354209435958,43567507215594198805125342282715448,128285999166703519964845377171729322299,252573765135816230549585931142220648764,42512821916204311943080085215842621,6277796229280934784915569222386427811999465808485388652879,20203458987565664189559851069346132,2466242550864079988654623822170,16227383606804815303860664960029041,141578765545844340005393076749823316341,1393963411845533490945449644378589418361223,128285836808391485542111762608154907042,16227898661188962097046248350814627,24502874215652749248897149037777316,310731275328067082968666573,3763488851832612090560235606511,70272906274666888776935882943568341820880054065689266532105621809742492919298226226334383714852770296,93912587145765520826816924173921036822300736262651,32617681022448050770428,2341300876828104719811335405163223560131069,8377986852074668330464950071799468925890830001017215213715522306190382012436627655670713261593087]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1158844284205509101718812181241428687748162881105679574018314212579875751151088553909899983713131573156339595100113844697611397767405079044752865984649676549819482762265203273295069141863960626464029621126913206792538699734924239897726166449998247400680856971579715979462424193124272837484864401441078836070317282630827665394157028068645739667748105653762066373969344535734616171870866094385917500254614444211791518798097801285962405547355047721338626529625696502378863646572686788596094420100704352656864169281330668163084185254083689523487318357081485163195049500637822325531587743047989906824308783806330513379697634783349887680443811578336040860206228358332709701908399745478608665808290444711346936582856288283102228703093424543203416244270339665959760967486410676992503885598661229497668892702674018057312327975905319709370501230131111605189830124484094580917983645126170642129520928469232616578780553729246163454909061826073286438317265283307263292242625350181029014270595520416133657546806523984642715874253118345983443501221683802464999571316130777145118774223758387556640678010137748994111616469896111409442548110248947553486319987349101695784473520249907813509064982622273264552125944615484377232531894237276960178161541132084100273428516027804257424064598921583612434204120166635426726023605917783696859949573318765280694591879161953174940864341648206114531014234610106388609342413910614188611604054432039710823980400425058829192671061934217376759181120863369601355571967123808405178022957526724077349409792646045063187462277372596348246731518854505691773735621638046609937134217809114405739622975415497873798989289690100804393149603624537388524644255402602284397101492970873883127343061583842165522075014081499683046367809135887376436298193694954314013496918909669435037123090352063728012183700737099921535253956813216762431363975052584223247689326620962078953212232961633831182480485649672126869198156393386539980765288963678881771656878773313947169093631807292703170699731238041163824651664071181020815433920365933424551498424750512830508683321177638359390471140333033069338046452715690721638206304683985291474835853324867134981540898087462892788549762230196658625392796191939741651201394349313867144450963173464846016916422662867742692860370582157744282372636039510833393143535543726480927477146672043881912423703481509842853843077621706043783839659175252596098973483548546323700252315143257402830983408448341179715530856671173854594499878991746445022767567134698040610818580042713525616739435602096277060199787886128425991386057603936339910114852213773330184048450288731148209908438446253955145962683520215073748621537358442822495359154492193086783588313619520221906271118991917187961136901615873388445859728474899047770481656408432860247498249087274166219952778402549467463081929038254576407909061315316445419958702035289395494527186120931162990196149207887218207349746112274952035309803744156834527643490123765626403897001589896488219287560461098049676160187096369486)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4536095224758256227553485591063,32886730854116157514563312765433374896712696566308,36348583891762914624401709066097286,4496476306026850073976747791020,249914984625687904231195323970551976621,329669314529127012267222960764056244910,68632468231079629833656506273230125796865176992519357204875562169943599482649822124931969177606001451,6277772272711426606183972541545876137455902430302881223478,40161567950068951842328705229722425,334986226631124635566015799560618382140,20528264761449158454122476777116484,68632468296269754915837843160718140817716435543304417810979012974044263037531775743515038318088786919,49819812266069539536330991367659496402944265791241510981112824,766340221473960279707765802815517386665051871588914175]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 187208632298013491438541782223422822276669572028171494358016197166454236341170865487087040352707354222658754152058559621236254768861669663584319659874728308053029586817006708197820179490435343648510386000009645695128300917773309370059156910131415669717496990583265233642480771853812087103127620317668102657911138072400294440282445930253196024724327048830256020591134198077118341147449869513856107194476426589878399164073298527400364695160135755490336191918996445879166050662633383510038782503409107616987562321866976437599692195025165119101989779972349482908540007271342011439851996108581847734325452171036376389262182788377409914827361755360614379746821463845532765320065707143366833381790010412228238450452151552734574486101162451417077346586455251180247658272256712814042895338111510111600863011607884736639662929087154172756397941452064812316671403421066893355049048941385703245665397867158562627602780340626517022283569675101428050630582658862802563770310364866016769312734576332924153760286314999315191687285710608814802969085643245825026454402371854806294575434331693125326246660036420810493854717885910858072026201365979927783611530542626184623630532977036720862176573058032075748899594801236730214916346885602146416980753324063242472545810123273476527867364345219666640181211704620732233358191995057964177829972589095142174187752316462608170567642082269259585779234998908402215134471477265991828252019305335030087319734529045692429388728376793049985081546879845851084738584675599922142244304747501776261535499326680525156189596963042382943229484649600147563417846638363932527868119025318618231766922908593033816628210125713306169185360301481583052682962126424538091791970462180895672441335734552453311084496375927482217677155560213764421522654799734328282526595325072267903813303781400907353849167093479488929811075451757830337368490712093911864337688657148235969973370466080195101762372418325766325574872039344925848891300711059218148435091924651063010290762865234745432773371536042587033197046237166523462222465436712737691640872336173449232378893210328945112230162254556340331939431309425815415474373950516329393163662079076558918705104005916768600740783646006512494760583470995982963623037071117518096028188940353751033580932839570142146593687457961704883601436806807257112138286413014195780659120425528021024991427409607717491482966087868016016962861613500611816388791876633998505708694872301729743427003947318249954850996534358902795456316686038486182238103123291727630124860066342742659101997023187570820955644618795659074785877932967989566733823316474716624615027932438470472503383931952945196362858973034485850456846750053595466962899781309758471364876751716547395201307948909011415560751279037485783331133469253079174220125774267018219607052504740462577073048939764747219243209355919666906789361427768595494251215335270656873035463952828326)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [13470597561010530488816491844017154292746228929,43567269502090665129625028923593923,252573765581478272060221599536183153862,3169205089899514502266808702151,34400878286054996355003299541554378,334986226631124635566015735788138665163,140940973260,145237710029,143085245646,3644650234838908657026756777167,36602664120129122505940,159522937652551518301818529339929433303,281815159004971260743622292214492959961,337644439194149424428049649083057312988,3644650234838908665822849799389,41216362200273177183272971102196960,337644682622678749505226878858565653731,24989711405599679413259709092336869,147387618534,233962301564954217193286210091148645610,42269670743487100654289191162680556,29856974738307892383682901658997997,146314007792,139865003249,29856826167367962444069992996017395,146311648501,281811264772426257750606996552715343095,3644632100508856551023087981816,30506011848043778176203174583112955,2991094064391856910206391096573,233962301564917945434128989302559872254,37929982867170267763971,249914984615784383621548223609961157893,249914984615784381850534671952799077639,212692057929625910616795628322530792715,2206991148294064896001969964121238533673771585601999574301,25962752021863400093065534578922802,25962752094399687139706233443358003,212692057335377215059369014069516309813,204715715834702797636837746145349113144,25962722379003041012121119165551951,34401264525765547754731697400452461,2341300876828104719811334990829858818790768,43162096766047774152942870219265393,751328401830199965595201289394025873053751355124290930,43242750948432238402841872903017844,40242836255903469238386607995000184,29858083935000943687662457752917370,289792231345834419250932274953537066363,252567355894381476621443718037472712064,281816538773338266188432059822844941697,504875935544849192833306419429247092016593834731441294685406164125906226354939826040883201499126022861298582906049922,475324430897553326862244799870085571268748335116232386286629354056784666774341219097310370375627119818147823737738628,4700810827069571778554560591320141189433502663963928801833400124030453736530966280093292802470141764284138043027377722757,3723878398533908730527130326408,29856945013239396743135804331038090,297767842154862020708585894520412968335,29856945013238511299349896722158992,212690516010896621932307325074059302291,2003742094175831478059071972453712238384536,22717804197572706780649241734026649,25962752089568706389893164498195867,169927248626021776299585706699866426249880182835432667179431051120174024692421079445080155412496425536478047394253288381998011805,4912455596463784758257670165919,25962682735907564155164629111149985,29856945013238511299404873109771682,4437082994599965164110731023779,244597424051106590845695162835050861989,34887794776707811614253449079100839,25962752089563983807211123655054761,1481023850744702943302068360190755915175338,7405832655303098032860190200639126858159774909499028280747,40242806545342526425218438690805164,41657524977320113908159717963498964063937754142129,42594189297145527381072347183257011,244591987919657472650655796081387279796,60728522873904446574763902671898537551491504846012824581898246352676987033876931384710597754110572061553043019189,4912455596463820795857493038518,685878901509536325152860920405228007539643191842782116918478046935722742490779438302055355675168387773708242060940727,44542568424457712653901311507502521,212692057454248473050364196373801211324,41945152189828673927506035142104511,38133366589275718217158620500137409,334986226591504507170974256626002564546,30830976061325863755319075577107909,30830976061325863755319076650915272,40242687689799242288995239051302347,34400779250852148744550678072137165,200727545010068633427437175704557557199,676028399960437705349791160380192104088373257025165755251490973584661312047905135649201789111447158863506585063364049,30830530399284353119650679734310355,305741587804222453912633502745214981589,2532094851809355828592890491909693046824226052331673073105667172816786510374330666937360177197193493501921945729653380568,2911758290802529200292499756505,2373977959347879584934389398718513078212060,4476666848432088471460024292829,30506011848044368562144912618558944,904031575804392245143645056591249485087655456158094819,5556157812406466560071081203173,249905249059177049409469909313231001063,29856945022911245589494672979957224,244597423595537402833757533893366814185,662483960330427109682422579829821547236912791813303081357199337742889113440928668486540266518665685424525094867277290,2532094851809355828592890491909695533865389160758063807456525480011817256627164263885955439176591528228503423067967559147,513495124400310485160992459451153507536455027696855611144019853308084977992454840862130072242382098157725032778929644,2351393827036686445923794770557869327643465902579449647981905653666915545725513412080207040907341854644066817922685104385567192356335,24503517952928574582014416839185907,380176407275923842260080016913644009504578146004178420,289791419692923541869961864077247124982,30506011845625926320801136804271607,281815158995077412869076046160164296184,30506011848043778158188776342066683,34401264537855543892709526683784702,42350324925871564904188193846433279]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 67540065132139163209682560548970248540859814933626943471864376226075656302003796140989963335024316979879635987956739256588900850311100861276364105080055289196682570046232522463518547698282186761291783756523799074922618534002000126068669722717347880309464168475762378304318416745262063013950095294854652497902725759476176556562695401595284247823159701367506472186216146510560783262299204627808501216703524406697877903966200025275283388184720826653986954178224789766074883473561994442945604087329158432740082945983025193922655644410926381122930854684950175233095626025711949842123238326887272206496982852286157393593278071896547810011964908094627188026559817865540777230548489919073054588792253673096309678838471146439862571200304252895295866011098680367086173996326504044913753276656939659010036425276026385333679250356720252150287140612125660022328566403794604178220482383558336124257898945256577126103920983134535940569572845313165330124445407024778687771410530225886604158369227106586120038838131806609437045139650855828875602457533577154794224908595977121223206434448628862419741711109882521236387009831179254972275317579227946504721786178550093223679982355932589890766057553386387330851653262975347067074443129724135608783135738818967081863798675120247331225514381876086336594187204895721993931578738455611222394983178955941893884326452458998717413441945084187984417925664707705399421284438678914429022894175527378400870619584173319178695154984813170824950129329847710133486291231375821103749324849183035773796024576331432996445879046971289564289046045856702599829462411737923015827608735745737207687764864279944362683097908717556183371761025483235222498333132452950750969575864354636602760722773596891761695675027919822907793928485382309812662617924987614536618013694406612025458386322188912687858176151700768098633912395753078695550821059085276493433098879929420857304161282781582547750044096949334591729148958088086353729432411862568731384565051563964010837442963451371476590385371062105051676903136338624439673705569372659397093430782420158237213531924612843916385217728329303916863136682594486435154201340119945058028437953410774682329922302052355481185017826527814924401714752221769186657177188338284047205962287624431590757578716091381839370170434325383765962629164391352630757396426184463463838615073494001226056679579995929192835033489389189622000641554737139716954077957060151345615472789883019454047081056241635838532062990901053435496289914793770716341233952306187475819670182592002778771256899872761524124654706512636542852516376895749430212221390277156259763639332957472873699611716988703603518844708754189799634678712581196182982277947314402327352882052562910338607916423487494812531277492006976793183408136121612855171546896317524713925770775090501031920995115294195640205524836494355924955696996279942905019356467031396003273023096055802976452859400720632709652160813896087071596619807856111429739460182454023718469259658825149130497940484479635824482985980714061123610334618439735785856178509672283497437078882101370922215150027284934088469319165603320276037720724154042280592280080522341054598981667537963615331066400905425862834403822301580704503087193286669358284158576373709517877084695410921321509613719116785732441226797153456823726304286037227099420164510320266674025440505998743082924770214467095157516043732988654198631863813583465994479911193114)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [42837340469862738669863241236420100,43486615319706200879726026239841798,679722338041349694337794659873634378276635177744131714274426716107246616715958698129034008005177836017377994613036554,44461359499843887198057040104986124,45110396607160740651623352146138637,45434994447018386152554990564087312,138791065105,138790016530,138790278675,138790802965,138791851542,41944676733798531495709248820712983,41944914447302065171209562179835416,139867362841,139863954971,139865527836,139866314269,139867100702,42269195287456958222492404841289247,145238496800,145239021089,145236661794,145237972515,145238758948,145238890021,145239283238,666177898411339085546721400355156200637103322207549393584503900233599881605030832996348222547725929953304928065787431,666177898411339092108573739839210011031139017369909216982319490249537149857006531981360353980061146265850716241368616,146312369706,146312435243,140937827886,140939335215,140939400752,42593713841115384949275560861865521,142011307570,142013142579,142014453300,42918232394773811676058716882441781,143087670838,143085311543,143086884408,143085049401,143084983866,143085180475,143086753340,143086818877,143087539774,43242988661935772078342186262140479,144159053376,144159905345,144158791234,144158922307,144160101957,144160364102,147385390663,147384997448,147386570313,147385914954,147387487819,147383948877,147384342094,148461098576,148458739281,148459918931,680953650734987015251326040392710055814008224433973936084984510260192027269342286975628572393307773318607413562152532,44867086978116139380684467528078933,149533660759,150607009368,150606616153,150606222938,150605960795,690804152284085635054395800417745959265278159251590297751971583611253457712216589628482138957029002228809070559729245,690804152284085641616248139901799769659313854413950121149787173627190725964192288613494270389364218541354858735310430,42269848960903835281478738002482783,42594367514562262008261894023059040,41945587930209488362755018442872417,151543675336351048668060146665005782626,44542112777886345611356556604085859,45110416416619516040888584421906020,44217990394058842542234905365321317,44867027501375695995801217406473830,45516064608692549449367529447626343,156864157617870763629943417648714356328,159526507950930367488157768059916392041,156865455810931268328535888691189913194,45435014256477161523720047385777771,44542588233916488025066368329193068,25963197756440607443559670334101101,5031294213900534324130001360496,30830976061325863755319075576125041,4912451970867007620265117259378,3644646608061341711345616721523,29857420399139886651724736125900404,3644646609242095408873055229557,3169281252668908119266956416630,3169281252668872081673844430455,4437086614293784211702045218424,4437010451524426632295009490553,3723878398533908730527935633019,3723878398533872701730916669052,3723878398533908756916214699645,5070913132336882697304813868670,4952064843050818288247934424703,3763492480381300689683561191041,3723878398533908756920510715522,3644650234838872628229737813635,2674044787859293618926168249988,4912455596463784758257938601606,29856974740725743914825768683083399,3941811461496542637806823085704,4674732419752592854441660257929,2753282622960706511864854681226,2733473164185317259833700914827,4991683760158784831759117457036,4991683760158820860556136421005,3723878398533908756920509666958,3882421770796710636236935665295,3248480404358026903089242707600,3248480404358026903088705836689,3446574989898129970780940670610,5031297842006212819711761979027,4991675297235325671585865275028,4991683760158820886948710454933,4991683760158820886944415487638,215350837716757361802056450171237144215,4912455596463820795851050587800,4912437462133768681051288770201,4120135278462438790265752262299,4120135273887592216790255015580,4734189810446059357422129976989,3684259480983130226464554358430,3090043418600422826864725464735,4120135278462438794663798773408,4437086614293820249297305212577,4437086614293820249295157204642,3169281252668908119269104424611,3644650234838908665829293299364,3644650234838908665829292250789,3248461060364195340917863093926,3248480403177309174984658392743,28559851264043388645279596993844904,41216362206317068411627154429089449,29856826167367962444069992995919530,28559851265248772635984480359683755,25962603507745050016945417319618220,3644649025913053013600563107501,36348613544294680262278551577204399,3169272794910591342927906903728,25962722379003041012127721604519601,29856964829951874714095794441852594,41216391921713714539212265485670067,34401264525766285732600836907079348,3723877190198438993646546851509,30506011848043778176238358955202230,40891873368057206489992163032307383,30506001937269170889557269914818233,30506011848043777960030392737830589,35374939035030261663501614721930943,34401264525765547754731671629633217,30506011845625926320801142173079234,2373932095302306522208932002361829561603780,285803330275256584802972368094839117511,36347989610424589072672802137446089,30830976061325863755319075576911563,666177898411339087460932948054799785529513032345899114810973337641843451920741245117843337760705286614861178315314893,183031464751641103536660631728175420662917198118227765445862597987239765235174267989104344,3000315644417998617327262469111313143441205664900674349206302045719825769794698932887441771942307164331635067615229798909775330776796,354247131342993247830427383323773179614,1481023850745307100354381416260042961983199,1101580559825538052023627637069929890192535368644171488,29856974723800339718400574065514210,30506011840787713996911619969029859,30506011840787714159041206554367716,30830530399283615249872336041449190,305740289611161949215212099532488087272,2532094851809355828592890491909693046824226052332225226298320265167064806303285280031043654248487543293521927809408276201,372203474579307724337596985681841821419,3479275619725248328983523385117586881175983853,244591987919657472651178308204752180974,3114405128403832712753000328021233302698056496500839651055,163707363415856724000925370810305104239307542402802,353584951541336113086410922290035365620,36348613544294680244246560344676085,19983809010724697684683687476414479662195316472,36348613544294975356125141701793530,36348613544293942338457013966608124,2341280274929994897358997897899396608464637,10544838510015920506478571170457858477467634376103020467968,233962301564954213651349218352329398017,10544838505996790878585371873455051089480949450164382471938,40891873368057206489992157663500036,200727545178486508832921899180687038213,41216391921715633288841700593538823,281816538684205374434173162794622654217,11280538137644487117459915507465246349910508161107757504268,23934372461785990591040876000122637,233962301564951795799655930503409702672,233962301564954213651331188558778078994,372204042546194121397460360335843202836,4991680133381362016668612302614,35038498446891999929007809915510853045334297575073818505599342582172949254217737742946311343833657862919178895574489257580313,281815159173344405303593612030386640666,1481023850745019875295676635358312045745947,383601937152499370765384421409387841644827254040018607056572228646055319213857,5031294214637899650934769096483,269408099156990343750078204944663368059641247310124836,3666789717468756055520180534594975302442822852179804280407148453795624,309093609840049569638139053318473000907291230455369507548017584390884918424560693156868870148701620326019553994839849,2552298230937917685914956055429327355019008308880095843172261232227360067516913009133437448791543607812538932169791346475,37484250253795169763518807280129837,353595011675925481313622101479824365358,47489730822237565450709589855320293242477733425583309436134607643176474422,60728522873904446574763902671898574604960060787195360124613449132807500080272024389691090380537454593754527799098,30830500677841897104197927283627835,3248595254672217664877706352444,36348613544294680244259755021211453,41216391921714895419063365491627838,36348613544294532688325962169227072,19983776343620637429534239497645663155725276996,40242836246231619437187652528805702,34401432955729326045929113350575944,2373934754001716723890069369864713362085706,337644682622688423272516633379289798475,36348613611995263976402144514283341,3248480403915305045320213469007,348928272010818129802198241841128773457,40891873368057206183740783516686163,40242806545342526317200218160273237,40242806545342526317202417183528791,11330096293040006539402480719477573655202961240,3723877189607836898926196954969,5476929649892202222477537253210,44867176101329992963947236874852187,2703965711783543760327469995870,233962301535226727747097546739365713759,245263012109722632767888566563999061858,2814859607507293618933214021940750292457315,446096283949101959950210918,4446986516095056019600655914857,26611551472501694385977413647636331,3258562849383394123482277648238,52093929536524157818738,26449272401930184010181749831210867,236968727547448260767086522290024252662352056466834517009813837688,28559851264039846780347651235780474,2989201166283088550330809790092866999097211,233962301555014424824607943530302183294,233962301555014424824607943539160553343,289791500574969112473386972039515608960,446104400660633770826766209,159521477319078196647846131822777866116,22068687926168621525962682699880329,281816538773338266188432064228407646090,249905249059174629048298761330619094925,337644682622696886934710375181049501582,362234832558000212017263669949102102416,3644641772358171363418626856850,3836087548218650282393803440915119821295818644,25962128096455789640779783964759958,285803329829580036330057194135986018200,36347989618887069809970807240136602,30505982130228099601562316544186270,40891873363220765341772897511544735,40891873368057206489989958640244642,676028399960437705349791160380192286265459473926179727910748360025333801220134098491004650561908358369465153674647459,3044678359523931660006219341244870518889732533604104743856709918530387047425289382344752893687859658157856076509025597885051364808614,36348583901434321181318742463748008,204715715923878005484186006542571313065,25962752096817538851017280993007531,212686865177196978851373818865549481900,200727545634048443732645679314963470254,29856964834787577434037588602558383,3644650234838908665820970751921,29856964829951874155576872342689715,92810431700017769278822584012540072934480524401835329842517942,25962752096817538850997489246410680,281815159094115033863545688613008447418,35374384433056663080426609337604028,10794834846150292915268020629002363708123715517,30506011845625926320801133582129087,281816538773349146078086733716388059072,904032306555553959085484315401121974477038676600952770,22717804237470210811408947867817923,354244615769565360657607717522465986505,107069113233770075964654000251119853755270839671919328006084554,36348613544293647100473243922864076,3723877189608053087101741963214,372203474579310141894088338353777874896,4437078158896686718790319642579,10544838494668413763817148472316243839324755123876230600662,16415090826825700055800632573809323406120720343,281816538684202956582425836142583879640,3723878398533908730527935535066,353584951580955029456525739244800514012,252563705030939839788697532302248220637,25962752089563983933305310782461918,186104252313394660267135303733100156896,186104251956814728986137381747525162977,12163153803728328577565910284213938512085850501961129138148,40242836246231619959664587495086053,22717804197571231167230731606038503,2351393827036686445925598451281597334408959248754121983998034274914368893885141470062900061560578795334129082439982619752855624587249,200727545178490136053102600837240395762,200728924837970407902619165202551576563,70047539875948008575358399619462128255826063037669492557689940572037083770182873945146771005990106941567510091764,29856974740725743986867969826723829,350936555684355638941192705867319154679,116932263533857540553524040141639520911905914099707,40242836260739172552926703639762940,25962742176372263093350481607530493,29856974740725743986942745207379966,36348613611995264102518327780743167]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1767247861343850964786632246530084293638634470694542997477422540698084729960773633940319405146182953430254120885352416802982947911581527394637725009342686023468414158574627933417145963331945555560997805336534835759839384295041587548178935148231779783647376516514953988887235942271882761106616866563923829765069797106683969474074086249134903142454825126277550615256361976180806021221438286485968501655645044521624420439163909756767550356595796538323878517144819245928038815937229589015813273663917707111433333583946571622453450233790572171300531914059790690617329488212781167714875416932316899292525369132677932293455294572579566232635523164350677909577701070520475680092279006614613779301662875856972726457993264231341763405536395281189476894390916091313288269637794139868490032979130054726993711987134040469035382826071657590824637344644066596678664558597664701029641057577448345888570328871917185650221602151050778667892368806027268591307582485984176078525959899023253287740267473540125583559881235511672110283982268553072684122678221104944451267474786592774929634935920130653258384110479129064892938745041862324916927274302623208991554900673639482541937084756946005439458574481968900913864193528626255350644244095726617377232520672719598952747869161756434904799611061652333261346545924394610075321869244839963313528137858632776058146498157977556016795503661211338154517998408392220170404094680282977009479953488801576177635566395131173889041365685249843969287289919451196470643318692516151585007028867650766134155633168609362495371174955747553854679900018327056706047792559945328103043605361370428758442329394731456085058653178055676632400748215460296393619756784555398786774083580723421759494035849013864274798230926890677027792927616933033556098340237355059519708938037655209044812263091161928251244194597846847179650085654168910229769685689653452051496671203054638156559779822721161129825092380962855613028912148998331983517047637591670155033919431866122879132833483340830977204883689456867491959450379278014943310234768549246041042704603802180028272261263971973554217896455316029615191817179150417983739692693383596903883018362128311848906061376384235642816108134899087734703222071615215749441619267423479017357800504571500617226082749312875133145055720831750429287990044423626390915390601234561736315804943636721818352754302127894972418335750389618496706011580961860657859834527642330854706975075456153861155112072364594036053514802565013589997362643970801482000496159147511039212416357094361950560624021366210983882692711394982108786743698629103784234936918943846982477109140004764688431116330994685818335304923066743563481428228740794295823304770533817609576307095661515073669131294654434547105437233519834530067748888196416250989379410248063737174410065655958310439748656034104523903703344655398052896305991180686011048096359313255080197618940954777401138445606927281699182163494997124830541297154637813098995978752986466105316789566411445953577552593928206631338839118733794059979858730291872956576920989114059992617306252983961011960347821968202811532843387816442053580605012110333123634613157277148200570320968695312113845275402787570609404419575744738103741138247206268061646500789544761524356103838089005764569283238267284759832122299936567892984056724179943273670834170320390138141960438934846676752640784429069362772958826541814505766874437292511356539023683730051292831988412909832186180741491544226153345071724677686293977014445885373030606610193122563715268644881161956151243112651698870398505062242986297987158618988171181279870977314287094990803849105302536773647400479715468487201355483108679404915588811363516389756777935904781009580767523723674527115379410165258318568748010590231522665713743174786950610423048291386969238526562223769190259596082812028497967856232093417057296569452857173499580567994208016044033110092595293158118314956161549059605703580326132937744422984065016850970994876465988360485196778677171243596234698780758925379670989609642772800371901316547888033361135022794835229353754351053089644667255687395402364259978155949427905396324185495645794304974340353465381728763888145558527481175042620554668837466468704205119153844920879610834453506)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [41216391921714895004714603023603712,4437086614293820233901189404673,354245183993957794326849152608494524419,180789044280397931634582743388680099845,24502874167286566609022247913330697,85508105368150102447628187303475393256966192437259,289791906767859638938543304787067803661,29856964829951874786153388748281870,40242836246230733993472114470328335,25962742176372263093370273354127376,204721639615668693855384491907104249875,36348583891762914624417102766184471,180786690887050145888953636101090940953,37321971167507476194809173950994459,1341088528850547207576482719799430839476078809672063006,212690516010925636152086164764332398623,40891873368057206742191543141799969,19536142109271471869959001131760699887784434642762280959987837361391362552121239490215618848268148751412008833604205665132405042473703466,7185365533183142765304689907545254166848279199368771735622302692382765,353583896776796470836774495817057769519,289791500574969112473224703885473126449,281816538684202956582497904731738085426,2532094851809355828592890491909695533865389160758616028045755235460330289008268869889908612537407739017138562425572923443,354245183993957793293813470082250151989,814236913868562613425791582018472454602638683931875382,41468604950067456088123,233962301564917944991317048532981880893,455767690506018993347860544,2703702151933648721566110947393,4912455596463262281318677256258,34401432955729326045929121403639877,167502038204720104756529083238304880711,281816538674303064078745417750848739401,63884964105152477832301010741227490306846834393561795193926630294675212662324974349560414068839038541719146698827,281815159004974888111431055650571163724,25962752021862366931282220647487579,30506011840789780320504644432992348,29856964820279730161315023364266078,233962301555033768375573541551139199079,29856964820279139865504664390113384,29856964820280025435358374872520809,4437082995780556760637812775027,8444846467282053641721710994722713419121542694545210285779275735917079019129132373482925075830997,29856964829951874587979611712690391,35537218124944732582975341588060378,36347989616469661018706706166716636,29857420400348812579478538015906016,30506011848043777960030392468412651,30506011845625926320768148233296180,40891804034951787901631408023181628,3723874771756359746468746926398,186104251976621769467129513556235032895,40891873363218994148088242318776640,5877966123618708124673483716254079953046857996860332274122132233689409,157130338172143902267518732275659071711016882805070,30506011848043777960050183677712719,180786690887019922300471196623978010960,281815159004980933183323050765439998289,1022703472910812424905714501522553566835956807170787411912520877576169914262632557253306194259,233962301564954213651331188547771996500,30506011845625926320820924791429461,233962301564951795799655915099240569174,180786691055409991231495137509729638743,1125555034958903081459006427133241683011721240740108634,154206999769849879935613096073354287451,2901971893276794588750624522022908462209372,28559851261621995177147189905332574,26286993318060046896767398479763807,981873342138933371907235151074264588857644951395211616,204715715923878001794837172006498736481,904040344814216246511890287541567807235314452946688354,3451286243453671174428721459369040717621682186830831619105477714811257,233962301564954213651349202946281675130,170157735818306492290426199599227476347,15543211439966872440992455267326209994860578714409766979269170964666867791112392448385,220874459681632489189325074483418118282433556391904566703409705463050557881259645731441435946326475013200152865890668838361963539842565917255054060786379622389841453671877137504767]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 137094555936951240552321368634610887860015708499999994345419237751581000470526163591304203383993406341292070213585564107802480578827883690780867698558792401663912829502269877259854735290680945438172002920340557691081525006139301883099785297903930640133196763466535990960668058848213459005675805914740416461940922658280556370342613161000310107832173191974606585177870397120170248096711428639825733904786143635941927890628089479561019746493898296489292626944602983618571248721204016886922188815626334071895749719382413051999088952270539038618160092322789168893860119934285829870906205498744369650145819414763041982162594271637302114774718903109407622537893132680825170810081354593369364123138658475816566793919977753864884865913918113836180419005830596095153361929588651713358860847046366270139704504856706181426626077941139861363830345192458965364933054164484415890480447482967007257723138194685396816042717978077829010880021261624735282786763391629876986744462765790050177168988779165740174034338433048527756992775346743576089173818239658686205792903982443839261734904606329289683807379640815940423914203590997707482784587959947158627256423987052926431303250656984975306888585693702143066117204156720222635342456970744112339607065735584416778509553916125207791379632281102782940916273806765697178853533196589108074655323455644414801352965788733552995390859240434020733013927499292079003103329611979515149823454562302602228041550606458223123031633240149443432469533372995442873330113439285856219288074096630774603826437781147928753257940261146320413504907094292672240173547065590007753717491777544599578854768688651680833114639204594127072063556113344102387214741887236618310610139426876471160002731490119787561412180699602068272183887941037106383335959282284196419975401925483463223128713380347690640320054772564225340103806575596890751761164562759211367789398359208124006839584468904707776591311472168502377770615938520767549829967641184324365539583901746266779177707458602167684171418458378586509080942484155674935284897686257397821220347703513369415315797315061648045108494242947202476277150604761104297592835465559042970940259863477732573671137441987480602087676591162554117108107157130139715048674915950276131468432492192510067293599196365859682564226195744854759961960768801095704586891250020472207635754722874995665805115819835330089798263516551910498956806910527800854718732093396804109072823282552217721589425626017920712037241678870896318911914184889249081647720894911352894866024919441601341508270411212050530120079702576721728733548849237631255540632357467721605898775876267583080151134374665477691561579605123873896720426281839899918325564077991150577307507668768472047894720527945226495569131149254859952080403572232745029089981121385907717650016447118777191139538242224327402073167105200842728942047177660745794358952698752919488970330414953223168420671107758730320619596462456865560613300826991302702835765839173275049112143307504028553737207409934042059572734333825115964734258196150786289384790872516957704188675848104849789561172422851267415226899622603694680667091978965398567249653006980268621210252150526972681466)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2418041470226497628573937891981285264989013477488737157165258303680761619431791661495326363337103361177065165461892828728388241955352,4991683760158820860555331115638,717525161574549329067330228589518008473068374864370425005232396923,904040344814216246511890287541567807235314452946590341,29856974723800044570442618959862414,4912455596463658604682418625167,3169272790188170816862733474449,25962603507745050016945417319389842,119857585710319015125355296985217002404918193134227,25962722379007763540757770020625045,351586728002387961548005855961689463447,281815889647099267244372945263656180376,30506011840787713996911622384949913,30830530399281401352353118770600608,4912447133983083493446827645602,289792231296310772607553017854593473187,3169280052597579674625787075241,4912451970867007552095396338347,212690516010925636151978058582066207404,30505942510100885079679265815665325,3723874771756197643273661881008,1481023850745019889802343514673519327124147,5110366402697681060245363628745,35374939035030261663501588951112404,2003795266946496588838275863450103894022874,351586728002387962581041538487933836034,8377999082248365912369756551327843916936479780454934706435884673401220790837301350391497827130118,30505942506474107620828778805762825,218001829662727834746766376423557012234,343610791803286033674377261040223230740,186104251956814728838563429157848750869,199140794345482287699605245233434311203093951683352,23059329904700641910780984190823566856069159706,133426354978,54455112777958980426531,21905774902143333542426947486849829,32291319492581300620417374741437222,23853123972658047144816119916895015,203386325559850936588295129537867520808,36835133924360283479665662222244649,36672854840491326993900825301064490,4437086614293694133112160033579,4437010451524300507314308258605,3644649027684030448490648083246,4437086614293658086721343986479,4912451969686361943163406818097,25963197755239945819309065552829234,4437082994599965161911707769651,36672854840491326993900826643241780,5159836853209985630387390552885,3723877189608053087104158898998,3723874771756197649870732565303,5199430377267353556949168986936,5437327665273008792122359421753,5546266388730122256313482353466,5120233650661538181613068163900,5437269626206829298261298420541,4991680133381109777699910097726,281815159094115033715935707226313071423,29856974740725743968868964479966017,29856964829951874786153388479781698,29856974740725743986867969558223683,28559851264042208053658877703494468,34401432943640363051731204000979781,3723874771756197669658719722310,3723877189607836898917606005575,281816538684205374286563181407927278408,29856964820279730161315023095765833,11683816870639157026141793046502218,180786690887050145741343654714395564875,35374988619123491063346348387081036,2003795266946496588842850655980383863053133,204715715923878000761675388690687990606,2003795266946496588841817638312256127671119,163707095806951563424863613256323665909027014187857,1484759985806680734566151157740958848232116842340293458,309093609840009256420030577625695255546924817601156606077120767951630693139647659282830386474907683858958980768439123,373681720590049961508890890608449808064944913542545304480410753548198413113517889868955898425415985464777684653000535839741156180,366249468312743971841706844373939592701150234049168314805620492188575388954440858402509443355916891471453842725700596819189406549,1287211731689061386545984753071077159515751818330381142,32886730854124797821054468377034102546341315058519,904032306555553959089378686600246694100966922827078489,4277160454942871085083961171327008428385534371957253235546794748628757369848036538429564147003598003357621098723349207898,1676260544721728074391595157167801099542558120644516700,447606166683197760683615782468577704922341420401486074406953392989,22342708099565453941660230187277626966688967790334975346315609527747438242948569996126,951960147994048557656072023997477334396418962269070087801284635574507177696845402326706653633185925143391,55635704398676391730016,330041766593454182076881761,44867007741484650152229848714681186,44867176101329992963947234995575651,45110396607160740651623356712459108,45516044799233774060102301738179429,3169280052007283877461758483302,28559851247114885305709853414300519,45369243018685753047558953482247483697950513472589690832993225910064407104360624944395273630839710597499674010212649805126504,16772077008469367557939073700137227937635113833,13069576964273974769410437655799813804353867107354575739754,566441570391854187829576990391196484139802351957303064812823016205094930532847428319031222798937317851595593645923179,135576197996,212690516010896621932307325074059074413,1053717844979177208324426795761812552790788022872185710,128627666623434717813040380341575231875032212708207,25962752096817538832985289760185201,350926495242691863256592653627729189747,21905774932368840270103697900542836,388070205934956382462778231,37403754382630836803292421624896376,29856905399157844589200000361732987,30506011840789337598651277476895613,354245021734680964080414049705878723554,5279133646005376947520297606118,8458985133772386420408151440425518909048761452564526541325174625104850297681375964205729284616144648807750641,417073971721761641438269148223995785679614063159243842515698191816278589676539,13512333280133455760363685271787174867737846036630839166198558906755327606454868645484818755941470200971346562569099228943484499350586397053235076095]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 26313978429724840102183199574096469538080509670452072680978986730233204462591203923159041623889555660125923677753790807833255170517282412087934106690300587449581948325900371321303632517875242564580381065448817784822805756935047146599592049133917228744832718425283156994294573406648267446858772833519303840210514143103087282764731389159785076114158668861295440073509252520632229375927418761781332049945875376373718136233645168115041588558834613723300186863228932856036259395401911770103597387189022283020011740445397137501533476690339029357424549240708893527287402807611315172656940946311088720457567157513390517832897377705063131324293306432693417697551675793565683053454113782821210730445748015269761100554719715457800639550709737988195504843822006550128294164798639170339007964599036296455980540802824765239350871065956306272790169937708624578389178388321154106026294441481946550466575709610134376600697473812464532351263774139577415272369620297101394591626203545055493788582077518904719010138689723949413782193820848967525680888314656381841241456459486512502504537476793225302076327376894006127577836648995691310963575467622038753963792410202995499502572767975654667743712895876424070937935108457743382887062246288958553767683118705695422987010689915488192904792638363639429307922010602199820225158616208221457517820939430959327024720362939480198071362607837965122080358090307351624430077978406717578263719453371573444267344460887979924082970755103644262670015227224662306242564960806575576830351517741103474103663317491279114136911553471616618018869499762823493982360377065017627923104508775503642275486168765809951940923404014899486754336824901130881287607890467910510276439952714631094159747824717320720188972120575481137576891207052999434482564298357740360212996564465414754403672862720741023575486033117840744950123677052337547196963229583385234047355837673297794762387899633407078964687616953341958945204360348055873882117726469847130026696671724680029128325601662502332803295438936204328673913049897653192556062967021405002744291925810757891817160292904164974790096092794723277812046489293164461620716051079450847577948587680796139571879229286306685962952559485274048342796914994938981601773463591176628540304558825528564169985022145083444224414368408191534285833498087951780530265735968263732821653411178200232759235791829912742516156036790725235760733845348856055694671404057796304200389762179603987236047548575403513703511550175540509485978621633022243945792465197252136145187663513601478786335436630403067907391383961618597884509085095334680215021255965528416500110169029441447299074955768901110885869589045712654300566977803681494876440105189017257096683752528103672571777046655571328903610744117959786160819073695353710155033763093399292012923593475550173293936575400146535976427784737106686849580696952152164261136635430236466118431760877534368882038435438441350577177371374046955622148064015181132633471005173708394001840866916742781071600871471258503994793769038860036844347019467676621869723396325715606375152185270137395313971426961787784509181378703108070863140332683135871928783586766391825720412316901896400384235326721497388235119098046706229089708427688489450352587894287143681987684175681553506489767873793757197053254037715089854883191352273646336641688470359968738281766607304955350455650181033626628)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [566724052339466252340903375192876578410295038403591477021842747716295971228083008543476283428909481040908,186104252313359593744520944820638882846,838184349303914515473806082220227423812028689044085977,23670242534646443074498750620615684667407687186587964046905793123444847662102433493897068554438366107255786405725290426816379356687998288,92606082626591362797099145824683870077922053220262959985728863,1379933049449264361813528551765055801959011358364605803,281815159450642974103518793608595774828,44706441984292370988387788091718821806290687800320252062800942486408144907881573652192264580663636980327202373471867177639334,180786691213895330479694563797010488743,1481023850745346749501718801246537436634538,194750936535881156862761511874672274102826211319214,101210693039,186104252313341461628114156462893440433,3723878398533908756912188169651,126048701014703309232927239513908853565526521319740358454942940016753085884660001945899279466008518079,26611719851689112315658533853208000,2703749302401941072917420940739,69296006227062934520513113298628169747508343169514871170229703710643363673394586713063490523643904964325384756683,625545331532041966758482671784365861541077190696136814437369312352257697830667522965505220667623472570621072592969164,25962682755250377395092883033857485,74123229713424280057720230116379958501242384572075676354584017,15745153757304405338360521699106585456322649558,289786876145961771415217476801295687128,205442420519380044052443626669356802827589983263189680391553324624088745497228104164019568436217195300303882633670701343543205250364558384601,22554891247294107745196891917360610,244591987919657472651088220817162935779,69296006227062934520517190852025648452273473153921210870545067717585385411309720371225980130922867089018236018150,306417559684074933985653222376945262058,38095902499772320400435890937082759846802352423377232409911402775795893004875430005007075990409064077963601163973575049321965,40242806545342526425350395924061678,562238001002767075846164354286995595272286005622507655715134802944716983935097546885984172862813180632559,2896563935017990779398043879188531699064304,562241828791704659186639937669223762761960679077954070436027976450615489598671249888070490347018505002481,566724052339466252339082048995858017599978256885280241731957410902592846783224524816040654892228373749234,68633035781917097561466261636601158428950416149722362793845075898996785510240165227975126316149218803,69180182211087213184759761415522152762806615180027284129946822775850495981872162433866945698231066100,562241828791704659186275687251931438561163279970424660641032525168293213438436535061244445793542528409077,69145699490565865130620046843735188927940510053870833867360025353590966300118894399677220157980601923505261485558,566441570391854187829576990397662293326813838781562649810439831107984476921237514890934265918946095891968845196402167,562238001002791525252326974386095479546360032845843098080616870948703383088678127183703332988853130731000,562240188353661070932807351861451924101307235168886280462458054673083729812837420018591715651418335583737,68632568481768169159054755888516194731144677112539443458136891918795441457205006168528274645445615098,68632568481768169159054757698098980733580966880200008285075546936143692314631417801885272729152757243,566441570391854187829576965953230577312980803560214388897901898490363752930002507257248873666370498731928370995633660,566441570391854187829576990400646232745272558634494943299320756148587213826021601195577049780305052874044045449600509,68632902250134776883234334567449391817393202903866221204391974198718049431837203141727362582084427262,68632902274579208599248167602670740078305740836483841928383209206351734824089778738887403056285195775]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 32404794455112653787540213615100129973438650761637964222846933376304463786489232265281880050838762046692240391824978710051547381430674427766480182026917772205654652389751700970746740905878551277275788884027732023954403967758372908641597288802380690625332675683977713760145228372320830937056291522393570164624139273193257721054448193738958039849680709629237369024196915837003845557779724394474613540102070520023630822982952348436512210553668040913750780166881804418432506275235199772656722060535140528231822644413533987254227368554454964089359027825690819266977128906478300024682942252504137023513500891384611263006530265785024950687030311336864082514375906805130516590331661584632490309657406915260291127741628549593758321941516768464694050567034579070962567540026106184280309902113027940459466194219249443530378940078988591799167440176265747105946353191226641410400193125893873881762389781463214194980503702462418857885730181530092560047791578822569407970340364439364485651679681332316014401743378581207001004883247948484715411113714899651613419470880319194738037329845897619581565992891925661626458580078176424976810905573107086930164606126445352344905315696931303965057377159744572044361958278896337000330912208661416393124884533975656426998624005643836213620890271580672237580360215003314649446370271142364764901033777741642849407958217767909374254780507060545717494448781140866207509633655088177746663545196957110082872015678984667516190074140062240171235488479962404409948064035218527286712375566005066400751969190334447562515485185950909394990973922910248225041687250033002534163687444170471349112385416381554703762741909267812942376253962092849506339329075882389953480842152316120617385250251476083573419125617823942135943982439970401371504181064195217070464765884417637640199162108358566203102657021014749288414378810116522976994371595073375421703519695316768959831720404633432256037042091023989912070129620330476408502645808182852891537545578195659713286114934266410300609137086988905724440765613868605267317328320512770212248103456309295437017551278084243577401846869859670649037213526136085509059941996996207263235131412793206789980182868292110334546136960665072323821147205385023422661256597288452861853839905090114637190619551433850534736411552864803976372274789776449914911617166956144920830500495985007411566939759738510074599819558961538334350766930296997433189121524892539062083378980984743063820256813419067126823718138708161421651993026525918092117190474332968934432950494347448549448571674486399212502985787933037462705475907962044232183245649469611615303455195701318786789578769722085373332151307475752219713678981472764731888837235748427698357572346300135161522517080215750055587803102148907921177401254248355563417398238940825901602952412576821262521395384008654573113102449440456452869196811515036807077833867689358113005368322102184671490724188231032262840067950064833944201933938644494628118683061869001)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [562238547915617478699417466218716922959470105606410285808372658576150156879899692764527297930969818963456,610768827454562560962642140376760398773760573432848119342862329522391923516130726959903003325951600401968673255955969,76360459054585645852311737651314355028255055813973132487862923474899051374954811080122004460408026252915607969282,311559842643788780018281400731546958447343589489787251565102508614589156629583658281677721315251849361677950245772803,610769579171675658743145362939307658591994664586039358090052222873023948260603439904761986237600652826878395988155908,20989675379039087241360549592491901372621077045905368988624451228435475506820038315397642994776595842594054149633273197434293878538739205,67492362262031651583801048970765932077773934364322051946510713914646099605942796154281876197188025180387385908742,625545331532041965391450968794983408808263298747623461091638418043999925064560893959284596168013520555925336953560583,566441570391854187829576986323590340657841666244671272991683509005047689589365013618653367210183496365295432829607432,610769579171675657102707319352048715312617994247823334075175149703114620941275485097297236838068710409243513220865545,568904195815824820636252320111489625758386958714448966235399486030203773899815386307493178751081615202266840588983818,74556833394979938444284109216210697165999910339758052101324085789186556563687160915034236994887173302977279663627,671103149351027023237193141773810688996071252491729206200807978547569815092712269875251698199546639748755435643051532,38095882314862131186620184625456517517929003906031639027215824081604995097757149966672457546808694041415456973908716581658126,30506011840787713942824443169250831,337644682622688423272246417401647570448,205442420519380044052443632827273086655305326055488502730632929406192600953635987609030295962934663912596616860169343532612059970093386407441,233962301564917945138891001120778919442,2556639755520184917536569461820905012729836661011684738915058664799691312632341004832066512458073237834643726113371703595591341809178,455006387322800499140527227770466373234713213219741214,276497598014420332608055647049714867743,312081881174113294111126151012443398023795371272279636020513823226456575989441859594200221833255794418411999561104171179408727629,281815159004974887521045105129060310607,180786691213895330036846605238414876241,1481004571746467187767210688394810408148562,2902234423838251931440130062349815307673175,4437010450491282843585693621854,5538024652475905724780639287212814711929829875543048899297820219329560819315972154488529106902339905562092925970395799163,2902234423838578786295684908552753237827198,610768827454549121127057176898646430714558323547884258354994188944786096326752859105620947884133459952963341441408642,1032623221461647439739083534805954868421942539298037904008715527034343799995059117497562202335108921401071,22717804271320576536519529317277424,212690516010925636151815924593944469233,1595471651057511637145781069908116348316134054427729650,877146532584343725598514545732562385139941657791585929804631875323,69296006227062934520553857499599669201826305176312579677443994148671372263821170899314358994318607149729537171196,3169272794910591327533938548478,306402307212987555738287617718426935046,23772953751053621851310127175548314424260534023,877108569188086326858592593098039994441630826592665193215326002971,231295732262874978063462158256239451951,187014908827112419231800618846149484461031063942607699464069323346216845637784459133853495,289786957305314374480221021211861851960,567672882920352884508220289250542184760648036084830523105556049272611103792748522335775368828889156911144829167181647,850780496270947030184113091622970377538553910440664842034571485025,20563339771272406733004353355619055951843270506,50912363372501730798130204527461405067163895284065206006637718561114660732,107069113233782134334449212783480323806568950619331516545736617,8458985133772386379662458438478802239352654113134214768368300910523375407358613132347674000359905017546776497,117292286481190465186239730601493258999074299944883,43165533312987667195740537331228597,107670341809546853618302233613796605289538512444531212737060801,8458985133772386379662458438434335362324901814089046149115307523968749130746021750081066924029767021068656631,38095882303778212392782064469513968086282563205931294309833837244395678284230073685641301147633355127226851252208718414192639]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2141166575027892119220278979185103398480378975400602044190073149509470044095061651356229935532528929525246571023534529398840558701165002815461517662338716676985090608407384156894397664997631439644460177682718159567133038043105831825434105392735231653782904038065361288829310394431087662106140182719828757140919220881995334183263912056712124144964194350254483911630747805311336430931127381284089271555050660962372687905182709736040508141468484704716113317300398456683146847832819596749668513656925563580153110485097281132382104352225851822072926549094750419078018574588691824518389552029859858449513791440451305214919168190832787122516483943658373095026194203938041348386074880581814231996656649715760321133916322463222400187246998241608405922811365379240602692360400898361856789038072954745534017179337002344374077422690013251803003174690124084880450786322122424986697841108249706505000957353908886194312275457196750483049541561240719039993600641448108549987197042895938170038091049122148805236059051833635659457069566651603665901081463217725311364935571317377064599900179167428250845240005856964660679433312733561752886151298902002103755818921984084435221451539234130769612731470029984035677218017666420005979390557113860976235427491821351175247923968883519216962263493397132458714868602404371420929652125093375032320346842456539096973969153370300147966300732041490698911679578626107255868327477522180119061790982874694115988341837931163930977809653067448905728933426057684785332044317483616951595586588391402636418262582657956939797786034317914255693275949891136461234364182970617152756263521709658035751004842405004889633454091833638588053518639082905761758139264762281063272216677526197648683591234335028184606382677909944372433999849139886868951018039616162831970433858738126508378062219517027670513401816755684565428286270159220269177441779645850188804868239899415338778929540222025016713290537397497595692531728993407325141047895501024304995409823929134361191057170996031723487538032057820258835390330740134373883842975135409707683374680074197693193947728749056045081661386057264340245332191392761539590710733937219450057061987350219199914165101135554353250472170992660549348413864338011155982320477341289002185287749070899382216868222693015608297222374572894877421455004373786832716428423682574841157308651046528373514357224835665976905195223537648132836427119390535367971648875884432016248217900928158113657518369085776722813132540650090603283678627081361446651239731923057297200306844260514978295073563544037203679160758371058338850305059978756280061095693296871735369943621997933639260137082261072608504640181667220962762388456471442917963259563001116308445944897845332224645827198941192404262786968412097116164417151767248988229826020486156265914275300877719264694647899175692134848342204452403617502320332136644909000177953050607082835621435812478415129219092872402590734129180057124620352403480353903980226275784695652859260905162076773116733686088625174035262962964149532362959898)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1032590958712449509236139946097941328408801490977666766249427187984466446624270224700973898492794265247808,233962301564954213651421284744609407041,50912349760878993144715262086695943540163075678816646716621003320128020558,567673334280918599046491995699142105737359605113983634036429183081052360206386277349935345432448663302929605034353021,42594090240179210680047847661019518,38095882313628713941880684272583728111318466657201229127450202202794140248158482093247949268148852274067130703044490966442449,38095882313628713941880684272850742791572603785331106612611879992111165079400936528670104818107787855527640330283717817901556,69295510699196432730823422971347372930987459691426821983221503504195984571708359154462750528129237542431063384575]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8508284554645630088222276059682085301573359765421245470432493834564999355695006992495144078664947134839295725339201822519487928039857800626270484707191788319195360587887325092204731565715768345616693039675595346727705893006531893942776446333692521267321873078826480689341092957664115196990107731998056063024591989036405286943694271908547745664680031071874621771768576080789246733524374414919116924197948626541976671183175264142615553010344094026212582368597944143716551793658461160144107873274917002285439883004572011272434971529737409921750835258622242156162405892176179730431149267147659561129194565006991997769431370923738115474963495793366178294806947312934565570758158870990897439242167172926509969486205817467361482250866123242095887318150650433933035115949551804938588027723837082906337348625704885647160669239235286532687179407300977501869093704269671763910572759823696251012056439988662215780869080156427002601517441568297397686430566940324522910934189983238774074573231993148803164548458315976867992072272225568167052865126648600147666958886830233382411296352033473835797816757480757017646271945598084158796661004058556786297324037529933756970950755817970622715576879909709430995704656484635597078449285473014928121675717534472453308942284643789243590030942145919146798672984979087336588746894946260694065586855148300616474964950832976886539297083981854619927686727531118261346800823606260620070947257531613807005565833079292560316520048432750808373168123908086720474561686180825897872628959413127266735554187911501730008968180161445881868417252278738987117118032054894661084285104552698383184799544519482752977826273770568212405963585738792981536026878844580962885828128828054922557293047727997254363607598637603921765140206976108157250168880638951776171219741134728788980767420888237172296632601758698019180139703656939597260999779522408591633207640438578780835163223172295078943726244539501079650695445532545506757433046780237080824665577264760946640026310461374641926406825180513166123371929169486851705753798942911163775293747349242413920453866089569569263077155583141780499495632862896649777338757340941080146753761660215183390838802167157861906901945062902613615043112377524170402555585328141375463073634979135961172849809864497652299941818930640662311943697746019641100097864307976211343495401816629574558146288853118734223974373681058154884671050978191048341169529739212452453509961972811628142705265744508014225406040952462396050674411328750681633830246520816202443816981368058395880977177778536341351970182647434253428588035639875501598545606693983321206885847402555647019275823644091944994941428327495966528404564490560443638881279046074797865637621522599590651004091188682510929423723838826132407263853790)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [29856905399157844463046434237227541,60728522873904446574763902671898537551491504846012825586234524014545909247603239097937224330487443175798565085832,21905774902142890748511584419685001,107066489577455947733575308234805715739897082639289666769101450,30831689111159943445793493015241357,40891873363221060705883835736957582,2923790510432951489693832591331900789171133,1032591779732478683942670680086440052614815587487468814071903558270128727732524826766694443691767677166571,1032591779732478683942670680086440052614815587487468814071903558270128727732534730287008726733966870160383]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 12734340944135121499973567123331464125354877619378174013404047889402948305368326599249912736314997033536749815148575564417589291491644523723714896698572778826751738307502658244925338912056526677763340766000872982595760606904485971659380618069198685602526517592595927052811797042616171880302200217173279688342909932307435245019253035328346642475201149842839507027624528754728195988191446112128039700166073165764869755789367517094503334786286529077342948883206427064987732676837356371033700355528665630356014217544417031650017624487207333237353723605165517562237593735820322056823150425151148560459651655859344451317859525384954316965265449882648954995139360265403758213610698864344909791270106837988160841719049606624329189598161721797826942913379836766212986365956566298354235699460366972374558020449143363224499188333127735529545722445169955249257526813982999498980902216005243983469891808976178360299142608153901888767788238037028231587380622508937321607149069486638235437392434912224968503565566212281439163956076676529195962925922705630396274851879741629608318317070791499096776732898338948721410922622160400006749415935650643746876126231629230170180887379786040561241178827231450468326178026992273435232185694199075626206686008775083402170129459200792699642668129992752209372868329308989297423778027968825717803624872238917960601643779957886488435802931449376657233630624140989039971966549563805973614064776350984074762218060460117875656819709277481116125394395942070218446106010300534215828083324254966126755062808156943918013006489672372771081087574916478767239476719004790266536804209799856672707967634331734314411310377245299974519214497964683534201722554694326910352813121942550724160626846275949589939361898916248600090280034817000086400031487894826506117650432551838161740552331443764668208280414920991335898209889076584325455553280630023999277734049575341945860502296848057769870935566119670555832932526388775933218183678947577754106726211974396499996776693837552083621931181274479288122413311783598532884810419436125777929768461621890324011829998266165893785313980669708363527113305639744857313859676988909424193038604374400928791191497334197057817657839912922831928990180167393075439984827288025092837056531855726629260704385029436695081085597995559461509150485251570022433266619510792139199095306373321025388581366418029652547704541214311464217863000540507349408948418967964908372819691005031364980017537773687066092596991065767697586433887957355216880163912811072232854706829486758913991058686372758675580626514538955502730533104868246238440996150318828884499483209680098425502468432686333046466579544108970566947332522043064074194151281665468515708132122913702149580809443723740235702477370528247175756662986322028040195651596135410094031666552720)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [25962742118342052648240021454496770,3169280052597579674625787307012,73348596419527750460421,38182514079275647854125134655664569559019511329063544691955101184910322513007896681051812563275811342732230763526,312791155502564727900530669752987779456613017227941336885522692318152643017224221579954926903124451454276177508803591,312791155502564727900530665678915826787640844691049960066766370215215855685351720307674028194361851927602765142008843,305989424101744008146033748437165759611204647850126903457674681784765247410976146079205511738042188192943014927270565994947519502,74707048326574302147423102990907292730609665023561917457578664299106037597786443547251654646018168994739842556944,446097317110909466358948892,309093609840038372828272577003049094795259546869682650489946170895800624633138735499547751879377082120763225424372768,5538024654730616725785289423342146509179104649805616942484216781386572287142707921150296464734595256142639171987537241122,6780118074549624851230449842979137151347827755,312791155502564727900096748490987103381448971176919544725663177184775326519540248139809456687541963774480221292569647,186104252313355969918919470493068731440,40288013329350044787761,2532094851809355835315132521953956452033077275511256836463112207020428659463410275777443050126245126758503339003448763442,625545331532041966758482671787846820639109899498680685994257030977019675804961797053586280713135996592901362313962553,46359081912425007186061599310314234908098497807841588913710910237803055977279850283889299122649580416022590968455342353130560,63885055898857827507479092893647543800611097417492334866163886196097003384816506241926423863089679036683036763204,30506011848043778176170189234283591,190364379786527528689797573576860951731489330013256,568904195815824820636252320104029170098555898605878606866854551232370990582208092648357590712876504347213917398869066,374358476617905447780981221697821077630639947192819374175514236495582888320821911109191838245056914227277860613143420434150171725,23853926181988661291393373482099792,11330145295695090796410666288185233365271651409,38483127561227945250203367753183440573805999224349066256170028423319494186384051976450901106411711084044388246611,446104105512724192085255252,19982861648664453842582414966661665313443292247,42188184505795003966374198772868184,2836678226773098446245709926353118872806489,4991680133381109779898933355610,36347989616469513300632329734071388,157130338308266154443240226799142852143397593162848,1101580559825538052688241634953925345907136494561404002,289791500822561956476607513468725765219,625544880575147692864200332405882736912510039412169121132305368156166075308042233543917749623920543489426152791057509,22068687843956943137421666868929641,204715715834702797636837746145348461674,47371563053654512608363,2341300877963998888197227455792690379531372,13732465152881297704364014811889153839608921599601142277229,89890825980938897882577792926749163330785217094769,388068877769407265973052534,164843095365997562055793276340720116856,204721557802541106541533055160083588218,115709617275,1287211732179677796200997457330072331385400454232155260,1005714021806315858709450638731119997071338454202701676638884373997638182605169265015847713471704495924352,28640545140307069604022170619487363,353584464723875827563219733036420637831,233962301564946960096539601562290136200,610769128251499763159595667923897165677307939697266898676635567268617049036840097819346030934611390705044551312188553,2703769857682865580741826782347,16458891953818143569227199245740157480716051597,285800814840509416315214717268281205902,76360514103032465911064820484504721114827340181982155750468484779562323949921192631984131446981701158762333709455,610769128251499764526727564568790799477353694782493968070484732496195858322760733711640671827557104594711539542500498,2703893177414832305747809313941,5476950207681667727348360914070,330047521977629370054976663,45516044848801503605796160755836056,25963197755236404044468907309573273,2009142084206316353665429595411869469877402,74556741632635390762580221789385543211832328371906008082122886072642111085201987466716205442422647512909595387035,29856974723800044570442618154558620,34888131550802225155689387042219165,5538024653227567818558397781775685368004655822547053877576679747245543865446747881229320934405492134232897091111659611294,23773307682602680281098817367513705334549095583,14317906064598445457302235729657074926240244896,85080409446551664247694254936213202081,13143352271673199904577909376684137784065071216341958272162,124242269616291875014793289422801062073592977826979,2351395859370721287521168047434558022984993898739001624714548308364064692224957271651820891032149435321545830406900307486636213642404,87588520700018228645897998331171190035591585080974305145955493,371185247731116927129183045797360699957502298067936422,107668061426243183287501905992086193476790557920085883714905263,1125543340671128423985212530465956086749541596939691186,1000036316531148353163820724809553068122437553380024180355452947449621779447056649633925397127842720667119859836358198671939507460096183182140596,25962742186043669632255315518956728,191832214977065573252540195092024044698482881176763,348930787247542048227791371861170955452,14467462408212801970940777502135403472540979353456200005990391398598288575,102317425452138002376975518778592140233540389446848,426761587546799704031470787,35420883234627208651973,552923134100551090944727156305938909700896539495596404869066202031019780720760074718983527329756720319868237602989257,980554908393378670689491461324,13470597561009150869015588264451101484585690317,1078526229299912605267593907939492153674165863103537593969649366705366,35374384431847737260811980162901207,9220546881463655332781119686985961087558677040352052683995,1644360053834075383029894745736218262578397,30587775312967424449863800934933728,233962301564917944548541147568424264929,877157786054998457443349579475537218708819046928726010706394424547,11539962343645349041589140597064710450026667023841357924551082700562272126805103147833701568813131353783315317524150119687996696453817575,189999762744103641826122243552342881194195961357545,74707048326574301346415737331232703451423240665363955874487887205420374024472138821607627579622851808611283346666,348932491227475346269392866984326145260,356903477726250795826221663826439415021,50420795537760240583933042384109827473622100230594404563625198,312791155594304672540133526143348662599724322322912559633497615164719409260828635351213420517162594052007792604194031,203392248152229987231941278001677837554,3169277634155644630605316531443,40891873368057206742228918483985652,233962301535226727747025482535372629238,610768827601353191620233250532485215535839519495314961467729709023752817674598839328986935406323971476630740723148023,233962301564954213651403263748223280376,4912451969686253803995791795449,40242836260739172444785331632645371,824322313232179982837407617887274221880606901335722934850006033346742557948879346952871002481645085369623,2015865205591647052364411136091317628068429446899275917414993097274631425255122215,4660951425692827956435436601987858558026912307102607348378875318357925220740265670209741070743356825218950614,1676351158447707014733127633763733895507530537201903064,447606166437992490392351740450328299844841674001001433064397710811,20991079307323284976888782020480323229048232327603206258042139978333925125085383937403900725003657814313515823181213529646574,1377628530060572513992218634335359440037362,994730134147887264145767050307093739825319174049694157783227883111724995641090897803582020434074099242416601485948414693767424766505147843219603369178558572345364773745459664829136628165369767423]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3813580355713346806169324441807169417544558109238418342181916560952416837931810092951800214485096669994392056337200374881463027773093710572880189881584445301238470978335594311832724433050818918078691671753401251007784525159076163986002039869991980267988232331152763038482020360111689290293826390905888742796718294147458607772058592882683795170444397252476234052542980522226414235642235195892132874613396076454506402613198371880935269613513453399383322531478146878386055741660559758795911118019252736154697493713594698849900351160636181226824959531254218220082176648591267613367283507896963105648447538360515632002017217073185120067720182646106249606053182490740302180687852950702603494125610693073666745370514181739228566578545671111183362824404767009407759746437950657347322346427300094776403636492995992864889796171257348957024123575226762299744114741657843395560873399918586958665599102763854408610965166698268160863978328446194115487027490121658682219698526837236358769974691747227525390867148496681206298068984059601907613507735535684507353310483874159121053880447113854303452769057277366847486246587094528805708935059949365028310291163842495238284515881468383880287126866057515485006841261069692293625936904089170382561368735765699338934002056832380670614859198375448142618806132641544334993913697015587987980346447496427517732149804398114057207771470568311157330530159354942247340920038445682947458415950086530410377053347737110171101435239961481273201222564212828184473700853941514945390338037386881817978153477147727530121952059118967996797563431701256210434870587351463464559680809110878817212599332025180924526471898312238122950992458911089850812718858675931477865715686175523835996235395057666512811161694902527677912306040107151638590883920410968445245883402843516650810337609429282007164726640218556789866752649115599304818755399748433597320525830187962343584727350584838799781385318741409722273327092545798899070252606971703803746482754527090921165988612221256098904400857764386407083629270854132819562690511233631638043821024406855431974901212895907360079588285977933593750878248799877251443455891049076680988824720482458857462909025759770144335564910889969706060221393766144961988034562443380423416418227742298295259512588674462801010674483464253074161242015116363952978684031355033034130792631260811363137688513910468001535643541161348501963967116790410550923910433670172389780037160295582990719872857334613198116051076729819151295538540506828492996481550111202310368088875330167105784935896612899082463130125155135206035790470099583967479518371231359392308110955714835843914496769070195319481597934793526090287472975412735977369661409965654678620225212729885964564726981400646858710344371438067916425937812541305973255882828517076742479030146004399834182865258520029835155338678417595245471296169835185379742420324870343269197324569671872265401775416104637702374250525326266495152323812339029510975590641839094637123729950589446491844512963058613662873855508621810434979018940865288512222341366953920256920561619916293089085588437519547082478274412375730976456809867104594319013754154557574169384284063812108052162261763318991502608104668505687853984062906080667408278510024079341476437148197273255327626012680504875026637815516009360681342995632494081872521993714269918695786745865755057862680258904354754477)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38182514108393149854855706544609924460067995060941384192653121801928446876992951867188906428336982590876599559780,16950243382032016258489582540312572082906769000,371650543231652820561327202035370061904212296988854182669399981352161425977838167546759110145624972580767254489492448947877291626,36348613611995264138558119378986604,233962301564954213651403263748224853618,2015838965483252979420170494325955854148586923985504904908794974160318153950865013,1137509385371621685994350505732845928905020795051779704,380176407275727795746611374063621244163412610817042041,356243407552692432836389369606797600379,26611719848063515574542745813034622,200728275761249002707384825279825782400,233962301564917944548541147577282635393,25962752060549764190503218990458499,28559851264043978941098753941579398,233962301555048275485426931488470640264,233962301555014424086594065402703128201,21371373725824522494926580266962631133649178872356023410763487682337571782849751787161,244591987850332830451106925424691029658,25962742157029449979516414812235419,1512268898300094408515874069761976054844969776613862272548116995829481813302404886926404503899781953315049217645430323837671344332923820585363109,3248636355788757190252779808422,186104252075673900227801761947293623982,171944240902130336779106217159072142937569495606707254233569569762015498229849514885365744588002790072416790570845930665127631354033491519152,40891804034950016707948960175269553,5877887147436780146905519671133265053197742459503358650435893324949220,921570136329438242433468261916099306944085352131808833627187750631,281811183622982011441178835392545433320,244591987919674398055266631612733236970,289786876145964189709578563828674340587,4624255447836986812249165901489245997312977745750391402575151027002891566835361141834131520273614910188005190,16414992837470811285772379234982570520812627783,233962301564917945434038917296322029385,353584464723875827563219691251489122122,29856964820279139865489271227328331,5877887139399834095167569058277644270212371261613808637725921553688397,233962301555033768375591555938642798415,26611640619901001400292555427686225,40988002177086803151035206805048981594780138828038863863744580243855568877975314383405466360349019834351983943261302328239960,281816538654496022417107622021683226457,107068867971633122527343318207066830716197906067531992282539866,281816538773337057115110561200664225627,22068687892321207279888501615798109,29856964820278696837386727805331317,414717571619064435402129928043851010012976922280660587657535498104,564484307597288429229634509459136474281369353729295825501623642321859419475039124211932572583088963561419,2608810269265688781118967317744457423132746733817864549264316566679858344934614993,564484307597288429229634509459136474281369353729295825509296615191606186237656236126948067375536421316565,4624255449204118806673278611961587098389922531049989188804677377516377632441533147879449682895083293911394300,2015838971115644185259277605729490423604657967065467756703106499404553946654681087]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1413034049626502554249590000740460287134884208783328974796587604976611544447074983043229854899555303851292405933395453336412807799363501225853854561493529625627307389641821925208557486859169154297256196361016002995375571939455882685781764116159405577975546586728147527074098495179649628113252819728877156288917806107411756637674976591910873393592431332681001854839610664978649441426583399624477533933932069650043985343271575890629951421140229655322347549899212422403053565851245963266234530321666070613734058556993546170090403433264877156773394237156282290370532778911058160557902036356986656087644969951088874448342586383829551319202844116226842839344578843960883448347976158252563436286939325491388739274898295523574732005586507573731714475762067802740010589702957396375120795090959398357874037121774487895522628908590359107409353906219838771142732409388558799738814748916153537359156618572246534134443595350376860305884016899918744150327722540829068149535570013409050803853608904207169872764675225518721905907158085080138104007920307115784209150450324419263024790996243770077084861275846994387596447783000590706690061578250909713588725920898425381427856380230271517725399768193920945739721339747558957539983188715766976746329039339469011290240942416571848037749027114606364008094188563267451385693089757330318991131983382052933858566083302589524540761668948897750422497322946555148628668822381640917141835166252798982767381193596467059781038292200641557048584948298556677438513783520313055564177199402317786159025188827451734049706068894733883405004247490913475239459343193747365521267696009603604781237135747520230935938947964346485567601816779379825101521051132565956491207681632606502201913572583420864185430459493287446704260857772143714095746381221561681664575491381357865808096662177804495042695113233416485285709572262034922530346651745014811467686597561912145344881290837180162290035713228050955875304144534300627118609207339240651644742562516390047681968265196616600093925109423867503277922391250627321343014934242601608162705245464810791512323438917754649233312985067700230704320148866533564310113981689733756359998392135473716510730285638687066185212614878265442306958596614202836289724390131378317471743122113957067071761172456618237760523263360505089671804724853449074783779272799873557141223987667954478595112593475095346367213725915130335481186964134411097886720138824424918300234582843461743559650514550609021944786416611358503905159698258784115211404951769562112998633797443393018595685217178270454080702061322902067218508862659615175802552769297688585906056634614146931040036045485028751870743935556081208537059766869454405194456644810644208841906672598713150538491102147318387038413568641008709375364756429982093082318438924165007186329115021056870755610005937915819837436911985913106394299764705839569367294151180196919076065480374460712926459527376647481021567566404383259258479874355341638217104850543136816410705143942194895448590165406868253599991684)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [568964071288992016604299034883215307638293631267538640046421160312074765038400890750149183112850100561948,1486422505706690100470352123051400514086942,30830530399281401442425111318013983,3044561250153699906038392439091670598848974100929786436774769406790832604056538758696705606980395263934800552234583360909940594157600,28559851380100857624096555494549537,282480259840117746647797676485285160994,180786690887019920381739585985157638179,40242766921589124326005875112585253,3248500954916242623680628402215,204715715884220399208252957143729350697,233962301555048275485372872900047579178,13470597561009150869015588264451108081655457835,2750710387501260105589210554857713978390403542118635831508846838389032672578252160365582614301202086298030419597150214199227415898157,38633489352893529549342421272061348599849955954491177552077622146657056781545206788295621031761520037898693486638,2674044787859239593324167931951,36030112684215628106932715520709502197775652596639927794204265940465076585346552821393838598515707960361225797693799814768688,204715716399240931513455381263373740082,32359594575104810892237610817837604829026347796100426760298556798824499276823333546039,233962301564954213651331188545892689976,40891873368057206489989955955894329,354246563187936337726579473214343555131,34401432941222511394496344577288253,2341300879343272075559443289185064362354750,40242806545342526425341584798558299,4437082995780556760637808617599,25962603507745049890820435007547521,373697585963564131911777863617172026377786581220810627009785736918238021324342615230085242024250007371100749579651927924696787076,4660951425692827997183616584337405915418821749634866909711197431547809701023856073672139272362554126416062597,3833339954091339487946075398397639721900835580067467056630283557344276175074245977042392478147721245750042088478345373830,625545030881890908347464339766325390909035169271751031473044794375997131377391522260428330726608472452284654043637895,315254232085235109345185224538802611154602168575135044523365752843771489269656806598426815387260759355698308561610957,40242806535669791144319127806847202,15700944276184561211423935978098666178798725393,4660951425692827956434939035814079388365722785576882984235617524114166606712280103384049080246494169900624181,4660951429520950776456411590869167700388470019799045769033789624948375968435829505942035296917760288994994488,46605690972278709736462448504820887586658679528402108312725889,4716002118272668671909498510135111023640575230374709731003139112839275439717931365261040481941760932267010480,2532112091390016016455793172825537832711311553181190321951540075613405744458049389792246663549442785918389904251461675455,4660951425692827956434939035814079388365722785576882984193712617570357084214715214163137390027707519728724445,4660951425692828078662071091184706385827477366876979442498404842700185798515878639440361562044908707516623331,312791456391248596158797947690895449879930314024677487585050101129950230203426040758473089586743134515660657539525119]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 53740434432946213848524178421437958150875866306362595870872596392639098275871836502771954719738033950838199444853753434394841179585371048007959761345622701851641689499378046432692621973247032587017334258427905629938750851982164240269180537819973973948034362964141284940350477575576732226219270715064055977223348082814635972351083939134138543940814879599937887800516555455766028924585610114686972018713239689123479989791813695019961811829855784937627714349636588457370623322106674069364603137301435830561801263530086249485875471243961600120177635382990813576300128628542640487088005157969600449448614094008408260417106615718758719551810859478920175471781549281118552729559985757705860666264877489347840874815712125012100842747995241399192328114486148669031655868658878769166997030194884855387866344765185194540490236994099215099638078245857597435502333480609472328003982554011658734896222376053262916624358404466999979275168252984239576165725888141901207183701268509934083952060188750585142665453077638576415108612122281183496285928239481079175814710051986515653295841213195159188587664423570016833128231748341834414430311231207008945026510919389345171412880015233956316940193308724593894707921650114146433127791337440315333337496845777299252569798520665461467595519562365052731190772473698494451095114313136994426235124402302592774075144813371610699216240143019639473377724835287839314773443611408279680761171939633536663405966684155677840270923968437992626991763131954848762471178503325722679010528826232785461629614420388695764940428499037691908979931671761546593957988338375273636573397820710886306827175016930899981590404492444269997336144229252177842136469896200568684017081052000760088595496792453166204576003385469033831885608948269778050582546650095762169625194700277491397059401779712569223754010227193190734034401802176822428520273214164348442276427796091770716152229562796425997538981999785049343227468177280315644322590957125607819428497278149954455636968147487146725528254973268159619814390182555883500881218416644527675017525265900569540163295145088272016203377728319502065739787222855427210864711171628251824147926517668647608108987639775715661489136292199367001166684354017469793183103929325648749068886418132492654112296980731885057554008677121392499980288035172428714398677104258528032257699423190556754961325817075643985572692371991848131933986733383185684578137701921947871690457314567838740313996377695749808761038710865800595892066583592667543992765279005977994807960992381479654660689175881390848718057597921853156222539060824524909354089907720006932397056367183155333852710900724284375471863589812384129864569090583935264175933394742121244645324139630087416150584045312569526296749107032400266556422252354795581944054703474255730798975826946967292749941127662416970484824161079347819335863996035297076200886441519307876708979679692017068514773964061534756532070825867574431573153100912976226890035649197)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [40988032450143244389601782773312845952288435737340318924484696995299955495893066318712499460407398607437408619013175727204906,25962752060549764136460023461882411,2923872924840597328651607569360796778834476,233962301535207383162880075824964315693,3169263123504034410500541164078,29856964820279730161299629932980783,38633489352895716800067204283985721102077073575856530721508515359093482552151616741294820407684743551075716540976,69453588510942875689788744387240400737013262295378483008582725820675118401300257362342497160060316283,289791906470754029510015992413751487101,289791906470760074139114065559625017982,180786691213895334169277583313072433855,134831242885678234066250264449675252565867868826339,5124467356060794505784291662953430843151810513092575076392834392341717010231396605024351480678553706315528760317127535332,5124467356060794467707810459684339549257211605942388191463730028359771256197003704431779201148878609628149840436759997157,8238815992433418513743719405319116564704099053737189537064080685482626063513195863217314265950312493224143590,568963797415404254620109407796525919711033437052018164129348813664833612083165425813643659856180016163559,44047383257641706609616030703458890038850856047084413294121692162461940752590859886971972290559147538008994713057265233013483,1408686130622419101944590563166094823899303508166862930088654126301420076421368190579883518848141256066182436364981258679901078268658,41979616403328617196265071716110793026398479136076970511739013512747419301475613443251208270971070766133313438577943482837747,298446573185264416134926347377084672757,38182514128555773948878140449269829426853386421225477851016129178182303645031863952936467733622574930786301094646,69453588543536945769968379848838072679838248714683062109836299099107178309354559225216538020625361655,8238815992433518654454201327289461115601292484860675308403435366472860513815030169313566670295392862550993662,285800814840509416315214717269086513919,8238815992433418513743719830307592179018238280681768756587109784888165303272776289265027004599910536994466752,4660951425692828111269567016742461625863509474515567628755838424459376081866292372962927887037710473699109825,8238815992433418513743719648182383532856137881982214991882212287162524142134696171907613591577633799006170065,4529336991393704444675766766349168784969334160064273371036379895403622929754694863459212198031570511501861431441918897119,37104328633497226810846594202713369204364393823107872091252637134233046158990731268254775581507470493877342121316419761187831,2490029344076671238426257815213079924917478311517325537098386650594199535906812053332688003496668133053041372147908594232898139302911]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 52306517981492122522984752938780752773911365560419800327833057628152130382475577579542660770285323398679655737590851268622696505502117923494727600670214164158732359368400231677871713408679905475453480510519145260826850058929068322286759090715601295826892089949471531052798892748773688235521977459996421031906531800876562825810222197201707064628309445985119839871765719949226389803683900047200731069333025545334587854897845442453722653525249409767661368794480628312178036724125078131236773637719355072762366442055931319021029411199091472896227188021739148072792838448974583740493366681800637586393637557501500315004123251423785129481236971415369637449324730129628385245872280866123739639816509651356613757431218338587977897227655305788845876413034604415453524338302332238489673054365404922869864421797180745535312186379626139051046588415920788975986800529267438318459214108841635730601890739753364122757087981778425145726407061136106752439855734754510995181715297513186736395799937946742311792483499772934379456441610605090153319084882757215517627699875743663597371199817066767352162522348289836385395555687081952653948252206448799085386064513427785937343819639158854638194500844466281394532646112564459020974775319738510671919348311984609992064047349006202765621350281972681554570190410790343584179467569499240599924560464422240566835642883161925508354395095858713376432431057711069715922195675757902996418212374190036604412290267515630858778875401814888899223499175541222216458079951260599258741887780011166816357851062355493806783172826006296095062558320771076349123327803599305957850067503009978745373113912878534172332824626163781489823210992792227144540752214534223656077601133928698137818583858585193822898876430950490177349193127690553106264637337980214151513987666054546536782404831289422360555138753086482590066160176325500137746989894736074725388514224809602655759419726297095880735968332908086658180172054508819869392009762458403405989869894481327640671201009589754880533248486377584591734373872008817716107951424802004787093577208391152688108181786088014108351424256772838702389925075904111173153320978607210790116127238250500410926110724233821477352060267337288371146562856723014659085576315878229321041711104347956589671406132198697850456340735844014844403214739838304635939210726341608842121054417839855210359584251858682548841824436150950261845238264164469956736936129195571368689711957628473089288496331202578052944541668660682118219355176929363821194058162418021736140634800494638170985714411891142353768753038614295277180955780859286587778619705662933173791620142415176019739409279418497899496796391148580079109916849996213111664446986644308861294554537752645449255995322823428591843040287175535250491507873352892495153730522709060118651114641208616197611363229912365150131910528769325012606575053016683020044917463644893753177662253137603118055672656096043208344555308433054919029873426906053910641)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8238815992433418513743719405319116564704099053737189561589998573046629837405546998066732531664688459722894429,568963797081644037650749394020273362837612644723740574711216233748827951241294620880038204033453885860958,334955235183432348950990955871802106281527275800015742498547880117398599451463592605515419925441806993913241556593759,4991221952191477253302797017571361456536163029074903465827704530739676671436700369930219127320933212916657248,2743953286622677802606517910501802854658271443353728962548104233921729326706389766961259651310355156127975690292661693537,2743953286622677802606517910501802854658271443353728962548104233921729326706389766961259651260835135671831524316574493794,2743953286622677802606517910501802854658271443353728962548104233921729326706389766961259651310355156127975694691781946467,40888090232352581659056513167944593051944247534181609192060555515819431292409449430468355091013084895607668190308,334955235183432348950990955871802106281527275800015742501360315990872572618139580170699927375887243612136874805668965,334955235183432348950990955871802106281527275800015742498547880111411557860196964663141910773619894125029838647569510,2743953286622677802606517910501802854658271443353728962548104233921729326706389766961259651310355156127975690292393258087,3722383904491545510405831034268569072666011528917926934206596255735959089736208626089803985578115590123742030876584815720,23417018429817574859929215950000493104684182633,5003418234507666400272852393194455761081559915532087873992258330548775497799141163791224726895353759135116770339075501162,26444982704896566635879218839221343395990845590014602610830400849705002322108504450562962784132182520602718248476771048598636,3479275619725248328994404160306048305324993645,204621648563708544540424405741253886809805369191534,107074924672382841248675162690233555042119705486791691966164080,12357666999155939558440449324659243178835802435192076321467522363155243369200923562998453900459642829111901722556985426766614954357402737,171944240902132368617369249830610113007887929231657315496882414929410774020524325272998571576902030395287992760931278101118215642774371413106,1073202298179179414994286791902268526121201634434632930673123369445537758538852668970735387956093467015398351127483805719820640707642692032638068,5568287859467852389114670969107112580016092919582086321064885210915414679146695111896364637715777414654821165975356943479,112496354532402129203304231190930091179697918961329848215579768,101234008057085456862744160867608520121022893549093489225461943208014231535007275480925823199534018216465619101690995786643444979856209718393,774433390253065493408986428532300734039345633615067447465339777578925753532731728336710590039924206158609414986908929612711918355239421975047290,131006139914450612181919774402132388442529496390946402670059005059269745915383997281793987941150858936130858057357967441013615728357036633211,41216391921714895419078755432705155,4991683760158784831758849027209,281816538773349146078086672142931602570,36429713539848189993225188093340813,36429673882246341224712476596776079,5124467356060794516983015373870967912870105866445235862795086069489014808296760803172870880472197030010436360069527481488,67492362262025636544167208583340280925052497329509046581651483136566944031689594584066196673085190468825373584531,29171657008014243623340737216662575763623157078967095006518542097532145077856491611882202068757857307350873771553697795517698,36429594680680194973882335245053253,67492380610014564464629295559306544175649821770267873937450221053002866337644859542512601732709622343069694274919,8238815992433418513748693366287815012870662100299087168490119769486334323962522607068128512474893158120009065,8238815992433418513748693244796898691601892501862790729693011844121779941585261046391372012592312608738094474,552912462378141488580402757731415269406788994516685759001785319143612744312829697028725878338920163215364998796783028,552900287533392389028949378664001513483639078978352218271575572547216321341243502898554962523312536574408481245867509,4144224480566757625611933240733174358847465097563513131104218499821245808887149580844631482465358966885311589012976768116606372313516850100134891878267550802562159988551167]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 943917880761742124936348134491606265153829992215441075313752051211146895741704601375732971331590383288217204668275699820770072840160655024635212732960347494142342824607253342398307151372334815616784515275702830430623080648306719390427357213370665724006520476051673441405302143291697983404140390360336860136701789815027431329582442932710483157925700924769849692838334984480392922241965776089740694917150561736155833928077554341982673289756100726234529596527102238046975969025846131544260850810166236031963868603267015692289860968551189436758369526615883006405641391199293134981949248008424386721248394466072364019035875633608768453698588629479542484698448590311656789107619559378814464778033309854119544227832899607180847940778208489266008781405514548728419962812166823975511631452930053899805122256734477924119132065670551380649917195857968574265133605459634351818301135857473041073920912013168080247856081960664130254701927269528772197400103736419087380991738796030965779223857807557948851053277009897580051406493651514313609864287603900564481477204546600479706370746550673261139850390977594176850676618116792065719081095046259729603338851849935955818075205396197735948194635178456504729338721002020876579483570481126577631388783740166145754393392761633630159032371348711872320801043650138851742625474359353047309398510988746893033033534069202626161029659614233900536252215259586251158162378733858512223531627634855547164569086846725121757488815353727615940448943932659334326119539333749224904802071701692886304591784019142251999745458963411463331439814534668346723052834004143517382687389220418175898918017764012296922251917413101645822300039856204727598465778013285937370993606599355046646960390523897136094801868301787972062845860846689280393703307191786266618072071815734870687554974592333768794810882974109909855509088955725288506436483147650529969751991656473547378723981620712778132934070892433297146286245831314522654230831099833879817578050252668855426519096051944090795145001153701359262725650070354818386552570770656008862597714325570721326886478137027486570346375771195188053024600608411759643171509614468898876766635888987338587375536076903139648070320598195661019026268578045659165536440592664521762271428642746554017635758734903891944335736014320599696036354554670542123523908965867656360973490134377989064569132400766607932063167479895210260899837088544425134395926329114008358580773150423510944462203101935863184290748610361926048905677470332193742986506771582507630470330089681334875160003240410185291698868564405711994746455917039324076986163163364335252552177190207419674460561810596044601946286612588635753012371306657200266269104392864845358621511517512896314674833920359440043992731629652084412699579658318582551099548607811399939648098708817446182821236510352476697394587193070945041816664950029452421553633709678338279844412696278932286416956045604385412397601600734889178229505326102885125619329354449192021393488)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1005714842826345033416588530858996422314684143293797696495728003634456566608407324983029943065780613656438,1287211731689061386546633809990270787535718814485589879,55467842586212538337794408712812797317892484797804458949068132873415337350013978711059404018769293515480937639804,29171657008014243623340737216662575763623157078967095006518542097532145077856491611882202068757857307350873771573489004818312,656357158089305558943987350217385441643757463203138311119700851477115463504059015020391615302318420388934452584230800,8239071324155046812598429484473089866076010943648710442872750430994744553116901963876389454462991083992362969,67492380610014564464710776500429573525053441202796356784087187817549432701978492260839995555565764316234684411896,2211953702561364748072013378871086745450065581228223294529246085112855349313537508706209911442805991753601094758101377056171768337475865426767321988353422453800849030777607807853244415]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 378684175636845201474536434335266259629828026534852740165388551392215186578530346343285183990268906608759134713840732136832856408608474746006506452011132274553907923598520196389449295130384989110734799927793611049592195609346280226382167039025389956421503828153182094903140669273388824404601382570004297589851941701050437319031302798241957973302949563939924254146358669592699849161944624842537248962341849596810083637178551845086325335427369593232334047036595215428853385518215549747039884779113763282489206238881041663614096938852123966417778327859682379759124187713623975862712596650989801921465496056691810962985201117191451471031721983272621023134468799518546953554389584029739565964552373559055827505983853765945294800969747174576864257861379674366717675066069998998269503159421023924487731751316846233720815824570203097471056002387210175779169894213965777852395993590197520996566789465062541456070105605853488294078443467258572992823837640754002990793158797310822981958088303263067507588658313366288927062724847268833144574962051124437398324262959556599718274704502554436384096859674224073576089038005921880538602680580151086509704575665588566331606783470693673558166938863065898226252176081385108527536208316056703298000980664941230278919134373769657108939183840508516170401613092231303865712480210294956625956992683314161922060240403432815627375142798254174607979566592121394990212545836548965145328322293455130222364992340151356586915905430746940329410407699486402446613179735707549223426112381805859681555929509447785578771107204737751249229147026247858074390393255144960414952753004408577651783658710292318211319223285317128448262244209832988236061768876963526728459468270374715152640254118544827037803012439816265672812461240036788794499755044314858061846158312397015908590760008648253893445241733130482834036751449919731990691827524502646124901496906106888039276036455451788817703747814786875059929489959670020829933898513340963267667121564896949524920894940511459711987808788027080358168429995907292217259136110183113175305663648675428019602220079613399070103008772818537461241981184780486878463306641465106506649851558177563246852056152628304029877753804604493309375670437240986970426198799537877819750723632568911645529847242889169449769774014142387781842178522043382866962405824145523259604028198186069415674551619452711020031863647832149428080898934185814822971440444443097902150134444351612131500630262913092478307659424981349933219906732436842606204796137372266332825212009819774804275613946876695680444043762168396653343570376845741091425974988841608318867032924660297754290271445661809556138161146906426998496211421006276992458850115425952901633141073844286977025245704566325795400477813484928393533713865375446127346868)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [38182514128555773948878155369088338526216759149625388624817802123531977992904145886934012804016166824612892618782,5124467356060794516983015373842451895939021915934796467001061878514964684731342109843310836579358433219916226675163115597,38633489352895717267326606024563137245891589291426204611262481549113946313350025949484795397942851277370414968911,45615424231674233048614062922359731892256967297629704381317886642582188541476424312325038191348298341600723801369889084649611,5003421929948979708330427592691981790522426709435264136739531839925625976707304908963782804187931051615413950612991225996,2582562669242246015755757593106571585266635119895614410242156490991163874216727622463167042957294217641614160766647251115,315254232085235109345185244914633780165843907204196987159893077805233481956714403169660379808506292284143583935705260,4337688096331189506797021919448348805163742484589629274489125089814509135167449475977807173335103554685071616019125088429,38483182627592176433738434211704130961394982184638751485575049645793316110555439433488755032982592281800662429870,38483182627592176433738433217057613677659430744455212540675126108724398860185892946584210094951339218092129628335,38483182627592176433738430730320014822962111900611505437394455674778494446006547024186087353545172637599926431920,522115065284854443106262973440528334844096645209811267286138548206650466777930401103683082992682385932322425236730033,315254232085235109345185240840561827504282428378493846848245298742852720727451180915980477198268978133976611865866418,2562387610757402067555719516641380756101113097699122028791741866084231123108385921714914585529921416816792708223567245491,38483182627592176433738430730319999997955192883998422272136390676360624215368669841700630141077426720983820120244,35038548908552418394140950752470323973657016749129351257214584038982130028500812866041758520365855620455265369819912024993973,315254232085284384550766817493768762647364846039427965260150355558058210324594579504513955180131276185647568272863414,312791456391266514116735370125077839783093916168494242554366701396989650136501295301628884667329387324903853620572343,38182550829012025649015548110910633473898850712741696684312767115159576503057157870051939510757896895318829674681,38182514079275646952903741632650989067707078266040029442693591557324201041767852557565884619588561297980644241594,38182514079275646952924112987060806748143047033688619517945786442173161998969648842987382218905188690109229281467,315254232085284384550766817494763712721484379283411952979235282737536494323132108985003047517808899895518720713404604,87771913553172130671951753028180890341526515853835190330310679215722395723539180142166017802409980170,27188489104109731033965072762364346314653633574705683723019797049628182395861271170939057961789765882502012486126297786986798,186104252313359596696378314380592460093,373681555326057764698109640489188057529134490385132400983206779694279166310167727107898375403366497809513380164141437638446002501,5003421929948979708330427592696055862475095681607801028116350596247728913494636781465055085086639814214940624025358020934,41649088418933492823397158350245163661344279884393855458363821879808057225773528116454025626565896166933117404959459504140615,38182514128550852534496690132628896173254177368599607500211777090136578354548270403061548488641875895409398886734,397747367876048603838525850,405140058720760015047862996050182918371825561375532319375830777743711291356943000336730804903151907927811557400097186,26694136973138362909997292354875813,6037057321082949862602305185306895228437190112261240850904918519962022232611127469747972544468992727300813222,69453588510942875689788744387240400737013262295378483008582742155558202268351278644793230892019593639,736945473765008528149088299051405407902758381852495075465104996942908200736674251288556517543247578509740,736945473765008528149088299051405407902758381852495075473143345254656129924914381678390035221337075724739,6037057321083417122004046369881178420653943010236903749547951164740359324361665694249003394322970095028122093,6037057321082949862602305185306895228437190112261240850904918519962022232611127390513763482609154128686985718,7373409513461040163454420261123520467859732956751170282783842127964175370913691109175307041255690037061069791551372897321418626397732617972887924515574711955967]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 59364215581729290729136075783560244478956585893821516007657756029712730199299737743745489836286708434307857678692387676942821042865160527948552178040521235355121142577916000549060561359560692024190113246516045326412227244398848137086221084259011731677979387186112868217953592678521001483794402080227062654103321210321337884329933515946680994069180450011990372176959508867114729549839663680209291280586421386264298696047236825045711314476529757468108813357306245043881823775401713396527099799725708099653691467943676644147722464417192057087154451795550192850037330025499098110152404047634658304657923804842984022578938934020256543060232477286579448065872605261430878447813677130771360430555629952661992348291019201572661996714529480574829242137682742042807893615047501025924460631853484659537295047870333747744984699285708272967232030303157075715021964652101645411911789978591403173507499884425209393694170597975974318701203626397395579391369322358477613781086051359280640848426538474112216941776953357544393418215981969593313072404408853239679488644763250548347893176625078600469641832847343920962093582913296588419192517261257575133950488603944665565394961050693811662559513699024982234564863226846749920755347762485803301361763008065114067035212973167585328659839780345560467195219728486657739470934631303378232488267916224194849414969020642495711667293626533117247714864759419273392441714571726267466824088325305290509704807958698045540150889048713676350680740193804685505395959140235111184146653362153939413905289146811975390661172049432753771102675962610922220908974066430582739120908328753411173113244634365996486656054160703153857367271636726383293555157181262212170330233658266338017796376273010849345489596162515831095933111093331088271058028477421032347535793915247096393890308825536334965804777178721712364173368155336187711274911749769204756676031900806143275532084324154560771049780543063366075779777442912421505240722499779361137469711271773671593088366661252210387245204233084500792198758880921410657923421566478900485350879813022569776890679109094632819964033348520925029327263368465272642815018437513850402645820576028243118953499793100787174244046792240516999104263373484224746836830835650658793595843454337752254319677626663638193479786455483001913443307782668725072876003968080412834872114628050018902611693824078719889829309559731351425283266004149133695488540850003331419888194034130332102617266566416027007782905959015198571621387567116560608803471525868798628372980384322126080474468482429057697303725700982868663833398301809188343598481660948793937130150679320120817570829466311501427770755753570769476159022234194536850504692406132326788173538321395680252961340812402712564240662348976808597672616973386952761287000928204033855793689589684018210740013731123151865821174690577298250598429734223528216593390461439575019125277268043887770688349678782896175840496605653634999448707517165054670014968242505464340466187806900)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4660951425692827980884344712826252741310257016404591519788915880165108168871369616737454308592267451370156720,38182514119591873565866954729938203368404046378824089539313114520471640068530703617415279321709492863189188194993,697767858859940210727222481934636820011603741225448499563713540788,2562385144524194587474249716553631194800443169091273248466226759504450487358357727115513641802938465978740562309928825528,38182514128555774482887142035729466549142860075348603159489482628074824867993256530288816361729351488457645601465,38182514119592420478717357583191315300125374066008189523215744613709495699963876562217425200252617931345826525882,38182514119596248167485727854058967179022829903397557569719807735473240798525093979966024108118259079405616870075,312791155337426097103790248602738182959038472678980173756592535277043402618832683806735090465709855330872968058352316,312791155337426097103790248602738182959038472678980173756592535277043402618832683806572831188880641967481390048064189,4660951425692828111254646712536485575705394400317561989261097745281520086414011674267775218065218842761736894,568963797081644055554993018456852956670999222142275073198479068756365956815927582906822508832188212032191,38182514128555774015639977928030386025231861850759078090147868362557031442077904819178251347214231170934689084096,5124464892984358612595035245249102462234796081919691197456662343309622528456705877301740046062993615130990748620923450051,610769278558242982471015772315574460158846876922684593020819985511021430572537341902863805251313347629264059070788292,38182514079275646619115020581388938349492001059445825406514893763136365233894923619422957138837417119960038224581,2562385144524194587474249716553631194800443169091273248502428261965912716863755711191843889592805320005165439385256178374,5366550819054694338975810819567361789524378889195909092802948162886596815790597527686326894034563076031058893873080283847,661253098997324129927676756701116408104843866633557722717494684865321441280391903161747281337841581228369452627768008,656327848222774820026141876688598456379208899224749541884001148189790726058954751835320498055980966773268624128979657,636626845124577580420002356638526649476669029589516818550027001487667865173206146529613364928538508952865310133826250,641552095899126890321537236651044601202303996998324999383520538163198580394643297856040148210399123407966138632614603,79967838809709166571137470298519161187475605148016051840360161060809944542808668811996727316978692994627836949197,2562385144524194587474249716553631194800443168186205556455705288351405401219282826020390296987200240343776753272458687182,2562385144524194672588104669058469448734739098353576319168314513682204277807504998662583073664303898399675468178404782799,41979636580850028683145020465783241105158833679950965729728448873371669496924131309297031196882121956625987322448203848200912,2562385147830997679821593719976276193603912648532186728697111762748978657710196408841932380805713400573693672736243692241,312791155337426097103790248602738182959038472678980173756592535268063936559071616277291650853501012458106918514307794,2562385144524194587474249716553631194800443168186205583414006048989554520761083652172449302620914328891201621464186991315,312791155337426097103790248602738182959038472789462066463162446228570616132612025905497763051985249565546308113117908,80118145535006691897722397056713678757227648831146184312011858909886563239618499979897521735349239108065822880469,312791155594304672539232312902448929531803671411832913910560910637286051641731704731309421456261516179168624619139798,2743953286622677802606517910501802854658271443353839444449038728770672656050617555394366543571126699069767475836716430039,312791155337426097103790248602738182959038472789462066467581574947010829695282679589416008806103999401859577666450136,3712296990905268523727487600002932307531911115664687779882639962963693311275192675018183261625503557935831281507193959129,5003421929948979721770263177655447968307845845937647948926424783705355854732746045164744393837994944012172836314856665819,655096535529137492550758156685468968447800157372547499971457815461598194137879661186037691654522226881127215091790557,312791155337426097103790248602738182959038472678980201730170009707613103996067211631775743673110506463209866053923550,453161253772615786587828076172232947696766493611412082505204950998329946461909854861487607269795786985940532328510175,2562385144524194587474249716553631194800443168186205812573552719524766547935782630363254341991258232140375304594174096096,55317535860915013011209481954618279748140441114674326477686151244913323542713605329771436434301243528557193442017,610769278558242982470648637313105200712552342039621072576357725080723264318530279113188777502473290005495557977649890,79516918633816590591382690023935608478219474098625654425110792421174317729189160218370814791762738320089647526627,38182514110632894597074256448169357928706623143626443522334580810936665546837935433620260925594855949236541960932,3061200655156321280779615250733410241172125111719081719674060045477422499635239280712950090513258961360911713493354054305286992278245,568963797081644037650749394020273362837612644723740532806309689922970571566193051172036140785534131876582,38182514079275646619115020581388938349492001059445820987386175322922802563236587484291877621648654550168812761831,38182514079275646619115020581388938349492001059449116817364047239968244057750560351008557244480031859667013579496,15446731577412268843310785079439421234836730798240053751745751953850908104645671532758478108679872730644962476327585972549334574999646953,43053832352609464201330958685350767600019655421217000611428763638207023174270804754976831531652284998644426380222166519100138,5124464892984303537271004506788994510275213651606341642361053949319484373526739720582162940103487767443756021870969860843,655096535529137492550758156685468968447800157372547499971457815461598194137879661186037691654522226881127215091790572,312791155337426097103790248602738182959038472678980201730170009707613103996067213625698866988898922500616245479584493,31073181439515208987476893470191991616000406403824830167688837265686710660590600473675692297463819830599068220160705604727534,171958756179494519280345527730236184558020447713537192650021697624892647101159155129040045252434708074748200735333135127870026479,171958756179494519280345527730236184558020447713537192650021751544785981402450717084483234048402061084634530693862128180223128304,38182514079275646619115020581388938349492001059449116817903491663605965439912506435340287353200472580216296944369,12357666999155939558440449324659243178835802435192076321467522364259549747925692807727208409718325365055071536979897955621008341746168562,101234008057091549402862141429485812339710807650608595879233819619894356350474439139848490317948654987795961532639775741327750324154294973172,1508504272357902778129937661701567770853979789452157754085390913471099044091909560746307550632164891407146622679364244345748495381237,5295942423950755432227406779707904433585675996423235039337221493108758799530746510508663809922582271806649931663744807670,2562385144524194587474249716553631194800443168186205704737057462237275412772244384823011161028226379184983799358392742647,15991960438775709494863253711197801323550963914910449544684937141024138905686523105687736091750940542278229452685661624243587490116645624,2562385144524194587474249716553631194800443168186205516010844555226182432772605916499025868975250959959689521683551597305,20988976668308006978349604441030471715398955632108534412454734843772107066676605335892526915269313144554236217103787248400187423985873658,38182514079275646619115020581388938349492001059445820987386175322922802563241239701147486412597136179090788823803,43962784309696056024889842233895827779783711860292887288241748059357935512401798345311492268984086195441591831277861754483452,2562385144524194587474249716553631194800443168186205812576844130839834589613338472366079230186514754052054496122553611005,131006139914450612181919774402132388442529496390946402670059005059269745915387288692716722159685571895829586225743055357969953440559951622910,41649108596454904383660103832798123998042638224485688658516753799963917488482439020618075062773050126607670573095543906611967,646477346673676200223072116663562552927938964407133180217014074838729295616080449182466931492259737989176554132976384,312791155337426097103790248602738182959038472678980201730170009713600145587241292076646450463987494175325678905438977,312791155337426097103790248602738182959038472789462066463162446228570616132612025240964894797941919795338566978089730,38182514079275646619115020581388938349492001072932381160054009549386061539625490875644642021874214255140410602243,4660951425692827956434939035814079388365722785576882788034283386736583214347269373818746228869287944218850052,312791155337426097103790248602738182959038472789462066463162446228570616132612023247122901120567667717770207528334085,41979636580850028591405075826180380645699351648771118627486604254477809418356804392221034086467447641032448849686335466877702,5003421929948979697130883095352568710716438050741862636004206940448682750313051824726471420600667187834101942556075078407,373681555305881471593365322530388337285311344469631579382783816749681480791402418036365715603564268068446372762638468922837414664,36030112684216379640559203147342426831566625184488688012619916602823702918457443128281875273217616344040708923678770033963785,204451227295550740930742496473035220671188316079617954163375925046396118383580424841456835903320363143300846820432013031668560651,3560993287111113723552336086018380830520404916866100464662907970890154428449278761216089119721418128338729708440539738892,312791155502564727900530665678915826787640844691049960065360299426489239194252503476875510917154924308042821411123981,30493768945594740821244567832728117843279966444895657445087839688080956660329114303532582483885008980700337596231982017262351,99757478178645828038646971660450570450421823386386,69453588510942875689788744387240400737013262295378483008582725820675118401300258247822256888837419795,315254232085284384550766817493271439418365753108460819519112077758513780276406510805674487301763402065141475194286868,312791155337426100931812781250622210981423251841582587427667665675236588272792151229182851685811342615349293545009941,330047522103732358644609817,173312846941681961008232724899944183484518128643269266283585798178142801464772571319327435124982502226549066130302455231146996510,5009569941119397825400657424211560278960328997113850907470478719916729786113794473641908937228865005502444390,817213261239629983422925162778013324459422178867721069,99757478178665769460548762858159786913914300183414,20991059131034388875992556082617868117549664980144085652685540914427701792028817635099920361699814036496007564550761321968505,2754040200209358451771720151404403377526827060171976073253453242726361692628552772681291826177884086699843117135612195786,22561097320115064693792504181349762432986898596665163185276745494246787781997285408317579034544387279266429532321403671524350,244591987909753950417785238639703602175]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 453359315489830729920498288657278770524022069720999335828258186690321854780920622143218152441812853396995052314440998141531210697329623473988879163293140636869380164833833522725469495421593040360094609718952123310288150843849100856192649078183204055203722420898153757030232530373242364328177277016198746156965675785999905282027598460510431299104683539686770807368544751718438579725032233522661486501177522008079352795056180397629476270178706233570435049624375454320157432664723973163118083974515219763062297323322502570478677562708211702304038406595865190214164406375050417355892560254073595744792088808485252078844083308931356479926189983717011909864688279895866139634392726488762735604648975873259042722268657899479398056061197104042447106173777449800833428926315546528860216595571508095640163977292517396597967008760875730446534591342894883604984302414381599071080037048656456163211632953409600575906258086720658409205645941695120389036155081187956407046927915265483343542815597259991623197292302239865445301467362637892245668728449218743878589657908377392441478728409704338210293835233020869546834099222016332125730964938067082645600556527313623027766212146510557756139333571477229909559637825854243987954406807619101417256079887491021454914676711041291518958413924993105692574655100245294781878602602580977400215973868790839139161164186582920183997037198115771249685513786162917684010242656504658218541727200037883343868022736535828955368729285941940851104208718244142860222688668004976447272618266896677320832777273112269533835217774853902748713468691062498836737586244303467600077550862661631043393610163783743078312504566604598599725444904148996827705891907334028165215058340061881552144071130887071913461399506655432368577276591345291455168488748755123648280643185253778170889182676731991260410361434695380825411657440988459564994787438609796055219094513029074443953959140382176423292267131251266731694299433572673089959545356214358121240476193190292247633327548413853266931096824295725266950053319782800453931718966220976194448891647018693723911591040049914936828441083110013408919292769345763604088606075712531370765464663047485593562017135213079454025730661162762491562951675330900954200917546403175676047075697880221320036207360046482568588677509772843011114012086397981545330314510190501746179547978721660662828233903934327063900834809086063529095101180095437555121098442863067620528943241092029177984837434109665103128349238013858567204332085388176421422075055762731436246975087277043088528455613656007540345267653640421768743639072404095338564891832184513196365642900399142805526655106555029134267245860604551362943769147444604996758914330384019551475291752056276037422792658484871487666445871222473972479930494764342445582161132630054744375578337487299431236222619478149525659433008518351916299489808311954156625489037840515524650446040551582588761188263262458022641447754988813195224493768235906502965355196825275625297733284401852551255909869126640545990730156661968143765936872303712471389346426658878792762556639434745609640526329211311055631911456993223835869871222463263869806405247001574272352680171353136070452415456121044299087022798532293432638784891040157)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [171958756320715009589503875793088262661434010700213305008192771550777289254199320343135540540625292121134621986333776038221427880,233962301564954213651421260540050716031,69453588510942875689788744387240400737013262295378483008582742155558202268351278644793230892019594624,4660951425692827956434939035814079388365722785576882444749288979848974922270091215924490851951704033974138242,15991860620633974011187068364099265850604009238628666623038014955182848190863019563617493664124946780523855094939108708359277687194367402,1952131423417233155662483931164461163403809721512349144180035782972906601017692611225584004099774567270600042338719187152666892547503,568963797081644049089790945129626608651029996233604148890624656006743072961605449538557540811244486899180,312791155337426097103790248602738182959038472678980165528667597291228313495997667261463450208710227328570071617484269,38182514079275646619115020581388938349492001059445820987386181309964393737302408494156758920024047056903638988270,312791155337426097103790248602738182959038472678980165528667597291228313495997667261463450208710227328574470737737199,312791155337426097103790248602738182959038472789462066463162446234557657723786100368355710980253169120355615672219120,2562385144524194587474249716553631194800517278742262222330896175223846853475404574750668613725315851457257014975784924657,4660951425692827956434939035814079388365722785576882788034283386736583214345646652282927131031313227744130546,38182514079275646619115020581388938349492001059445823799822054783937560413289973678664209365460665280536888063475,38182514079275646619115020581388938349492001059445820987386175322922802470674466120647607098111178173500729964020,11539956788151397401110647770748867485297195849933532192368521201806530650190745749819831347085793541929723664722737591987562946903520757,171958756179494519280345527730236184558020447713537192650021616745052645649221812561473711512960922165803916360701270786553525750,1952131423417233155662483931164461163403809721512349144180035782972906601017692611219371953118762273949559941559534277318890152375799,2562118756123923384519285654315157744867188350868232125270124671781178499206437585515516183709762026895414383016693926670812139599352,15991860620633974011187068364099265850604009238629164189122853134114050878828348793897191101815874034525344383371036966281069652646934009,312791155337426097103790248602738182959038472678980165528667597291228313495997667261463450208710227328570071349048826,568963797081644037650749394020273362837612644723740574711216233732493068157427569858755753299718973797883,315254232085235109345619137651167048006272204083127797822968337246357778655531160613665584656611408932564650996905469,171958756179494519280345527730236184558020447713537192650021697624892647101159155129040045252434708074748200735423215916510459390,1952131423417233155662483931164461163403809721512349144180035782972906601017692611219371953118762273949510421539078187196109593622015]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 708156616438516009342633023321594720246614632236675881447180814394950290088711683005233972841425940567254841365150937924252310096316571872440261884926587510854945840409878517979087155867194212241964205099939378251819844442073722236433495567016112599775198189045466336298158205633238041988365933263075089166669390329060574118762457065159160647080048619141007392207126982329596417676012305060353240759697860407383747306737613371517646374190871170629931616330675093307740280622855352582118420178254476198012483335135759714358747297891770509534598943083366189016021376120347247024951289453325911831746916737796814796358009359948795536829908420050692276836553089215585380933229617404645793035911382652829919226501671721509124108202690907503965418810875718666596465179420400599294270096918369153507523815391216859733062658905567454285734567906570237953725495442556032595902637078813295812555448926911945173989024662195594330630216703936943392345207026071898199225934175587475507433005546507441047766652143763393514732016069367660400520816558314186436506349960690192830856815805903217441287948887435920412145267021834985767714356718558349646764530444752703492965162872225661433214406211448433391663904451598139945670935891670074238629796858070478741904943939648690911700224788023685283516691603494277767786900789388467324065525934256806980268133068711571070364305922453407442879042538773797879769625609161347733267790249306218491792078827628839440357648757614847954511700503754909842892716023716739467215346262894273968857534909619967724232931497032991290560334824822240040564530048171925904999057180480476874462621328826428192360555425840001533479591450481864541352055680757316018022136493245087075250740747912987170844494888842024284370321089896694504675576148012993547327135558272011745989941655005490901480332234850054313695437937969155198116008417075349993913430918308100873904664614852277575509959736080780131548234280000710776457873256867510446931532898960667963117320742231025043937957077994891251009788193462122118639515228068160066413733327067428132230991720711470557478121125849856443296269998842849995787276761798093293916066016376161248300798098039264485493039967375474668527407808975536559131360597055962650211446363943604951481947012947967861033932904692923359138413349649610259554975689847601186237808715495455448198725328968834432774945099449118048915262577146454483546502847735932691806307311981231848366010124192295078275153178718832902085260914239312668047659443857060805759389317670361486897464681089488534848386077344161244901741006505958439852286567337828741722620030265700692483305830859408630161763749468989717743187618465311938260338726111090563548400129860947543116558782392157899893381989511011198566120234608093071811596524639120638660963381453487974101312431640116345152472614972820422910983075994502420001788977413199133851358354227743994124719933)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [69453588510942877086156121231643873126346435087109881456375080078948129023609298472378452693634627329,641552095899156007824772977337007822188414572992326494946725805109677586039065953217333069067163333781324472539789059,312791155337426097103790248602738182959038472678980165528667597291228313495992222743592715193294813334862158173943633,312791155337426097103790248602738182959038472678980165528667548245383597839765226460345197347726771651361176622839705,9119519460973605974202275114811996446338152702755573296340303617892029762698054743062871239100722891108497328,29171657008014243623340737216662575763623157078967095006518542097532145092822999218188646359955057858228853432225620140603313,9119519460974073233608989046009043891383489027377300435177429865014191879040387651045068700860092344887785454,9119512735177526975006374856355446053146817779334725718667647773921233269737423113019173942789310297581664239,38182514079275646619115020581388938349492001059445823799576849504146089691932830710323169107635112646183303100400,74707103424295780140665033761711046246154076238461415531358015291303932440462317967110868662644516984212737341439]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 30438789798050920277049209911012958411430946639669648734593507983194917305715086508031993483411955326618721267351045508658085645667291769110113133810478269409610757558021685728010850131559432743316988817081558707549813429876606242870379440042226033047075208303684497964974764638667287930038119539580381461496402436916039653530733421573413315408712302368132969292928284738307718457789788930761075606656944087772562555945982985487188141215587558710820126777247538694858320811188042023593217006983896242281166416734164443635663658088894597513454539798653078846663094145040244307634140268408552307117677941779794118130173827758676465374672508665614255702937305307040460310401478255285446755134926951287536123611606614750216489929258476508526274522164909901969676779823842223793204354996355331060373283671231468533634128516323206142225036303809850823256075103155127927824851330135117631541296929398879606375179766305195640492210067754325788186872976583073967920625548319249474548010671013839691073139343335636265612229174879180643512883326999225120440985664667180549515754353401022291232651308968374938897867892051283701757212540740053614006388076142102211119556850278714835353975944303253477890525707380100403984653183750336022614888141690865647368957337078885055415927979993674544423749326834413833923123793747222987492416005781491178946719430891331686626438218343013547190247838310672986400292312141861744366397748117419359614408203302594832063297916323263935957972959093232459828016170113290695340134835557806808105897510393315642099251542948420645968438320419186115871528373092000079765550797780371488108493653128471227837812496882343584316742716232371376957358158062880125523136198142638544724445624208047413568824701665049863127831794859890852287058534868326196755983352354885987262753319231656961643622600657183356938488468214459634733168428304570979245814251534814213249081757249273909658624193902173608209138373429110507133216603574592229679904163475395459700187076369611666221988396465456996621641208524777263052192540786505397176734473663666979178566280454078490670054551117699466305175494078086490440738922711869738993561216223706628560772825685377495669077112378704524905260453003563589564165512229323185255797724241751915176020742109162303497369833643415237306008275678873374171537526161864428691181779033846415504781660559354833032075013583091448686821660498437802992112376614897112241951563805387864534698070601286975947604455963261253578768657184233142360235428323854335312701389305941668914503212112147711297867766476622439757339561049725914656490340689454459225539156239591620890598775831938789129476640724404946852847246282390322155501911133850687973179853382149808693491287831126462831364692047808038671940967148097570917551120321900687073866968489671369521775847288072314935977767536295008171068491792)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [4991675295168767875983320201355,568963797815958862357076241714089308638028196064377181269122000454087422166643421064949033863824084678799,2562118756123953645260044485275192775236751159286681036716388382738049771194674971546179103756107604169966457749403306803668193491184,11539956782058857424359189829754615325459116749640923487776184070407981442628575591884305460206749158564889489237035700157077878896441593,951960969014134770864398951454472877622640087111373353015329195443718286115270008921695311218927850338656,2582562669242502914488349469547022877534194076737534909766284865432001335869482175773772693534589325100016553978612529505,38182514110634261729027946306312291331837757054413949924608363505551257704226931894350435355439349840350986484066,2562385146628635624113741300910358598629259908248212522019525657568944542611345971992888103872723465355864553083587639651,312791155594304672539699596733204202633077135242079894804437151177982655422010131533548620400139427039546858876811621,312791155594315872084196940220355961290708001180472006948092950224145837006966870117213106372765807878228328159754598,4660951425692827956434939035814079388365722785576882444749288979848974922270659143206480274885159957513222504,1073195599497080955696287449405040114468028773849908126002014610522142085908981682207995077783915573051924087156310452860100171706188489241508207,5124464892984450321182428104989319656662053247126051734815123253982210711971357196603908458686486755888715228676387617136,38182514110634261729027939343786966769817295682288562810198602364999857361004045934589488391903968418859862571380,38182514099434170886295241803913395781486262202268705444206768986923708693036385726179889872233264893901733476725,38182514079275646619115020581388938349492001059445825406514893763136365233894923619393240531346972492360342157700,568963797081644037650749394020273362837612644723740532806309689922970571566094009923231194622268593518992,38182514128550852534496690132750342629934761462976897294280244129329507740038149323927033024416424814552304171428,568963797081644037650749394020273362837612644723740574711216233732493068157427569858755753299720852847013,4660951425692827956438420541406311849794269915569849316866054611465589203783281183278269264336422334338546167,1287211732179710479923003828034530023187665664093731320,312791155337426097104023888488042854233685817588195039865519435266457129797065670259826713296325101507197256293530107,6344158338163637870830009003464253280784087165363437775205889325340034156724845565782933198827381170076284018317671910358666971628075308507327478271]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1686829537027611882862452203906836775436199356858868062782410346901516212938306338768879590281086016670084801163467127119789160460407398091659096175415109978011331045388870800847856501228165483647655907173529794603797765506084376732243339460488372222532712802216645916305195530916280540714848163581455255939954142007987519863109879813009570159744274447067067901987392930434622381920710759016416250600583475957861368235922677680410936090108874992667653837954614293631787108187619724766122780678461231386293572288424585783415402201372066898740097903346133614118374530560401244848820073406863282043738064896440042712118874383464421693977160088632812095523714320396860652631575929161083201897232407819735719525438415384948150546844478755134094852242480667281863497675008721756519253807857605934771728508781444258850621243441117543159714026274806126114257981432141356233058862230835297246496965359191916533641388866732603337671048563223064980200304491281396262401012159259601173123517287929384514733252327920437811248554164285403739706446280786376056607546954862639797461919959985029920544593873727486275692203826940678044030223583950422547440127779692075288985984380482774032722985045860522881677096473361959531595515958456714346614468258244889544756699374954151100255448695116684131178183334898004402713966517861215706308193189584561665055085121945957078212515848703598842282253650578766584525990358671930683739471045915417412285649453508433494401327183531607008287601135002736890336965403264360399502053530374463599956639047115660777264586869118927700603242107950683352140952509078320405447169436769370430170181346906081820071372577079776282424765719833329180622431558154919307187775072174813077855954543882452810977834085503945195335322922792029188537635234602610005849916451621235850992821872060008423495428820095283305792597133027940352107023066712181186130600861799507859775467103912682135354049805345470647458347238788938937284404399826257391617305595522145357886184038092536357874933906311410394759266215649147491218665324497351043078247767596843726004367248366784559489000025845093666869277746401018553447678479276358807762483550657707050020294560945736154990205458688983730975116664104688175550133243907694907043447240379988735843279403537545973177930831131741028564995096504461105525018422089187239777024234850844102144043864755204374287124507770390159853865489828622403774131392959698949331692264074721148891601257519840440244689674560709732886010392115262776941925653245066533697961786500517965147076297953060998401666033872084221551208382156833013940539367689813810260587306409033322498744990886608877419829849983968643864461620762412014516141918440223392120820536765948474252500702395258524423903489159380044062298290006314246755451178039024216777799676067991636590235251838358799787498365761235245255701227346918629616722351597722629892587927106706929694113294423220158)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [55467842586212538337794408712812797317892484797804458949068132873415337350013978711059404018769293515480937642714,4337894956863720589012431348979154463819918865709378771285022294118174342525125921696214053751305048650857066134318988004,4660951425692827956434939035814079388365722785577083900504068807427769616852597328399239193246698380212681447,4961039955961491429560280190091055722465873175850140741970234664598280,38182514128550852534496690132628896168730717491081118638026418845356089889071621766352829775802308727243836341002,69453588510942875689788744387240400737013262295378487758552353574072740683139774469703140752486415280,568963797081644037650749394020273362837612644723740547772818054449290479827306809685060391346559539854259,568963797815901823855280048245592489617824458540025259069296755645801356421541190640322256127475564264445,4660951425692827956434939035814079388365722785576882788049249895101109534255530507384299881685933368012815359]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2110964122238996257607059439823398128986062419343033193645662753432106431597934325320552210651377141559795962746220919376780414310653786031568064211216592421769684018301892709212376527800742249822583722934833592198988805811141129579297268706212112245108384616769943546125181877600158280323385065709290074508270076924980065642690666312736307377077375632677613064751051525870863137649637836285660981217749730229091410833250856059958296598529867560139900249638623259821049541352258797029365737043637588112250309748956104079841064256093226712247437717620614002834076684055256474468611818483693706874254713179118824968259769700338721128617275283186562285757468580526016179618717261651939982246995464289179469996939313575768701403583217040664713335776534156912914967021829869158666587149423238522322125311630275536670452057760673117820502622966674861547626510758126346573215281695335301545119117974465826859947795128354651842878033370534229096472276087692951944460013283665659936747531171175810797682079313728731309026504173135295133555067514289188295190216252956947735947225289520628647184891856277202178785821779127964418624369988036887035942424078945321403373104988387131859633265914495870692534208391311399657979442262730502281094305776957282807444412625540751816880270564401507647883003195881821960640167718801388961837586752139880882915932198525431352077676366573153569114951871070087196901028186275820744473244159868434730832534200422025017212687576936466425635201473154769626085731251663550292864980971446934725006131209009984913908674143539500688440171998026823904195396695234238561109792309872722018566363448953054090778547909149977205895556595657227127842055273714691385649049238038613299538137534618011890301876954969165954833636067000273572456136320620300564499471857402164452243533329167229310463530091967577986302290436322405477851945791854440308837109590820562455822871025994593782629105203147139289588929012606663415125309080725974797842047802190365867705313289124204347912468159688642406506267407591550860171539834616123340337790247884817332156175990299999610777371780497548375442707179232879437243394292226754134779229850146395035854947011011539304321132056441312361169315329782885814866156504489088314695418528627431856138740362682222944765607782215177680724508571811730752111565350167821080780628470753880072615442980808157881016107468261828348442255204185067024748217852310927127820665829634725385126286559737454679059032577951881851313423056817138461598695989856085027910060897183643335523040873773278731148435999550600565379187027724718492942841761499556759597402105497397734564870552492697728379388843431257374858776702110451186584146722808975463957352064471340468289850538699795260441318212989875023591039206076044237388723175106451249647062496373173896775553549045319515876426858034077632856509098931189519471241311670668931975187647389220870144452560932672513920676797304940790155002288753084020)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8478221253777206505101165086333056730592439245041318726633633523031630664221222822551574359948331]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 44 s22 15360 (Replay.Compact.unpack 44 15360 26243796798025286490035628111706202833013163889280345134460043354632971665889737502507132664492851126013886712528058252275297687420552692809074942539421589232747170171549447125732577334814258010271421148479452461265155782426863551269520609621896897)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967247370370985191526540373100963472984376014930826339024904 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15403
  rw [show get s23 15403 = 32566525340634699967247370370985191526540373100963472984376014930826339024904 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967247370370985191526540373100963472984376014930826339024904)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967247370370985191526540373100963472984376014930826339024904 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967247370370985191526540373100963472984376014930826339024904 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=144 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b36,b38,b39,b48,b49,b61,b63,b65,b72,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have b12 : total t p u 12 = true := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b36 b38 b39 b48 b49 b61 b63 b65 b72 b76 b77 b84 b86 b91 b112 b113 b125 b127
