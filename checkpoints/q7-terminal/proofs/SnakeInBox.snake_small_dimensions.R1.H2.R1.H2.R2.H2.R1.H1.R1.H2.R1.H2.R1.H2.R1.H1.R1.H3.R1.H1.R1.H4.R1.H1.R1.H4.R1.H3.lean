import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (.fork (leaf 72020360486915) (leaf 72022507970563)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 13745036271623) (.fork (leaf 13745036271621) (leaf 653673446877058986332691415044))))) (.fork (.fork (.fork (leaf 18143619719177) (leaf 4227337)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4309263) (.fork (leaf 4342031) (leaf 4374799))))) (.fork (.fork (.fork (leaf 44531361898505) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 53331750035473) (leaf 4227345)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801187861) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4243733)))) (.fork (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 688339999733882083300511727622) (.fork (leaf 31339772583959) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 4342039) (.fork (leaf 4374807) (leaf 693292364427837485998026162184))))) (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)))) (.fork (.fork (leaf 693273020434023940974270644232) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (.fork (leaf 85216110829595) (leaf 85218258313243)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 703197093815532109814848192524)))) (.fork (.fork (leaf 4325661) (leaf 18144022454287)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 52228882915343)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233)))) (.fork (.fork (leaf 53328528744465) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 727958917284696616160911966214)) (.fork (leaf 727958917284660587363893002246) (.fork (leaf 34638307647527) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4309287)) (.fork (leaf 4374823) (.fork (leaf 32438747504683) (leaf 58827026571307)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 58827831877675) (leaf 737863646672391243276268879882)) (.fork (leaf 4374827) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 4243757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374829) (leaf 96210421866511)) (.fork (leaf 96211495673871) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558)))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 62125695672337) (leaf 32439284441139)))) (.fork (.fork (leaf 63225610018867) (leaf 98410250559539)) (.fork (leaf 98414008655923) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374835) (leaf 64325524299827)) (.fork (leaf 64324987412517) (.fork (leaf 99509359501333) (leaf 99513654485043)))) (.fork (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))))) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980)) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4358453) (leaf 65424633258007)) (.fork (leaf 100613300346903) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 66528439902263) (leaf 4210999)))) (.fork (.fork (leaf 4358455) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 33539064504365)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 782434928916963015502575599644)))) (.fork (.fork (leaf 4374845) (leaf 69823216705591)) (.fork (leaf 69823216705583) (.fork (leaf 69823216672815) (leaf 69823216672799)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 26, 14, 62, 94] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823216607263) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 802244386511778662864833232900) (leaf 51132995575877))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276549) (leaf 4309317)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4391243))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))))) (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192721)) (.fork (leaf 63227757764691) (.fork (leaf 836910939368709853920291733522) (leaf 4325715)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342099) (leaf 4391251)) (.fork (leaf 64327672045589) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (.fork (leaf 66528305946709) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4342101) (leaf 4391253)) (.fork (leaf 65427317907539) (.fork (leaf 65427317907479) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 846786653651262990050518417430)) (.fork (leaf 53332690018391) (.fork (leaf 4211031) (leaf 53332287348821)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073)))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 52233044189211))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 53332555767885) (leaf 68725987057749)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4391261) (.fork (leaf 69825498701915) (leaf 69825498701911))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 70927023611999) (.fork (leaf 53332690018337) (leaf 53332555800609)))) (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801751228515) (.fork (leaf 124801348558915) (leaf 124801751244899))))) (.fork (.fork (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 891386950115555052973120356392) (.fork (leaf 70926621089897) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4358505) (leaf 67627415068771)))) (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 62129722712109) (.fork (leaf 62129722662957) (leaf 68727060930605)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 69826572574827)))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 69826438324271))))) (.fork (.fork (.fork (leaf 70927023743087) (leaf 62129856946281)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281)))) (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555315) (.fork (leaf 67627952005219) (leaf 65428660183123))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627683438643) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329169461) (.fork (leaf 921101138278638931019851006004) (leaf 4227445))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 69827109511283)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975260727) (leaf 70927023808631))))) (.fork (.fork (.fork (leaf 66528440295481) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483))))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 69827243630651) (leaf 137997233119339)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4358525)) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 69826975227999) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889525345) (leaf 70926621089889)))) (.fork (.fork (leaf 80823031193603) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4538757) (leaf 91818415939715))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 110512261111943) (leaf 110512261111941)))) (.fork (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 113811198697607)))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1000319631452539333066965942292)))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4522389) (leaf 118209782145159)) (.fork (leaf 135804115935383) (.fork (leaf 102814874558491) (leaf 102815008776219)))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4424093) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 1030033818471898054197563752480))))) (.fork (.fork (.fork (leaf 4424097) (leaf 4489633)) (.fork (leaf 4538785) (.fork (leaf 4571553) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101717107876007) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 92919941079177) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267)))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4555179) (leaf 4571563))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4424109) (leaf 4555181)) (.fork (leaf 105015105904807) (.fork (leaf 105015105872015) (leaf 131404458746023))))) (.fork (.fork (.fork (leaf 105015105871919) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 132503030833321)))) (.fork (.fork (leaf 132504104607917) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 1074605100974805312646807699506) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 4555187) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 105015642841255) (leaf 105015642841143)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100617327796279) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 106115691389111)))) (.fork (.fork (leaf 4407735) (leaf 106115288719541)) (.fork (leaf 101717107974313) (.fork (leaf 106115288719529) (leaf 106115288703145))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184553) (leaf 106115557187757)) (.fork (leaf 106115557138605) (.fork (leaf 139101174472877) (leaf 139100905971885)))) (.fork (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 141300197744825)) (.fork (leaf 141300197728417) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)))) (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 118211393167559) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 119311441666247)))) (.fork (.fork (leaf 4587975) (leaf 110514274869385)) (.fork (leaf 119310502125705) (.fork (leaf 114912455598217) (leaf 119310502109321)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311039013001) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690)))) (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4587981) (.fork (leaf 113813078204559) (leaf 1143928535577245169356555534414))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 132507191877839)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4587983) (leaf 114912858317001))) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178579145))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234)) (.fork (leaf 119311441764563) (.fork (leaf 4522451) (leaf 121510599237781)))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4424149)) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (.fork (leaf 119311441764553) (leaf 136903762043093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1168690358751333830316596068440) (leaf 4473305)) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 122610245001371)))) (.fork (.fork (leaf 138003676356763) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 121510733455565) (leaf 139103053766869))))) (.fork (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 139103053652125) (.fork (leaf 1178586625400023222798062420060) (leaf 4424157)))) (.fork (.fork (leaf 4563499) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705544192197)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 131407143526567) (.fork (leaf 132506789404841) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 128108474212521)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 129207851638955) (leaf 132507057873069)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192058063) (.fork (leaf 132507191861423) (leaf 131407411798191))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)) (.fork (leaf 1223161534459014884902751813742) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4588015) (.fork (leaf 141303419363561) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4588017) (.fork (leaf 138005152948451) (leaf 134706483716307))))) (.fork (.fork (.fork (leaf 134706483716275) (leaf 138005018599635)) (.fork (leaf 133605898215603) (.fork (leaf 139104933028083) (leaf 139104664576181)))) (.fork (.fork (leaf 134706483601589) (leaf 139104933028053)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 1238016210762704572061983604852)) (.fork (leaf 4588021) (.fork (leaf 135805995245751) (leaf 4497955)))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 4588027) (leaf 141304224768245)) (.fork (leaf 141304224768221) (.fork (leaf 141304224719085) (leaf 141304224719069)))) (.fork (.fork (leaf 141304224653533) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 118, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4432411)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 4424193)) (.fork (leaf 4489729) (.fork (leaf 4588033) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1712209))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613))) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 44 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473)))) (.fork (.fork (leaf 99517546799151) (leaf 100617058443311)) (.fork (leaf 138000454344751) (.fork (leaf 99517815234611) (leaf 100617461096501))))) (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 22 26 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 24 25 (by decide)),(uniqueC h sub rfl (by decide) 25 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(jointC h 4 0 11 0 (by decide)),⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 14362435670) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (leaf 10201751576) (leaf 1335443)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 1 35 0 (by decide)),⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 1 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422977096)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16912638076) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩,⟨(jointC h 11 0 26 0 (by decide)),⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 548899)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) :=
  ⟨⟨⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 0 32 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206))))) :=
  ⟨⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 42 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 138550143057966) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 131953475846196) (.fork (leaf 138550545711156) (leaf 12214362166)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (leaf 131953610063926)) (.fork (leaf 138550679928886) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16912449603)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 131954818023496)))) (.fork (.fork (leaf 138551887888456) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 138552290541646)))) (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 138552693194836) (.fork (leaf 131955757547606) (leaf 138552827412566)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138554572243056) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2302091)))) (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2727947) (.fork (leaf 2891787) (leaf 2891915))))) :=
  ⟨⟨⟨(jointC h 55 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507)))) (.fork (.fork (leaf 3530891) (.fork (leaf 3580043) (leaf 3678219))) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3776523))))) :=
  ⟨⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 22 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 2236563)))) (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2531475) (.fork (leaf 2728083) (leaf 2891923))))) (.fork (.fork (.fork (leaf 3022995) (leaf 3088531)) (.fork (leaf 3121299) (.fork (leaf 3481747) (leaf 3580051)))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3776659) (.fork (leaf 3793043) (leaf 3842195)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 37 1 (by decide)),⟨(endpointC h 8 1 38 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 4169875) (.fork (leaf 18321965080) (leaf 20335231000)))) (.fork (.fork (leaf 20737884184) (leaf 20872101912)) (.fork (leaf 22348496920) (.fork (leaf 23690674200) (leaf 24764416024))))) (.fork (.fork (.fork (leaf 25301286936) (leaf 25569722392)) (.fork (leaf 25703940120) (.fork (leaf 28522512408) (leaf 28790947864)))) (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30133125144) (.fork (leaf 30669996056) (leaf 30938431512)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 26 0 (by decide))⟩,⟨(endpointC h 11 0 37 0 (by decide)),⟨(endpointC h 11 0 47 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩,⟨(endpointC h 11 0 62 0 (by decide)),⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩,⟨(endpointC h 11 0 31 1 (by decide)),⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31072649240) (leaf 31475302424)) (.fork (leaf 33354350616) (.fork (leaf 34159656984) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363))))) (.fork (.fork (.fork (leaf 2547747) (leaf 2727971)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3088419)))) (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 38 1 (by decide)),(endpointC h 11 0 41 1 (by decide))⟩,⟨(endpointC h 11 0 55 1 (by decide)),⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 26 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678371) (leaf 3743779)) (.fork (leaf 3743907) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4169891) (.fork (leaf 18322145326) (leaf 20738064430))))) :=
  ⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 35 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 61 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 28522692654)))) (.fork (.fork (leaf 30133305390) (.fork (leaf 30670176302) (leaf 30938611758))) (.fork (leaf 33354530862) (.fork (leaf 18322194484) (leaf 18859065396))))) :=
  ⟨⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22348726324) (leaf 23690903604)) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 28522741812)))) (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30670225460) (.fork (leaf 30938660916) (leaf 31072878644))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 18859081782) (.fork (leaf 22348742710) (leaf 23690919990)))) (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 28522758198) (.fork (leaf 30133370934) (leaf 30670241846)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 35 1 (by decide)),⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 11 0 (by decide)),⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 19 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938677302) (leaf 31072895030)) (.fork (leaf 33354596406) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2302019) (leaf 2302147)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2728003))))) (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 2891843) (.fork (leaf 2891971) (leaf 3022915)))) (.fork (.fork (leaf 3088451) (leaf 3088579)) (.fork (leaf 3481667) (.fork (leaf 3481795) (leaf 3530819)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 38 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 1 11 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩,⟨(endpointC h 32 0 19 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530947) (leaf 3579971)) (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3743811) (leaf 3743939)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3792963))))) (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 18322358344) (.fork (leaf 18859229256) (leaf 20335624264)))) (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 23691067464) (.fork (leaf 24764809288) (leaf 25301680200)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 35 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩,⟨(endpointC h 35 0 47 0 (by decide)),⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570115656) (leaf 25704333384)) (.fork (leaf 28522905672) (.fork (leaf 28791341128) (leaf 28925558856)))) (.fork (.fork (leaf 29328212040) (leaf 30133518408)) (.fork (leaf 30938824776) (.fork (leaf 33354743880) (leaf 34160050248))))) :=
  ⟨⟨⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 62 0 (by decide))⟩,⟨(endpointC h 35 0 19 1 (by decide)),⟨(endpointC h 35 0 21 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 37 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 20335657036) (.fork (leaf 20738310220) (leaf 23691100236)))) (.fork (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25704366156))) (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29328244812))))) :=
  ⟨⟨⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩,⟨(endpointC h 37 0 22 0 (by decide)),⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 55 0 (by decide)),⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩⟩,⟨(endpointC h 37 0 19 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29462462540) (leaf 30133551180)) (.fork (leaf 30670422092) (.fork (leaf 33354776652) (leaf 34160083020)))) (.fork (.fork (leaf 18322407502) (leaf 18859278414)) (.fork (leaf 20335673422) (.fork (leaf 22348939342) (leaf 23691116622))))) (.fork (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 28522954830) (leaf 28925608014)))) (.fork (.fork (leaf 29328261198) (leaf 30133567566)) (.fork (leaf 30670438478) (.fork (leaf 30938873934) (leaf 31475744846)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 35 1 (by decide)),⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 61 0 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 35 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31609962574) (leaf 33354793038)) (.fork (leaf 34160099406) (.fork (leaf 18322456660) (leaf 18859327572)))) (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 25301778516) (.fork (leaf 28523003988) (leaf 29328310356))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 31073140820) (.fork (leaf 33354842196) (leaf 18322473046)))) (.fork (.fork (leaf 18859343958) (leaf 23691182166)) (.fork (leaf 24764923990) (.fork (leaf 28523020374) (leaf 28925673558)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 42 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 59 0 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 38 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 11 0 (by decide)),(endpointC h 42 0 47 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938939478) (leaf 33354858582)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20335951984)))) (.fork (.fork (leaf 20872822896) (leaf 22349217904)) (.fork (leaf 22886088816) (.fork (leaf 23020306544) (leaf 23691395184))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 26241532016)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 30939152496) (.fork (leaf 31073370224) (leaf 31476023408)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩,⟨(endpointC h 55 0 41 0 (by decide)),⟨(endpointC h 55 0 42 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 2 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31610241136) (leaf 32549765232)) (.fork (leaf 33355071600) (.fork (leaf 34160377968) (leaf 18322784380)))) (.fork (.fork (leaf 18859655292) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 22349316220) (leaf 23691493500))))) :=
  ⟨⟨⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 49 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 25704759420) (.fork (leaf 28523331708) (leaf 28791767164)))) (.fork (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 30133944444))) (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 33355169916))))) :=
  ⟨⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 62 0 (by decide)),⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (.fork (leaf 72020360486915) (leaf 72022507970563)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 13745036271623) (.fork (leaf 13745036271621) (leaf 653673446877058986332691415044))))) (.fork (.fork (.fork (leaf 18143619719177) (leaf 4227337)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4309263) (.fork (leaf 4342031) (leaf 4374799))))) (.fork (.fork (.fork (leaf 44531361898505) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 53331750035473) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4243733)))) (.fork (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 688339999733882083300511727622) (.fork (leaf 31339772583959) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 4342039) (.fork (leaf 4374807) (leaf 693292364427837485998026162184))))) (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)))) (.fork (.fork (leaf 693273020434023940974270644232) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (.fork (leaf 85216110829595) (leaf 85218258313243)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 703197093815532109814848192524)))) (.fork (.fork (leaf 4325661) (leaf 18144022454287)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 52228882915343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233)))) (.fork (.fork (leaf 53328528744465) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 727958917284696616160911966214)) (.fork (leaf 727958917284660587363893002246) (.fork (leaf 34638307647527) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4309287)) (.fork (leaf 4374823) (.fork (leaf 32438747504683) (leaf 58827026571307)))))) (.fork (.fork (.fork (.fork (leaf 58827831877675) (leaf 737863646672391243276268879882)) (.fork (leaf 4374827) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374829) (leaf 96210421866511)) (.fork (leaf 96211495673871) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558)))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 62125695672337) (leaf 32439284441139)))) (.fork (.fork (leaf 63225610018867) (leaf 98410250559539)) (.fork (leaf 98414008655923) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)))))) (.fork (.fork (.fork (.fork (leaf 4374835) (leaf 64325524299827)) (.fork (leaf 64324987412517) (.fork (leaf 99509359501333) (leaf 99513654485043)))) (.fork (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))))) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980)) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4358453) (leaf 65424633258007)) (.fork (leaf 100613300346903) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 66528439902263) (leaf 4210999)))) (.fork (.fork (leaf 4358455) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 33539064504365)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 782434928916963015502575599644)))) (.fork (.fork (leaf 4374845) (leaf 69823216705591)) (.fork (leaf 69823216705583) (.fork (leaf 69823216672815) (leaf 69823216672799)))))) (.fork (.fork (.fork (.fork (leaf 69823216607263) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 802244386511778662864833232900) (leaf 51132995575877))))) (.fork (.fork (.fork (leaf 4276549) (leaf 4309317)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4391243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))))) (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192721)) (.fork (leaf 63227757764691) (.fork (leaf 836910939368709853920291733522) (leaf 4325715)))))) (.fork (.fork (.fork (.fork (leaf 4342099) (leaf 4391251)) (.fork (leaf 64327672045589) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (.fork (leaf 66528305946709) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4342101) (leaf 4391253)) (.fork (leaf 65427317907539) (.fork (leaf 65427317907479) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 846786653651262990050518417430)) (.fork (leaf 53332690018391) (.fork (leaf 4211031) (leaf 53332287348821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073)))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 52233044189211))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 53332555767885) (leaf 68725987057749)))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4391261) (.fork (leaf 69825498701915) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 70927023611999) (.fork (leaf 53332690018337) (leaf 53332555800609)))) (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801751228515) (.fork (leaf 124801348558915) (leaf 124801751244899))))) (.fork (.fork (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))))) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 891386950115555052973120356392) (.fork (leaf 70926621089897) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4358505) (leaf 67627415068771)))) (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 62129722712109) (.fork (leaf 62129722662957) (leaf 68727060930605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 69826572574827)))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 69826438324271))))) (.fork (.fork (.fork (leaf 70927023743087) (leaf 62129856946281)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209)))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281)))) (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555315) (.fork (leaf 67627952005219) (leaf 65428660183123))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329169461) (.fork (leaf 921101138278638931019851006004) (leaf 4227445)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 69827109511283)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975260727) (leaf 70927023808631))))) (.fork (.fork (.fork (leaf 66528440295481) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483))))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 69827243630651) (leaf 137997233119339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4358525)) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 69826975227999) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609)))))) (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889525345) (leaf 70926621089889)))) (.fork (.fork (leaf 80823031193603) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4538757) (leaf 91818415939715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 110512261111943) (leaf 110512261111941)))) (.fork (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 113811198697607)))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1000319631452539333066965942292)))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4522389) (leaf 118209782145159)) (.fork (leaf 135804115935383) (.fork (leaf 102814874558491) (leaf 102815008776219)))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4424093) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 1030033818471898054197563752480))))) (.fork (.fork (.fork (leaf 4424097) (leaf 4489633)) (.fork (leaf 4538785) (.fork (leaf 4571553) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))))) (.fork (.fork (.fork (leaf 101717107876007) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 92919941079177) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267)))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4555179) (leaf 4571563))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))))) (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4424109) (leaf 4555181)) (.fork (leaf 105015105904807) (.fork (leaf 105015105872015) (leaf 131404458746023))))) (.fork (.fork (.fork (leaf 105015105871919) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 132503030833321)))) (.fork (.fork (leaf 132504104607917) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 1074605100974805312646807699506) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 4555187) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 105015642841255) (leaf 105015642841143)))))) (.fork (.fork (.fork (.fork (leaf 100617327796279) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 106115691389111)))) (.fork (.fork (leaf 4407735) (leaf 106115288719541)) (.fork (leaf 101717107974313) (.fork (leaf 106115288719529) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 106115557187757)) (.fork (leaf 106115557138605) (.fork (leaf 139101174472877) (leaf 139100905971885)))) (.fork (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 141300197744825)) (.fork (leaf 141300197728417) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)))) (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 118211393167559) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 119311441666247)))) (.fork (.fork (leaf 4587975) (leaf 110514274869385)) (.fork (leaf 119310502125705) (.fork (leaf 114912455598217) (leaf 119310502109321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311039013001) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690)))) (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4587981) (.fork (leaf 113813078204559) (leaf 1143928535577245169356555534414))))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 132507191877839)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4587983) (leaf 114912858317001))) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178579145)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234)) (.fork (leaf 119311441764563) (.fork (leaf 4522451) (leaf 121510599237781)))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4424149)) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (.fork (leaf 119311441764553) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830316596068440) (leaf 4473305)) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 122610245001371)))) (.fork (.fork (leaf 138003676356763) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 121510733455565) (leaf 139103053766869))))) (.fork (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 139103053652125) (.fork (leaf 1178586625400023222798062420060) (leaf 4424157)))) (.fork (.fork (leaf 4563499) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705544192197)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 131407143526567) (.fork (leaf 132506789404841) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 128108474212521)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 129207851638955) (leaf 132507057873069)))))) (.fork (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192058063) (.fork (leaf 132507191861423) (leaf 131407411798191))))) (.fork (.fork (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)) (.fork (leaf 1223161534459014884902751813742) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4588015) (.fork (leaf 141303419363561) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4588017) (.fork (leaf 138005152948451) (leaf 134706483716307))))) (.fork (.fork (.fork (leaf 134706483716275) (leaf 138005018599635)) (.fork (leaf 133605898215603) (.fork (leaf 139104933028083) (leaf 139104664576181)))) (.fork (.fork (leaf 134706483601589) (leaf 139104933028053)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 1238016210762704572061983604852)) (.fork (leaf 4588021) (.fork (leaf 135805995245751) (leaf 4497955)))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 4588027) (leaf 141304224768245)) (.fork (leaf 141304224768221) (.fork (leaf 141304224719085) (leaf 141304224719069)))) (.fork (.fork (leaf 141304224653533) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4432411)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 4424193)) (.fork (leaf 4489729) (.fork (leaf 4588033) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1712209))))) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613))) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473)))) (.fork (.fork (leaf 99517546799151) (leaf 100617058443311)) (.fork (leaf 138000454344751) (.fork (leaf 99517815234611) (leaf 100617461096501))))) (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 14362435670) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (leaf 10201751576) (leaf 1335443)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422977096)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16912638076) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896)))))) (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 548899)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 138550143057966) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 131953475846196) (.fork (leaf 138550545711156) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (leaf 131953610063926)) (.fork (leaf 138550679928886) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16912449603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 131954818023496)))) (.fork (.fork (leaf 138551887888456) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 138552290541646)))) (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 138552693194836) (.fork (leaf 131955757547606) (leaf 138552827412566)))))) (.fork (.fork (.fork (.fork (leaf 138554572243056) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2302091)))) (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2727947) (.fork (leaf 2891787) (leaf 2891915))))) (.fork (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507)))) (.fork (.fork (leaf 3530891) (.fork (leaf 3580043) (leaf 3678219))) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3776523)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 2236563)))) (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2531475) (.fork (leaf 2728083) (leaf 2891923))))) (.fork (.fork (.fork (leaf 3022995) (leaf 3088531)) (.fork (leaf 3121299) (.fork (leaf 3481747) (leaf 3580051)))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3776659) (.fork (leaf 3793043) (leaf 3842195)))))) (.fork (.fork (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 4169875) (.fork (leaf 18321965080) (leaf 20335231000)))) (.fork (.fork (leaf 20737884184) (leaf 20872101912)) (.fork (leaf 22348496920) (.fork (leaf 23690674200) (leaf 24764416024))))) (.fork (.fork (.fork (leaf 25301286936) (leaf 25569722392)) (.fork (leaf 25703940120) (.fork (leaf 28522512408) (leaf 28790947864)))) (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30133125144) (.fork (leaf 30669996056) (leaf 30938431512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31072649240) (leaf 31475302424)) (.fork (leaf 33354350616) (.fork (leaf 34159656984) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363))))) (.fork (.fork (.fork (leaf 2547747) (leaf 2727971)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3088419)))) (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243)))))) (.fork (.fork (.fork (.fork (leaf 3678371) (leaf 3743779)) (.fork (leaf 3743907) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4169891) (.fork (leaf 18322145326) (leaf 20738064430))))) (.fork (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 28522692654)))) (.fork (.fork (leaf 30133305390) (.fork (leaf 30670176302) (leaf 30938611758))) (.fork (leaf 33354530862) (.fork (leaf 18322194484) (leaf 18859065396))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22348726324) (leaf 23690903604)) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 28522741812)))) (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30670225460) (.fork (leaf 30938660916) (leaf 31072878644))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 18859081782) (.fork (leaf 22348742710) (leaf 23690919990)))) (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 28522758198) (.fork (leaf 30133370934) (leaf 30670241846)))))) (.fork (.fork (.fork (.fork (leaf 30938677302) (leaf 31072895030)) (.fork (leaf 33354596406) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2302019) (leaf 2302147)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2728003))))) (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 2891843) (.fork (leaf 2891971) (leaf 3022915)))) (.fork (.fork (leaf 3088451) (leaf 3088579)) (.fork (leaf 3481667) (.fork (leaf 3481795) (leaf 3530819))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3530947) (leaf 3579971)) (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3743811) (leaf 3743939)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3792963))))) (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 18322358344) (.fork (leaf 18859229256) (leaf 20335624264)))) (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 23691067464) (.fork (leaf 24764809288) (leaf 25301680200)))))) (.fork (.fork (.fork (.fork (leaf 25570115656) (leaf 25704333384)) (.fork (leaf 28522905672) (.fork (leaf 28791341128) (leaf 28925558856)))) (.fork (.fork (leaf 29328212040) (leaf 30133518408)) (.fork (leaf 30938824776) (.fork (leaf 33354743880) (leaf 34160050248))))) (.fork (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 20335657036) (.fork (leaf 20738310220) (leaf 23691100236)))) (.fork (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25704366156))) (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29328244812)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29462462540) (leaf 30133551180)) (.fork (leaf 30670422092) (.fork (leaf 33354776652) (leaf 34160083020)))) (.fork (.fork (leaf 18322407502) (leaf 18859278414)) (.fork (leaf 20335673422) (.fork (leaf 22348939342) (leaf 23691116622))))) (.fork (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 28522954830) (leaf 28925608014)))) (.fork (.fork (leaf 29328261198) (leaf 30133567566)) (.fork (leaf 30670438478) (.fork (leaf 30938873934) (leaf 31475744846)))))) (.fork (.fork (.fork (.fork (leaf 31609962574) (leaf 33354793038)) (.fork (leaf 34160099406) (.fork (leaf 18322456660) (leaf 18859327572)))) (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 25301778516) (.fork (leaf 28523003988) (leaf 29328310356))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 31073140820) (.fork (leaf 33354842196) (leaf 18322473046)))) (.fork (.fork (leaf 18859343958) (leaf 23691182166)) (.fork (leaf 24764923990) (.fork (leaf 28523020374) (leaf 28925673558))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30938939478) (leaf 33354858582)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20335951984)))) (.fork (.fork (leaf 20872822896) (leaf 22349217904)) (.fork (leaf 22886088816) (.fork (leaf 23020306544) (leaf 23691395184))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 26241532016)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 30939152496) (.fork (leaf 31073370224) (leaf 31476023408)))))) (.fork (.fork (.fork (.fork (leaf 31610241136) (leaf 32549765232)) (.fork (leaf 33355071600) (.fork (leaf 34160377968) (leaf 18322784380)))) (.fork (.fork (leaf 18859655292) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 22349316220) (leaf 23691493500))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 25704759420) (.fork (leaf 28523331708) (leaf 28791767164)))) (.fork (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 30133944444))) (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348547,513829190448619188720340998,29856974738307892275596510602104840,29856945013238511299420266272559114,2436488464164506157716462047246,244597423605448176702958263867608043539,186104251986542214742887145169368649749,297767842154853557047076814216054706322,1911588589766211018007340781721,2535586541190792238241093783706,186104251986542214890497141950568992923,305741587804228498985678562294759821468,186104251986539797038821883895200616605,204715715923834479875035254791665914016,180786690887054981592196098807461843105,22717804197570936019325552790081701,2795589178279578608743152335584827031729545696354209435817,43567507215594198805125342282715307,252573765135816230549585931142220648620,42512821916204311943080085215842479,252573765106100831984798803976665862328,3763488851832612090560235606285,2341300876828104719811335405163223560130878,4536095224758256227553485590869,32886730854116157514563312765433374896712696566105,36348583891762914624401709066096988,249914984625687904231195323970551976285,25151990491887668129870123727786335,329669314529127012267222960764056244576,1860286778979337699023613397704633458828628668697823185592589680883269537511281001,40161567950068951842328705229721964,20528264761449158454122476777116044,81853414246024852438840917217650106581740826431885,244597423605431251298329449129104019876,233962301564954213651349218352329396693,224371911358126585632603487375849686308477088692957543203929335024474577736176,37731538890772714102584645401508394087536499644601341627372826750169731656458058172001048729504041509617494692351]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 32654330998606181371815482244154041809364036064938683093307488057797372396393278321404359118250093103515070278955985644355539837318264021461089895935318427302965284721947390648650564280698549433854855566543669589384712825546401923909042525943943387665029352145588031698537148349988559302628058712038573012860095200775184506221625792578675227179422954695747818813218439365981311013738135331242194522109668626882415591135625160485816114249688097090067697815391548712560748744920771153269929311223592478043280678305401363622109026087326818696096334954612872439954410496678386876861554435717828476226186618258000920599076454097580906462008050384470279987916099418698793097172960932285902512347812593532837262335108951484007225861328787733416443278865886919701447980026895977765280561128628512205547591795644753181042128799049396546944533032216225988131780850425181284644113454581272922635767531463512590870964554479403702220508859733462677254060792299637519614625718343242103863723234773187266884488299255606489333601950879587363777541341497613409948794924044637028929835507476280006198812949922792669077552677866440994681174405546707389813054055523493702787740819056508072097939082538668882541525914970460457825123303889943312729204565481161295709821493128674867911773559471221643127437698587497702923474149706499894261089900846164997695760321539363421807637983523703616149020179890410270233379187397825203993309003272701721765636717133557255608659319848638083631502808025799692960076656659004195397459665764692856962989640568647648582388940462315401703806431797397049971365412984493258450924297995290272402575074985027867648491588498007929344353284386651997529047124947681189832682367055705318013871176178346560625442754210953130151465357938047037857480458177088595468106976150919252565479658201180382031278941872401096443143386949852670530586338484597272480030174356699593286454570721737873804219325369129504353865950006500876881559794710811992501429185918844786301725557214385693892426710608799450914801908299269580317900427104612969969228555702780558168472857455389797888149773568143275005743008326223867379058169989472919921888918248034667049312138219088968128734503585572288186193974016114388284946221272306321440091947828690537350229107831685900148976580839042728001977160687865336043135200475348407958105176534224503011449302669298266021710315985651710723157611092377148849674838320479504077238772719498111155494952536942771619053735028127234214965319290250610833700525535716161392995834048703958677499812036284352116233264686046931941550149521102091930242329670124153596071476586110327739006231681504095785418403486106546011789693566694292039643521781329232774865709211505982138377783935045420018977179615551574692844184551893959462776502344794221930491709059192584123691517337786330111124001992258276779794439495712702041315271889226534462613654481320391308645841417694926789899243293634961538253941067526314008306976689947348935713829339363686909958526637185624257350868442)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [204715716399240931661029344854877541012,13738239170499473369203402596375472641592136341,43567269502090665129625028923593368,252573765581478272060221599536183153306,180786691055414826934773596026428461723,180786691055414826935007800800579949213,22717804196366732980586532435137183,79197606561,281811994949073091083036218040371122850,34400878286054996355003299541553829,139864740518,140940972711,145237709480,143085245097,3644650234838908657026756776620,19473153499449085832813181545222830,281815159004971260743622292214492959408,3644650234838908665822849798833,41216362200273177183272971102196404,337644682622678749505226878858565653174,24989711405599679413259709092336312,35569088025425112076986,233962301564954217193286210091148645055,42269670743487100654289191162680001,29856974738307892383682901658997442,146314007238,139865002695,149533528776,22636298247152283683908251917816523,3347527697054309484932488565452,146311647950,281811264772426257750606996552715342544,142013272785,3644632100508856551023087981266,16227651028448488187694398508831444,142011241173,3288099320137791868688260272854,3288099321908733349556975440599,3723878398533872701730916635354,30506011848043778176203174583112412,2991094064391856910206391096030,3268289863133344097525284803295,10397551317006367000822953176407099044461141174114772587237,233962301564917945434128989302559871718,303083537579696611855188474320744878833,249914984615784383621548223609961157363,249914984615784381850534671952799077109,2206991148294064896001969964121238533673771585601999573753,249914984595977343288003923809345999611,34401264525765547754731697400451838,26936109646286007343011323707790080,186104252075671479867369263687937561345,43162096766047774152942870219264770,186104251986539797038821883895201075971,751328401830199965595201289394025873053751355124290308,244597423605431251298635693903765213957,220668398865760987745790957904384791303,43242750948432238402841872903017225,253903155380969617994779996593158066955,29858083935000943687662457752916749,3208861485626584720714412200718,281816538773338266188432059822844941071,7963589436819726333561874832306655485673844631841344409889164380198021711831521301744177584907080605999665937,904925508408314674208023088679020850717303531658598546538562066371510648297278169429531092524244129649428,8550725082513184640546679762464438795303115998883908931555625806590468940231178718862979390232990913612845846,951960148361183572062303467825385784783717920403026184675845644882304381364399240944659448909959021040407,3723878398533908730527130325786,29856945013239396743135804331037467,22068687928586473165191941049422620,29856964834787577866453521574302494,297767842154862020708585894520412967712,29856945013238511299349896722158369,244597423605431250413191978365706736421,309095864624435810218684685787351118047544415235521303478112968355511714189565641705588300149397892493069770303836967,4912455596463784758257670165289,2341300878207387803441047987334787848639277,2911758289621937579575088452398,4437082994599965164110731023153,309093609840049571825723579040772730819312709901672696648869110224833796047770400448704372389594924391889220963242803,180786691213871151963536491380830638900,140939268917,311059879228909325849004238567654429494,34887794776707811614253449079100216,4536095224758220198756466627385,41657524977320113908159717963498964063937754141502,253903155380969617994779996591278756671,42594189297145527381072347183256385,281815565128544398711162796566763541315,35374632025900666463176820036080453,110464539600624351032465068552357137545677379291003079419674802039324235645146783195147964413087159110,2504646385162247045344412018594736892187465,110464539600624351032465062219535370374100009502910347046271046057065699627270786034059810256548107082,4912455596463820795857493037899,244587769029903480873579303445681705806,329669314529129430118844100839923422032,1916619174338915858696245878534242788873042,29856974723800339286011030179058515,1247606453961518718921424203253246832428007863171608022523987018789450249582508062827946923565137633842004,22068687921332918247504166001185625,44542568424457712653901311507501915,200727545010123037155373195676716569436,206045106198739534249954757431967028062,2753282619418823563321563878239,1660153717589941881812979565310636661956065173125544509168806544631148525782537075,41945152189828673927506035142103927,220668399459952862018772237913366631289,4555904682500627811459051950970,30830530399281991810323858977592189,30830976061325863755319075577107328,30830976061325863755319076650914691,22068856289649153511788581906420613,1312286334401572154756402450942347593913225,40242687689799242288995239051301772,30506011848044368562085525836174221,19310914114291507199118939268060048,34400779250852148744550678072136594,202658685514545863191027071792427137211664365700318321282701672194888115295133,200727545010068633427437175704557556639,1229688496024096285236964665008699278203034699193730826244787105981739914613066775264899903618964776915873,1393924860095964972515950485743240315933602,30830530399284353119650679734309796,4605853704214234000747864329815769109208652808075512620802980808740181648173973577257325161678749299898422183,2911758290802529200292499755944,30506011848043777671793419247850409,24502874146735860711267074377716650,5556157812406466560071081202604,249905249059177049409469909313231000494,2532098546198797268204897080354243509935891138645130610293235474205414754724558503837233121425346190155451214783529980850,244597423595537402833757533893366813619,934042190056626141379140054151181566491929517372485927558634085333375150850803204029672899233398325875637,380176407275923842260080016913644009504578146004177848,289791419692923541869961864077247124410,256314707179094535448564667,281815158995077412869076046160164295612,30506011848043778158188776342066111,206045106109543777467506061348937241537,34401264537855543892709526683784132,42674843479529991630971349867008966,42837340469862738669863241236419531,42999599746691952033254819246707660,5288608002524141692161372787661,43325088925135300701670400370545614,42675318935560134062768136188400591,43486615319706200879726026239841232,1249846198703696523131981645533815276706129508668842672058887007890414041453688223773327801058409240957907,1231928240766274089447522107289267722481156344690965475779687095082703706484246936210280781112236384031700,1227448751281918492962164992905647766925865077510225016630532657559631885975404287874567850851978858042325,1236407730250629709804394762027921544038351659499163614770132613963487053460124931656091360825065286505430,44461359499843887198057040104985559,45110396607160740651623352146138072,44623618776673100561448618115273689,45110475893359959425771834543510490,45434994447018386152554990564086747,138791064540,138791326685,138792375262,138790015967,138790278112,138790802401,138791982050,138793685987,41944676733798531495709248820712420,41944914447302065171209562179834853,139867362278,139863430119,139863954408,139865723881,139865789418,139866313707,139867100140,42269195287456958222492404841288685,42269433000960491897992718200411118,145237447663,145239020528,145237971953,145238627314,1211770538086673851552505126764151723978061535215853629965587193174029579643625487701852883672791919989747,1211770538086673863488262896941668656979013559029582469886232733852885342877143161256901708399077608231924,146310075381,146310599670,146312434679,1220729517055385068394734895886425501090548117204792228105187149577884747128346131483376393645878348452856,140937827321,140940448762,42593713841115384949275560861864955,142011307004,142013010941,142013207550,142014190591]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 488488276885695017037219738294018578730135461945127952685327512694432994277423703349436334818562028826684087544004683888662026832689737070028183885194512830370745394594213946937431935323298567649791690171755648065681781549797580173679622908102835080864602205740171165135535393392377218070293196486463787409548747397227890234335684956109710378145569528210944111631213160577918976076903262168066415391493747414373425472767386184923319965505287796123697580765031754796960495609976812987170740119595476743401288324957053588597769214740182437635439996597692782383138428072372860839730350173407586916362312174396730218681936500226280392819328544230880101922543160286028453425338429137237779062562820635750999371363286983644822335294893691733036555158725507021244549137844670391377023839043740662859195139433042732577100669668570049531879029560921650151170005538606549243554015014444779851193184339361530177778153333768836145385856105149166174718359300194661804832101294537091389962126588550320154279487822308993563135345106867083661056191972791726210480428627181869131799310031108080968500958998410656815690082826860298359813720353043059688888273891513570756685435886875041397147983176630516753054554813200418009599108493501262584304252633025054124942717864204627141670966261983902538109622647416389241093632269616779236699798033789244952174371804416562117517527974421843272626906820704852824279931854233081250753349736573196559002935341813406966000078860272498669746982472890500992265138536014296052795588620610991764676474645085094860023932127388289706224273677457267662784720855288471860927231260648637022382405840567777323419834700826895156343171478625087866589022366099352672329380493031334953958624389357907096934754939418957083020645172044012111884295964270471872474247492999952445939324303696296429124607178975478424019646193242160123790405758155509755915743094068502711613790788712033296806651245029892826471121379932783674592972879687044537521418593994610662099052631531730553196164115879492040665033652774804543091981085305480291883286305761637792434519365263688311313072538497008817922177044051036402814617012919728789038276664402191375487860578629196565497785621649262164739997119518321830225796134713857584854197987052770681853267267811794751294465898733142450130709135368664622143092771316237283686190280363115211636649172328903310944406899039061617604529927499844691870446371452576530909057586834527686284238320204043469853703314156423802305733835285796589620781441770479585793445712090631180040169224528927271332909878052349934520976915978082014210566785488822068387221296024552922344311447417855786935732365743573177584240919572066418193592159182948995859872067952997225947849238711232621376508306594114733334219181768830416686400939831903446140588006497606467309453612007331878985468472337668279461262272905037404437409673890944078947612882436385923047821201186654776658351183410896690032798807556899468930162104434866093128717299008553841966507695360759262987895530590950278632470245414765167888616277940744237333979396334091464150522522157958709538685843114543863654261730216237688559306018696376299190315349311990245187616067786561361174713169202376793653702766726097258328628499575105404008382995730531211810203091283283955653205716252065253831353097912889263047188650699284592426229369074592682813098261763548510871998356488546603416837016712534318849952480170523358819649785913864392154645398260186041405064099751950658460067399901428005453594225753627878738678782503628973013963282152149836317999821793224728616612582688456829584595256503253431071826497715886611033596966648451166450469449772453389718747927741984386608838121767874202229)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [142014452736,42918232394773811676058716882441217,42918707850803954107855503203832834,143087670275,143085310980,143085048837,143084983302,143085179911,143086752776,143086949385,143087014922,143087211531,143087277068,43242988661935772078342186262139917,144159052814,144159904783,144158790672,144158725137,144158987282,144159511571,5318318563466990818758951769109,43568477840379120746757767385977878,147385390103,147384996888,147386045465,147386569754,148461098012,1238647474992807502079194434130973055315521281182669424384387062385595082097787419046423413592051205379101,44867007691916920606535985130705950,149532218399,150607008801,150606222370,150605960227,1256565432930229935763653972375520609540494445160546620663586975193305417067228706609470433538224062305316,42269848960903835281478738002482213,42837994143311386508185462827783206,8762595218031459531729811590747176,42269611266746657269405941041075241,43567685481380364176538565123380266,44217594224227918884573400583509035,44542112777886345611356556604085292,45191149885203199064922868645237805,159523424806761728873311335728447427630,43812183745658419133560577319638063,43812342201985809133755960339600432,45110416416619516040888584421905457,19148456740462739700920826275927090,156865131292377609901809105535169205299,167501875925639862725580610421598852148,156864157617870763629943435240900662325,45435014256477161523720047385777206,162185288936490540856786329507153974327,40242836246231619887554211526120504,972117851174282999702377298865558530966045485879175990072727447711643453552683510720059886852565452821561,26286993318058866233089087030531130,26936753373896771997326899487872059,110464539600624349878909068442263287441077091266918767888008064742616045934726339041690807192095134780,37159692081219635016118158491751485,1043789682923972734441733369441459703182227302056536971580416356522014628208575975920183669886165415203902,5031294213900534324130001359935,30830976061325863755319075576124480,3644646608061341711345616720961,37159692081219339868212979138925634,2614616411533125862831633339459,4437086614293784211702045217860,4437010451524426632295009489989,30830500683885788332523516058833990,3723878398533908730527935632455,3723878398533872701730916668488,3723878398533908756916214699081,5070913132336882697309109883978,4952064843050818288247934424139,3723869935610413541557664486476,3763492480381300689683561190477,3723878398533908756920510714958,3644650234838872628229737813071,2674044787859293618926168249424,4912455596463784758257938601041,29856974740725743914825768683082834,3941811461496542637806823085139,4674761435005335321266384278612,2753282622960706511864854680661,2733473164185317259833700914262,3723878398533908756920509666391,3446574989898129970780940670040,5031297842006212819711761978457,215350837716757361801984392577199215706,3565402728330794740662689600603,3288099321908733349558586053724,4555885338949590164649665762397,4555904681762703998716461061214,4555904683533645479585176228959,4912455596463820795851050587232,4912437462133768681051288769633,4892646137688395506226247963746,280485769175771770241790212776003834979,4120135273887592216790255015012,4892646137836059539611007259749,4714346501600092891192249685094,3684259480983130226464554357863,4437086614293820249297305212008,4437086614293820249295157204073,3644650234838908665829293298794,4555904683533591429792578016363,4555904683533645479586786841708,4555904683533645479586788676717,4496476307207549781085215986798,28559851264043388645279596993844335,28559851265248772635984480359683184,3644649025913053013600563106929,26936159182022499016046890506032242,281816538773338265745710202053815702643,29856974723800339592255804840252532,36348613544294680262278551577203829,29856974723799454148540266781774966,305742966938750860027394045238614332535,29856964829951874714095794441852024,160191202929879413422214153419522577529,41216391921713714539212265485669498,34401264525766285732600836907078779,30506001937269170889557269914817660,30507200268063640538086415674381437,30506001937267399876005612752737406,233962301555043439782256570371100021887,1269232338501753784280145374108639786889889920920589440,30506011848043777960030392737830017,35374939035030261663501614721930372,233962301564954213651403246153889748102,5110351897358949323736796632199,305893210506090148587639944,2896650335649181557428597256690425469670537,281815240302981611722361493741374805130,30506011848043778176203183173145739,29856964820279139505146324918506637,303082807254490927556011996220332709006,2896563935180329289225474785376220488995983,28559851377683448706738262461387920,247859458934640286225929361,10348678368097500151653711845549309515910616213,303082807254493345407687254291807212694,2373934754001716723890069802263060590236823,2351393827863077025161420201134691711919376972195020955274664243986584846953954351090889038991494822767353572068802914701719634023580,303081509170366728758077727072353260701,37321971167508361692587715123877022,372202987712335879953086845153663128737,36347989618887365047954577283880099,36347989618887069809970807240135845,2308629782974481707271758689476028361086118,163707095676245912167820605346989001079831575925930,477672408143860316889944025238354156635421260444983443842650899658587228017839,250277310609898342131176624,9278237151391297866082677175252376189745763508,20852803089497918953925953926730933,36347989610424589072672802137445558,30830976061325863755319075576911032,2482854357028809491624550767290437089891513,2308634438761110740619450533882883411809466,2532102240136878233943384661657628261167097068272584264775227028482754789742864373562578103685206933807441955175337661639,1211770538086673855033828638253033772742555370704963721434135656947930922289195307850013609309148951975113,183031464751641103536660631728175420662917198118227765445862597987239765235174267989103828,10348662031881456444280855672615548854949647574,5457542364489197311426801150685553001543933534180144990922047207142152271291687866965907611857066199152548115929679107290,3409259274350120317521708863394837120755597075947071238920182200103851328826774749,918486200310886693045332475828344931051437376360813376965854887703363604249636176693310269964695147442717972224112345032604029379078804290950308838273815802,112125117666099760389216204316115114600884242579463985134448390762723102411272109173572976628276049855544214676384701920849845095632261128131048340821335,674797388320609434632739372693866907290506661207922501778925342234613494083738782085477908257042468439284426517616022,1382959088455384725781412430739870888331647131744343488,21238955092238545468680391781302354578688781920136135631311261590534405335403486038330727634496022784931493397860919965488598,7602057936872654852432700430013319804888357645171176871386,33672046141111130295708372572643450126752617431293749552443303260805262615547059841531396485737191187999038215671,15220260347666988725055254624003762134294392117508206242835791108461741826871997808213730737329663]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7641686148340005106148598537410307156429952660747849879545343697540545062133337079854096612244221515466678548957877221660762017327497021533456177348221001722675371502558706722110449444726861197753573763440030648801195456310861599321407489611556288720263974638900870185522199611526307249408113162874413509331694196981418872738644733423523200379718543266922181323748914689120239667169209636985762359654619146408749366688996206149775344639994632377309820972158216796804293239719258757320615204901896311267987033062645665976144333978585204756979248234111709397289128611381552887132981434719326380283864989561776260924599452063178950498276542719772216310370318160304246616356103272284599205838115027162066116497360541963122837892498882535619561026848057291463786598289654130263643527156846480407447564904757015262076238499191526361842514473343400889701806063617953536730759014845385190252100846746039611172758111987796344962703376149892708408363233794742093393740794844401321853906841843243245854119258128093493561396612591261523253413821845808677870172415606404575071738086476562319170191837268175094904254050610103401430438888359126114352835580504632365554927492167581573543745057294492553230401528106044819444936415810090876547304280160487535130994640594386947302756223735252310757313747223754969048366446608771827287711875686557798002101641893322894866946233146930836595969485587793401397538900164893718109922589744676060935632605671026962963809770112267722438265053818777430695953449849560226562475372793130041439577864960318774588228335427092121221901970386780321974829515836704144789840775396496503241570567641374160892861712995967624136234202651994094007712987975888689990687100459648492594267058467157721103652778532294615585362358508012650018428180390826749712110875333126991644291712279262788797839030536708225829851084320835124654783902343420553675567565340970638495857480171599421507188800472496604012506930828430402086095720691302456153340799185660627396402795634848057903292181322872119931148607894165907475873566482151693402458078557550229339081696821479982863369943489238869943332148398761130113214934053861685462293258111197533812427833108848784895845686059483249048190191318273526376942449890699819401049768106670776307828859136790302287664408054268324847443696541500617600045047789496987678969723193141156962910294470774465293569756612944956631369237858848614324550014106271107374022032810082918375608317914028087995244301315409737038263813630905859353700551735951588481587295124614522958627388900113810337718839738232114447126502871208603680247552689388549384805255192069972740645361578332051574035188774443670066489476498397903942005185437692138619037252161413378526993601751549094839038856998860913766138394349469264656439583661039029467850413853507840591841876627431589173690430209356523145989623528790539099623806217563875340217322019321338495845879758209010089436186008025914369783193890963527146037633720849452283453759376006938225163609684956672983457826869169166146331129098001604573715218168537439875940987780905088330829239479578359918807555253660538686186896108135865867334173120374391965411881881969603848986078378230115826912190375629666372526413151596869782324119325043096376547307093459108499481188408581521777995053775901999454467784851224662478573714307217008039293416625323231601243679101527522966896655246278679058932882510538960603111507294676421472612300535302129108678007028541356891179210)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1392037250704637441171290415795734956638165633750592792243144440811638825305777904438899005624155063740202033040926254991344979252747,10526991761581476664217489740557154472365397608,694482567482668880801899950813264070114557288252184388,6039725808041647877339544130109907239223564864956371170596897389025173,316485544778872436820568903799222733075024100003500596452927534685580871527732083718009090709158233746928337581873074,1425324181534278332344088505271572110477642935218032877020341464342639900634152395246791923997429151034557746120537492045850734598143]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 23194768235087233450829879810083623351147666533419799288364386588560122463040690864925176975066192241417625287492870358585951306533402028268498986107179748728180420196944304226388216232289565941146518707745935929758025454531592941885251927700823491301283443222018610478132804884832829382697817473650520976335740802993148332566079723249543885079444575474874073087850844794539963018982297736159801572208618935885855255684655714498594668950769434237601358418652342420738387991973241863290050558648369493113847516026653781108326596411174172402908901955518922837573146356819900366271107468441018876721996771846600143977275380056854105147096701969636897393317793941256551336498022841094528450214490247783219293488961054364901789035761586042417880064319045093576563415047728179622703019261099352447082152239195714139900807733231313284396248525849935718992783437308411651536164401491623223939999045537398975282803471803255657221828572628653407165152329343818720385007940759096736379002869067114699036659125172181417004285246209762658732217079777191084874211941763876375474876666024795509806023503891439084974646767524480533044212600435745192859267966105559653925490350116104430823906275475161965309220832576402502267235743062057600884984077787731950608626689590633785257210277828192514973804296853528988862826761741928985525581012264766095675499576849944318636468970231363677449485108360877660803643788466030480783925343203555052386864254830623337856357792936251256724173236457675155351635086928904044973493750481861738338889030913104529977416796063465456350150961434289360345661051973019869320257625752478451483966374137154320470964530871878576417724136364749027469113020007504207702537587394634915971991368878894231343769038024010948300093243499079821720457510797121120727342267460358476071820338533164302913092062816497265063579080156993323323158795001022550624463060014407159084703125273176017416851840824838182727398848208310496727591579933879351641217943371250963700091597129243643588255952250555785681063003858312106488226520844464647371842921956981426576163874076544371541424460453685845497060935183825645064074571875042086750556253146258088326180424657957109213427075633852921280024637492764452521300646596879465741865680122962361107199536229922426054733085440782551633453616104578959446428268011690477197677690658959504679956507240485490163950898722069915320698194074989859790032738265348753987892172708934499992563408386123310610346103493490026344549455078770672329229483448177948636402626661826119513899299948494166385001866532372745721124644543346335661571496032211659498301841706129956456625533409814191323833130825760224526355311054593997645164171346775901002369837518967908214022204659592528404341)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [157130338340923956260304210153492876997173915687001,1481023850745307100354381416260042961983605,1101580559825538052023627637069929890192535368644171894,29856974723800339718400574065514641,30506011840787714159041206554368152,9278237154050159505844581954468469255332173978,4716002118272668671914471742499208890062129052856177939404143674347248914232500809607092017497429334133151904,303082807244587407241764982834264807593,37321812696675042520708286523021483,303081428020921273522829946884962130092,37321812696675042628810070742702254,372203474579307724337596985681841821872,21238985382532012024680042933453771202233849832571868602060968341866231605298296544798260721181825378456044877371225294346423,307070978079099702552187103370159823033,3479275619725248328983523385117586881175984316,10616287311809095625144310778086313423119587545,4716002118272668671914471742499208890062129062730008850439218386886541054498645091194358963790029046201555398,4716002118272668671914471742499208890062129052856177939404143674347248917556868873284015406664079608916318686,244591987919657472651178308204752181727,128111097497952976112218243086810139094439849242136983422121518462245360575270362789126522121211718005928353139676724037088539765803410992356373831287828342469009581524359365659523160119286271]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1132522744911626107403067224948792139133990979314460079910452073650084639017382257533121401555337889688328422126870755941079637013324734073730534100196116879447022119944736231070506785201124255311004649224129230420216142785078797218964990719836527622374000790758298935674602315613528036439740669660702873819540101731288666496697662527393739741055822415636126671764587034261830993818760321389585654960909780420841937378952330812011077562982526540917275371172733810475116979501502655201488827315157039107418474874479438367138446567178691124857410802497360731668479882216624633924692718355078495611322701993933454811482432610694347782980096195925175693625562941986034016539393132854383297278447333879507927618246146624527069806849761911269847007314142193910256466786163591674539121590508537031045599929399296248040650200345823433723812613374585169589034151209814133691911730770419294072243125577420287299128998829406485392751968696444432851810019830902481857711812725463330956073749131608218219870029518722925401809445956359479374213933114329312794318350255548314071039644489401210500029154099393562611232499677593518637604667966100955652834320053964361403090087684776218060695259184279844738290358780342899017249062637247498910049296554172146218573250665441450777639771442799653138106361921935955434553408501695451122029718792432504296488134436512250478818334086594466739341143106193242177000476603352273511395978742245760773118980121454610263259975556251049668491816654506545022735594960907023418537450869669925134907458222166504644075994802839480375461687010469477465427725256759366761544213959034760089837448420225262468920913293493603079168163940371155803250403200186197287253127467642969603475689267285212204963869912765608583686916066227595215573118844353015597240848596620794701387708069276049830091302900398993607334797162191401075887451170302548827135549302913042669368107451701073791477140908880378025772413688291005832235644307361427144213188101249717295760909855645678699516786592579380977437428433745405380894176574914618807810158951613102154328557620936408611570771157640358573322208572335899769122469045794860872236972124207717353244877914553176355730551644447330532008999932465835392748701479223098160760414403393672782023040751689115903515447005640878681729749419846748879177476758942190500503468291510133664871982191941210934090644937575947797502535770730808571084742335496558959285625287324204203168744026629659676935478226068655930480933630394933721150346046063912242651988266258124004247179575988751309037180156320240453772415912719952794185917203569947872551418099352165923569465106633951830250038694894127032604626432788828918973180376580945559232397929493824033187000508080189311553863988918784473798488333872006846554937138936619523044201769332247344)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [253903155390880393487528392234463107694,353584951541336113086410922290035366514,36348613544294680244246560344676979,30506011848043777960030392469330549,36348613544294975356125141701794423,233962301564954217193286221088143973023,2341280274929994897358997897899396608465568,3644650234838800511252675730083,309094060815282869653918100629180115958971086260391920201810970972340668301337707987943496267742454852960347729533605,233962301564954213651349218352329398950,3049098175319011596558681878287285693029031,8141604095638547892120304075643675190909192072249525738159,3211666673355196804509224523548354820213676721,28559851265248772599960081387231923,26286993318060046824709804441836214,36997412994932088985341109347818168,3288099320875715681430851164857,43486476661956663344217073532377786,34238985495089327422093531833014971,37159860451945310204367207345003197,233962301564951795799709984695933475519,372203474559489802933572223882201471682,233962301564954217783582020451196476101,37322139518890485843187749662104263,281815159173344405303593612030386641623,303082807254484882779267842521732225753,35957838158070603951602345933139628638858858880046782633810657,269408099156990343750078204944663368059641247310125794,3666789717468756055520180534594975302442822852179804280407148453796582,200728924837970407901520284693912001255,562238001002787444216816878717358535856588688740457473590891528505255827216267844189073063475185107180264,4642603436764907539172702470869138096034576824155384437467510062314388070515245221729246931618621054844508906,37484250253795169763518807280130796,353595011675925481313622101479824366317,47489730822237565450709589855320293242477733425583309436134607643176475380,37321971167507623768772758745553653,110464539600624351032465062219535437773966677379509833713808763606142383720131842385491013015573732086,10073608159429396797180216741868186230517993756121832797907645352992050253179383761019958200233251748895103735,45369565799920513837733983339785530435876500637611477352364840177528310411592193256308426659184061717611855049571410672458488,29856905399157254167244872430820092,36348613544294680244259755021212413,41216391921714895419063365491628807,303082807244587407241764982818158680877,30506011848043777833923005833190190,233962301564946960096377471987784620892,30506011840789780518643240049318749,36997412993724048717548217946086242,30830530399284353209722672281721785,1341088528850454624851922871694451445262287181683366844,1677031148742631301095789977472634523884478,36348613544294532688325962169228224,19983776343620637429534239497645663155725278148,40242836246231619437187652528806854,337644682622688423272516633379289799625,88431287059663199561875624992787363496949429115850,11330096293040006539402480719477573655202962387,3723877189607836898926196956116,69453588510942876296872773207780735399345108177728149372683174772397582236763752350482043970911312856,156864157617870762744337563727712852954,44866938387828230500183356050054107,20446392229639536091701734535633885,2703965711783543760327469997024,233962301535226727747097546739365714913,245263012109722632767888566563999063012,446096283949101959950212071,353583896776798888393265819896591227881,11683460271360928952060639893887980,37484091780545179634014868556159981,52093929536524157819889,2337505251030925999026462628852,236968727547448260767086522290024252662352056466834517009813838841,28559851264039846780347651235781627,289791500574969112473386972039515610108,22068687926168621525962682699881469,2824648595312893696035999448032875740636540377163539224066955303014687400072582603543731596640529774973350419052321938431]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 111585983320256558619213467897207393625301495839284249067764240211687828652784953121882885099769021248763332942734240391695979302147472240334342289088207634715850866672830771340723265380361933142688903706663769803061698994960120655513624534715019812188711238213565828514715738173592110602948156939097583653461163346028117944046760303877478874700407673634561148850542990642706599793095407829603823721217330439132908034153485847710787854206483731278589055924276217751788793262577189548833932656014741539871641721232234365985749741935856001195202742257754746345034380876458098386667150681500811906494051526616315712195451356872154970745809477553469871068123683173533471238625521479858503258270715008404705776345978562888118247169420780093222479846910681623772931919634046317939352749831093809275701869926781809765711684684372120775375276655225600284208790668613450949056258038315328985640061458559805557662436844638796544566613439902925553435897792804740178111285362747107067918192301665356937104526019103956719958391342203719565311539954831938222775256349246152083067589298969760834961542919779400106670442188079969466547832824472679054329387330416197751826120908180108386680364861117087864015992248157319953347174085376565826967718602172595268224082021829128901656446286585209999709777332078345570264404454572875119008508104712621538866985471310235342220360337917002376887949487299732427065761952216371504180681788410131032726519431361893254773278833047274437140596745567393404110199559930075445209729487260778436904643392572080017006751654241564431512267589511051236696109373121569750182030910834836016981436059979269680605207305111888419234230431253101628370946398014987479942606497016709205225176415239945607736848622259183258536240062166205336630888532425888129990515116616689573134800724456133929520878851875110501780098082988426134894306437658093590666837188859038842436527606630220732168899545934621387690106705791386038786455271230066869075443302133613909044982648159913755832240525680585804960009624966062333037478260011342798870190195833381374948591158115284094741216526886136047967413610241729856656157099992478455280053174603750008947691948468669863215204038812346076308108408566576121815269335270445258490512032801910437932140886764951147800142653511213638636115389029360505130820209804204524830931383979297528969884616990955396543005603460890651686095138646133480779815775522245116784816292350768131454569482284016550711664297812130364948594691554648349472219478506204601051664158361872576427545834779966152887389010567716464769591819676185796822632634988610808937843771954413757113811276856157750216474443794340541401219476038528877435085067101766574063813714998016193897121973866174305026797922901214703192470264306384578089664351498471000058745904930654121240529322354460488261623512836383755860830177924445042799514256552348125986807256552110039087390943477472570700992625050602030593673378617111826671593255159623481382325063176454115361485416956245935878806821390748864005491115922347423904083249807516771407267538341205071268548756788647683414514208172)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [269408099157023010857464874322448136472502234062625793,337644682622696886934710375181049502722,3644641772358171363418626857988,29857420391886331842123347839523846,3836087548218650282393803440915119821295819784,285803329829580036330057194135986019338,36347989618887069809970807240137740,121319087369427989526499044688662689905019254316046,5538237673179413213813348813791659230592218067483888958957573122485559582003709502479191639291462942309999067799463500818,289786957275600186021736869247859727380,5538237673179413204853548858438307724813748396164017110747658311513270988795161549132238131650211371370798471030570589206,204715715923878005484186006542571314199,993845963730354090201080174089524756296421469681982490,204715715884256666982841400419165543452,303083537579696611560004540344373091357,40242687689799242252957645939317791,30506011840789780536655439535545376,281815159094115033863437595624881789987,281815159094115033863545688613008448548,10794834846150292915268020629002363708123716645,30506011845625926320801133582130215,1644360053834293268931615558167771929418793,22068687852419423748623281525496875,281816538773349146078086733716388060204,34400957516636542958292661924273197,344805736732530968754394463871200651933171432759221096687860754762533986578201570404490089989124980761140161570511919,198364101591735241746351997301760425025692079226441916408808634787553781697804754159181564280303799903404580511753144009280864236746131479604,354244615769565360657607717522465987638,24214367870084868377240234045625051883019052639946522999122147801215061242407806904196968295935522449146066957001116212070417997649517624,2824648595312893696035999448032875740636540377163539224066955303014687397514687042154665872835570298070427970909759446073,36348613544293647100473243922865211,2308629782974481707271758689410057663421500,114632280552881327955069894634114523168548230320208131710321319142871031101658141504059679619468966693651255068395305967923241678575375588414,3723877189608053087101741964352,372203474579310141894088338353777876034,907165253150492478916692976606843302153517747591941293219188675442953885163123599130053544587853352246339,37731153544926285810213679107737339301406045810484360376208012267457775035285042812246128157045471918931910433860,3723869935610413561348873788486,139939169689905551609910315272132857350492178801283484202613161307566413091755381129575329050524802691937213154527453620701014370258524413004,329669314529122173022133540928552868941,2824648595312893696035999448032875740636540377163539224066955303014684404359333788472135937395383755401963403494138420306,353584464694173729691511836379152718932,3763488853013491957046961413205,353584464743682867896637870471059151958,3723878398533908730527935536216,30506011848043778176200975827377241,353584951580955029456525739244800515163,206045106139284562441307294615890336861,252563705030939839788697532302248221790,186104252313394660267135303733100158048,206045106198746787804854419809362549858,12163153803728328577565910284213938512085850501961129139301,2824648595312893696035999448032875740636540377163539224066955303014687397514687036710148002100554882361286346822115236969,1478787559276519573149609397178592657294906969326820458,37321961263987309521768161523145836,522114313347518443003813726495464916894487433505632322671395819652991058923391101519662226090885790370855827286367350,24503042582760059558288850816506999,37731153544928747268351621252071757975884220460048876775033027300086935232287291476217629181866971687921400257657,200728924837970407902619165202551577722,2824648595312893696035999448032875740636540377163539224066955303014687397514686982261645575674307475485122789634620890235,37731153544921364462630712527542607717068129029972078365245471473503760228696896120840592755932251946185446759550,30506011848044368562078928765492352,289786957275600183955413381805773593730,34401264526974473574346300805323907,30505942512520507894569973748374660,34400878286054996354937320522390661,350936555684355638941192705867319155847,40242836260739172552926703639764104,29856974740725743986942745207381132,41216391921714895004714603023604877,23139521292803225157926907478285318067294538769723713323556497842296319187383465290315352206630941820113233229559441230240914,344805736732530968754394463871200651933171432759221096687860754762535082704429570575520736424077960397310398142979221,4437086614293820233901189405846,180789044280397931634582743388680101016,372202663164052316589805480618274987162,29856964829951874786153388748283035,40242836246230733993472114470329500,22717804256813466701143979221195933,36348583891762914624417102766185633,4555904683533627465186666749091,305742318060122840006759277675078360229,348267877318712142683245419468543040679,1227448751281918492962165029968163021698758842085817617309510682115300622108366462795290036182418735602857,29856826167367962137818615895334059,2308629782568744379888528384419723834825900,353583896776796470836774495817057770670,289791500574969112473224703885473127600,303083537579696610674488624275496639666,2824648595312893696035999448032875740636540377163539224066955303014684404359333788472135937395383755401963403494138420404,180786690570106061398862620982075694261,346274602856122751956330644648507907254,41468604950067456089275,290171713245603732843437244,233962301564917944991317048532981882046,455767690506018993347861697,2703702151933648721566110948546,14585809184613558846056367389388349630825933921401462443801239734637198185490873066965536994335941,1756049853515133487040018811565013350662359365234235858252299402714117310736016418062609784009,167502038204720104756529083238304881867,116206072753179756241191628688746604945794758000065453883776462430522792820059170810363631955966270669,29856964820279730161315023364267215,233962301555033768375591571344690519248,36997412994932088985209150772518097,29856964820279139865504664390114514,29856964820280025435358374872521939,244591987909753951450929009756027133140,2824648595312893696035999448032875740636540377163539224066955303014687400072582603543731596640529774973422478847799041241,36347989616469661018706706166717730,29857420400348812579478538015907112,30506011848043777960030392468413747,2562387610756998405076790528594183574887639170640715138424241365673235511037126963977366045941090832478331032192065576262,206045106109543777467506034965490146764,233962301564951795799818071074105236949,5877966123618708124673483716254079953046857996860332274122132233690582,157130338172143902267518732275659071711016882806232,30506011848043777960050183677713881,281815159004980933183323050765439999450,34401264537855543892709500912967131,233962301564954213651331188547771997662,37484250236870208162690051349093855,30506011845625926320820924791430624,3723877189607710771739761483233,291385510933387976976375266,249905249059177049409469909313231003107,1916619174420104949668499079423309298802149,1125555034958903081459006427133241683011721240740109799,4660951425692828042000396870974515903460980693768297030321183370095814488225887244139658450369117724212305384,249905005610828589575067463879359110634,34400789148326948359692400328973803,904040344814216246511890287541567807235314452946689516,2901971893439053865579837921443282954591736,2582562669242502894328458771475347796142930834672424130855192358616534216033615950328883653736810325388326650637021453818,170160738001190514207732776880050675199]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 11828195320060368245929521757164612734014757266151011279596592454821559960172746549399163006893120109147152506068568518393186727308237720403474604563134110072206916063173426962217013584133831799197915054609634419336604598178813864605144164094328964519116038724893952826879702814962171729366563710037268221603409989726764226833496480260113931745843445606229922056541551416337959753906075838443791236096330824781591191648140879837876154790100257095192620272104219823934104806271975291652648671290680037635140548483686553147124341606992198379884877686305913825405354069981037877991113743498997543657204139803232804960503256771194058940469212274290368978850103779240678568980866386180582946957516647454383616950877138909433242512387741559599115540906788557158000684532629864853553484329024102179424398800531953895743483055316747839359845521683352390164711681690486056175870959723478963651445933760688939279636939176631861172988727476289795046572644796102758595597064846203569173338389711905559160036639500510462246756160667950124748303923919232993454757739845184869065582466533331574949507277175553513161470081464560593549820571344386158883039266088372133518973804351468317346856062801316700489544006411938198007954035549730002489266527471637081748091205556867398751526924494784151237557336856770151370765673846117084850431089035924593306451808918242618331641645496054448296290139638578465552071743667307157862387185963819993917523701592753857570028797915742342754545948590179019755839737875663384157888702746896122311022599665380629818756311775430879988984388193737772620775403482349519841503605036166258377842627531817690529210514608254309136346672330012317261954347918337729558690314611891503159390888252736471271638003300870460103026264319601091644699777863398873023213963387531323993871882352978632966194934075180417229431638856424470387193712466394684854771327845519629423083666213944842644802245540644785912273295284402146456041823185603083516149470173259111168741149744864129279048229003273630747944876544240931648928265231334631580483729564227669283136451970757468220875002519386813061445967380733525236856049692852798143273389072942729067245746119370869528242088642623462019700767372005649376442497403517337158654295313364211959091501920261399030991216243127865124411176005070707633572421582616795130708786142019027213708333452409918174254943403530827739241324581208193459483867207905637082033107312572389841593407630013485018954655046745576427579406110727284379391648100780580289034462336566750272101289095250313889533350307225425171132017331538072114742455058989380886778559280364061309255387577621134987665380673875769407579832662313760207463970329602830979245433590793019887923845066688381285987141087626949122516116676173982511735889920580730319181089213843984896746586152287709411219276601953918773982344049922551119288493141198594607377440560434579551581132348799554829537920581482452147200134177574321040183155452507159908340358082821234888959610832218908798131469363275724141013853650494206753290536469400457940411744738235914298416769790884491694535515970262642715349007935578044495013634665174889230521128228742849128819964686343049467943610804620156550391645209391392333387677166160233122012345945103601693843746836772452199526006947726013401683757489060683015009166255682840187979805183228480081914013717165787117248539042848458086)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [253903155390880393487528398838243991044,233962301564954213651349202946281676328,36031625721253419348209172244819837168361364991635674039677960928314693962003536748545803714240139733760822419722142983757357,28559851264043978941089957041675822,2373951369919640836139287036114173219708463,717525161574549329067330228589518008473068374864370425005232397872,281812643986184034713948628240204832308,904040344814216246511890287541567807235314452946591294,40242687687381390667784777257950884,281815889647099267244372945263656181413,3644784426785531553574181936806,5110366402697681060245363629735,30506011848043777960030401059364520,180786691055414826935007816193742741164,233962301564954213651421278147269631667,22068687892318255800852101250424502,38013280590585171449986088078054615311860338329403293864467450871143861814762508506218342928974857371688987919556139810922167,57095425069363890417187344412913555579270639580091127578867633221383823034,4536115777825355249546074103483,54455112777958980427452,27422946905149826026989546490666686,37159692092101738334143883918810815,127415732778805265434781905449396936423611731208073360788625043520753738794987347971360721824596991680,19148456740462739592814643741040321,21905774902143333542426947486850754,36835133924361464179372770690440899,3288105366537777359709937376965,3644649025912980896623501024966,4437086614293694133112160034505,4437010451524300507314308259530,4437086614293658086721343987403,4912451969686361943163406819021,4437082994599965161911707770575,2824648595312893696035999448032875740636540377163539224066955303014687397514687042154665872835570298070464001908217585360,2824648595312893696035999448032875740636540377163539224066955303014687397514687042154665872835570297775280065730406620881,2824648595312893696035999448032875740636540377163539224066955303014657463768188365527173406962877053949730959084050554578,2824648595312893696035999448032875740636540377163539224066955303014687397514687025821112260630524051828446814184885296851,3723877189608053087104158899924,3723874771756449871246443421397,5546266388730122256313482354391,5229169955971864506967905410777,5397655544949697129464526446298,5516497788721093635854842371803,5318340325017457846589978451677,5437269626206829298261298421470,5159816296010221388152397012703,281815159094115033715935707226313072353,29856974740725743968868964479966946,29856964829951874786153388479782627,3723874771756197669658719723237,3723877189607836898917606006502,3723877190198438934259764469479,3723877190198438927662693785320,34400957528725801118401359754043113,29856964820279730161315023095766762,2824648595312893696035999448032875740636540377163539224066955303014678418048627281092453747106524033633811085734162046699,19798008903380192975681924988673772,19473074317231656356605387662171885,19983776327666737325172204517606521071232884462,37731208595615584674550549393210463373897837583905746615725749588795427194828980570745132051206982456126705082095,2824648595312893696035999448032875740636540377163539224066958918821479341124927049396640513244025011304597119738528767729,30505982130228099313362727255842546,163707095806940261822744487546271175602610239708915,1484759985806680734566151157740958848232116842340294389,666203901915185218680029437339545044126368445592211023237436120550863952724201015766392080876154493016848668622429942,993848156205877428237179536917616913653569662451261175,676028400052184377426411604114852184047612867246629898580036328070602992527491940582332101223931750993647651476578040,32886730854124797821054468377034102546341315059449,1676260544721728074391595157167801099542558120644517628,447606166683197760683615782468577704922341420401486074406953393918,22342708099565453941660230187277626966688967790334975346315609527747438242948569997055,1780494285231147320075240159825925888594976985958227093259933088106369886333176458536810553088,1731605421799119654004797463304100812729741744510244623244665717321864735138856377588409016065,55635704398676391730946,330041766593454182076882691,26773830569670458164952863059582725,8762981469831269181649889574100742,43567665721489318332967196431589127,44866938387828230500183354170777352,3644641772358171295239509679881,44461359499843887198057044671307530,45110396607160740651623356712460043,45516044799233774060102301738180364,562238001002689666489224322550633664629597886160436527026825491814050434204322469680924626167777925897999,10794834846150292915268020629002363706244439824,16772077008469367557939073700137227937635114770,24214223689228026960538607067768690420233414331435247059286455728586387554207579819926700709989302515160972862428199869579606591958785811,2955837852688968134831372933077232717313649210380279182041803677805955511988229958487146082762366029682735945120629866892041820151572,2085256124882482761292313266875339408971252721567205849328833241873479083944744224295289834008512012259052662983273501830633916309269,233962301555014424824607952326395207446,37159692092102476203906832300875543,42269383506331905562609613042523928,1053717844979177208324426795761812552790788022872186649,27586176845448406481615040281190170,219331625674938510949800492043285405467,29856905399157844589200000361733918,30506011840789337598651277476896544,5457542364489197311426801384313213603740996967708401064292909560621599914973699814242240742000927421901810771483313676088,5279133646005376947520297607022,38182550829008197860110573262464126790769972986670581885479834635380982257811098101573297323904771632311530790770,189558958430644020493737226062113325607276861601576659546574830324091446562327070349501168843921013270926054229751529624991539059,2824648595312893696035999448032875740636540377163539224066955303014687397514687025821112260630524051238132969635655556982,6039725808041647877338082271660653159815390915552162525203457360797559,15700944276849499767464787981228489605051359107,1032591779732478683943277764115260592949477919333351163738268104744886084703229009401594378828420594376584,233962301564951795799818077685403885449,81323718495506008139652034406560862117391789641850178022239959529974211784083328283214622729099067244844823977866,81323718495508468796717415294975781182397296965886200337849714393965190776015539480338722027012693697168974913420,3495972896744041673226151108493,81320544239665416150069706101534807721792446074592655276915409882112605417927843819849497464251741528357270036366,8458985135139618510720989336136362140131462641121046185087787970488490038073936567750668701481967585981472666,3560993287111113723555070149424359595425870544649997491397573010153231445980426897727222068401813354733527248912477429663,38182514079275647620473031611347965123719720397155140647898340918601408937699971035275984837405573010362638376866,22554891247294107745196891917361059,8458985135139518374091047118816880696714905755733505771427217353704809425332620417254687706792799794091892651,38182514079275647620456733333030145882801987635834188869141741430133169319020574768919976702086576707625709313964,2896563935017990779398043879188531699064749,13045727517036719166927110706241671148081301497456006078382,306421453906699491703235193988277608368,38182514079275647486998288287300044446212653731348038610445286293859205240408373993635412124350686724535210844081,38182514110632894597139453536383933026904181831598986263845083640774773803305589960446392239647844781435820023730,38182514079275647887544752353781549478789372199247862936167700682653391643666552116653838577329074085189510078387,38182550829008197860110576246403545249489825918964070766404875238117887041897402744357158682861753707511783989172,38182550829008197860110563314785200883765696090756533502166391240937560238089026625123179724787361676887721090997,4660951429520950776456412197953196520928804682130891651380454064596440817601489638850073720276526645184143286,4660955911744498538043598218303385441714387632113347909296039410106856003197673248171184386060904659677192119,38182514110632894597139450552444514568184328899305497382920043038037869019219285317662530880690862706235566825400,4640293040842751298145200755296011166447101613147359022838039373355232647537638531241477959245184269756030143928637431737,38013280590585171449986091359130951270995810208381167825852894411642011703552099342056787694637689270044807806390558041153466,38182514079275647820746263644588717640008079631105052810759548112998502139329060096785198063894766690689787994043,37159692092101738279995128829878204,38182514097194426144064478139840995760001873758586483180509620155975572263129424409712101469525538424847941607357,4660951425692827997175658562503801113734771363372416387584965490719862817120215770723306683526785238302826430,4660951425692827997175658562518625215917703321458193062932027772181764933991239807887407144055086967211270079,38013280590585171449986091358930702486378224888156634540899498900898008154581163144874252543904356170752872754825905345503168,38013280590585171449986091359130975715427526222214203047201155324179944321172823333291795328323081522620404966431032241921985,4660951428427058415685416122006646029656722805439981597868553264787312134195535361784663178596017186411749314,4660951428427258664470033707326870562941676200950725601417524200984494669346268694883955113647581839107399619,38182514079275647219959164097859505433735417729043167381134643488260774953950273302253778118216473578320318013380,38182514083755957690973205460840909784836133809302208778244064723114741638252734854455021862686131349543844945861,38013280593050051438140207275952801363852033353675392730405462567624377647848104472575766321954227648250391320484563677978566,40988032450142041880741995951353486798358625054493580033643731784011835061346159645170413339635441221569368505211068350570439,38013280590585171449986089445286591530292092396274754319282460640156692289611941460742514719614207223166472145857002346749896,4640293040842751298145200755271565242518544939223995074565449656607154862114894049309174512304524463463016030203659001801,38013280593050051438140207275952801363852033353666346142042126225223017523773182660252699134652425306372629224688914886926282,37682752606189445923608942236943441860618977611678510223381668554468743156002081236310548639587759335039180463872592018776011,20991079307321330934409222705219781924679675808852744419847813009108208392178383098730697048617745913031296908299490316885964,40988052627664655637937715569853810452782348366177329750176152336397618074937055761488115005314384310753334231102807320141773,40988032450142041880741995951353462353926909040660544812295470871473902443725435653935405705950048968993771345170594149801934,312791155502564727900130119219324647296612087275740889640165730741012961743401725398710962921790436065545845657935823,308697109349915023572035881365252622713947422734268571257862544926041685770485414989699500373418881104824898093161484446450425808,5648984399470541717124821874034930579922661592948613109231486239872074866287848781494987183117032592364363034620361547729,38013280590586524247216467271163797985756979703578110639103089071464006708410574549796798603663473367284743423698760179490770,41979636580850329333309511330214949064602805218281241465613170511451566528463100882340378515166447884999533062451441166294995,38013280590585021143260793833804411159029095049505313687974909285489829569234581931276694354787193389697505974601100032057300,38013280590585171449986091359097576473559545988343745611693995159851344445390276642526365169515467086829485297796449258545109,40988052627664655637924277101400743627519003712493919084507422463414210177727655826882332254087303345081048966143177677447126,2595390792618768305841177123816275460110620942010445085327006842577665029414162833000579472542839242639668755176752976543223780581335,38178544582783034213174665783571628430929922625294221857069515890427512998032478681863896403757216444354087477581538872369112,37731153544928747268351615781091102305418815546521163436107527418797375194385212913400914486098080410844893650905,38013280590585171449986091359130971641355573553242030510309766986891720969793740916635016154588647934706746004698576434864090,37682752606189445923608942509949248218632923408051295057337819100492936408755660357903775183984027525063943046702091536015323,308697109349897783991650955893879976159960959899581477495976146914140146586522204260849241145721100454280709940540979711047737308,337644682622688423272246417401647570909,233962301564951799341646958827802238945,26472006130879286963750872883329520629010784364118683235152494129367530901331235348450,276497598014420332608055647049714868195,281815159004974887521045105129060311013,30506001937268728167679700815880166,233962301564937288689946673336139390951,180786691213895330036846605238414876649,45367528243375334297691784413374145884407070523247756516020671828566532075965068682872163092698465713871301098563089138294762,1481004571746467187767210688394810408148971,4437010450491282843585693622252,37402674907395443577540758776029168,69298171339037375328397553294937289534481153774274220423174185852476078045881398161382938408556772202914441699317,6214985222298904339340807908798901336312786033973726757610677313675263]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1339939104386492296402106761946403782888322735803183666203682651180320309383645980809612080120386055627541404557452222574112850775756591297734372793570321901285608027827502332123577040542085787923760908166127215695711229852389246905954709399115345465913680555545388863031358250318246960487932848398131356383848457490626683302314680480634827119144695083525559421488130751557566254086913152272052073484410142141627501696725391919525783560068902337097609121705870205202943483769212232236953794433997679025789615636470599636806687590217233571690163776159732755829479845442949664003137992695371626915480529675721559274820955596366700128625632665555892835484754866233435552167437856032255141259723905489953504640069183301299786127261684028820874198531505041032333314652583264234601265650544568460566289296679350447590896353252637161206288440861961503267582208323114480996846830209770130764991609921825072301352019782059441676112142225370622581006108800484142428088937589818601156322097919316534994321911908203009547900334079178327673907565222771035868200034735162404588039089884139251139955420950528584197067744738251177666709161813648894301488297350968130346619641089893605929000198388699241143013456390839444805899485407073867054616826509109515230439521664529045749095321266673763419084641204071938242448079849606250064205237537717034609387913090789387056742003255165858221878847145848864379264320366837406356561930734994582468814070324991765523945303938419439442760504915430526872911552500695094271994476550893365125351092166780688449554853786499713879283207040275123166233654529554527257082127900490204367432192659622425643921708905153362982207171236058720361787986556619630688288508672099253912866525645490521005200000300693195281741999840908137631133900288733646711115975771091755593353649260476508106307801175764801339555820842118656043353417133323174746794299554899593250043222095268231463297040080909596260718673593136716873340850892518165133840912797481395817857382407748809604000145756296941046664588821322524104517644914277961672232333174855632144336112931447547006309495655218825775781723008410995012234505294418258833238410951065927363078096230498674642243262490546867042235116790017618198140397343538143996427741784288080311894060817238775101173493655238538188198516925972889017757301452923853343745624755018270089695861852728346160064667701066692434477550815602252328080323920285241947080315585199447468556277155191631190094294285425038474465633553545230585649846069825517220952714806218797957249157449980598847729506376048760789833213043016454754514517566592981988241180198247450004845790733839978557016665671457127903913768761283904467554983190803860494644999911600267913692929408973240026615904080355388443516048129287247045405687078933847729652685774469122737221726047654762793026246614334360324680283238860300768943732387443748011641422671301875052321731514512362245711643145860298460148636926190569927654119604547730873242980761793623114382102396702692199028139110253834355806921428691849748500867123844487202902262687624061277941107856440373015386865391896271633555180179787558367824511893876327021774390698309205702081667781988806770907333677111468473550973526848202837874136730311524742030530062111667967675605236379609487475212982944508932681405102083745828518443004880172370454506789284351275679430060259776795020422785711972687361553670409219551210177716663278205165265773101034614078637474882470984520687968650827609040503358246088786280427726686922576341630688014269211341717921505119090398617344039559533872264111580297692411481762497977195128947394092615994339230819167993838312904)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [23139521292803225157926907478285318067294538769723713323556497842296319160440316249385471332695368609180694212749052648464567,371650791369730738567003013726135652810641793368206705203631428667550326489239921651873157132314059473693371164174971169249796402,45367528243375334297702983137085034905459857734650598737411280056052705323639568628376982052054366518598205486029447173873971,40988032450142041770642862839332714824478578395286381357054464874299235942773136072428486609441609166057210550141633490428212,1032623221561869611269199152215380810714977290843043035614105848183642819654831504921243447026259293479283,30506011848043777960030401059266938,30830500683885788332490530710004091,36997412991305459100454209546625405,253903155390880393487528392232583799166,1032590958879335739024786017829174834517036455516704614124357613156323932223194387799679449296624622346623,27422996422752135257797150006944130,180781498273247526571234090485746475395,233962301564946962457776897199837290884,30506011840789780320482649636118917,343620203673282570313050065704505811334,303082807224774321836418643356385812882,40242687687381390649757184340435348,36997412993723310739679069849526700,2896789904101862098233505382737173859180980,30505942508893287263437985714708917,303082807244587407241656753489784873448,8458991859568465378863331443632214777442123123407139087057757330611030005717701862312582124426969704856396280,1032591779732503129868845595884493688386369846046674318337692155434885200157624706519588103120590636950014,40244866486030377999392624142131711]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 456163492395363406933207232820027201482383083294806009840211262409449295399119868643837644414093505635392979559343956602371481273464061523342442429052918571803570770538433276251151425737675919197236195416053679420853236927467082033819504555498645810605428194098106134761985738748503774371542584174909241691369029071042181821064381690879041432648613816883389696041896797940196500821861061719618123851213467743471659785012780097708008792177114990380133539060000520580141530531125360376999502968550923236686445580397156317401670451648979949659004566301286281899059711112334436354541183196164615995463563644518116351998719804012517870411152781020603023248425639473311536252869282019147232922039450431477257305191483703676275333432204463979789999049516329521880997295663338962089323326728626423712467094426328884743288036167530774819183436131772273074310073404873425630757307640372915149820049645378410721182441840640650955912757825947285363090371905250267040211123086910422680779525763782120639499199367765778827883208602832101998782174245298633996978352287818476454800486737578723773596771391564086676257624735442345064082696122335683418686314019492265761683366092880724929346552561580098169513839706528021388532591372465804266827661314319069558238625162951411035491913006884297109616819526570977644574480503418177801258320376622975161149539320900618458046719202308534364801473769884509716586400800243111993660900100822461212015149775872027198302996631601240086065039140957051325641016686510864289260208854972735796887651496104202701614915663900532674220050354250578033716043080722664423242833284271377291403394044364786061637013221478912435140188079036921879523262874724904591700280873850466087220459167730283729911592991194305530081738065205159618031623692737026404148255628226420698854230064822556211213650021739630289108296054128523415859463484438739689640291418155418959603622231299818367461955828364675081262357052015107684413573162640126382190701253450304705375799170107346265952940437048190861904000858778695919968113151800651870769700342587228098974180388366312656228550741173326320058707532247047718070928482806752020195770232593000420443290928985793595053303244120360969380919552365238814230977359690919375642936816600924637996995576767586018580020805891451736510725787442063838864639907776755108888734854579313999554626733603188183119452079042158514196521389644460492074502923947312367896747496185478635048099660208520760974981234388161791458157185541970951632484578259323936601297463085724871268775268427505901500123821711139810088228041712927476449063053075645749643876608572313370976372046604316587245225533523649366459818209241263343189828217368303896787479253534499092675785006104387181858279536908644750716730330706402007212275136837315459946570117177616828612719921363483340614562555347538411890494543106134464510332235650103049728528543797340)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [233962301564954213651421284744609407547,2069001871613459173593639282693170227159612,33752148195119669453769498103226941,21905774902142890748511584419684933,5239113378660911505415688725062,6670228798411354295501745248249089763760267745608138334793,1529966020113867289562653694375424157655627,150883037255315317555635079811276481103,312791155337426107220993103099204760911516657348023220448342071256451726127009641333965069936603894641631790106780243,2562385145877010250957866170280521727069058957123755600145142865528818674606121269963328691228492952493228117296708428372,2562385145877010250961147246616480862540937934997716985588683363678707464196957108408094354060391308313114951714938659413,2562385145877010250961147046367696244955617710464432032193172619675158493260759925872943620727292016378063387062243009110,2562387610756998405077064068466573718764083229222621538156839346044651760202087627386721670598769513896629045720575484504,2562385145877010250959233402256740158823125828584210415154911878359293524039075794135119330578344429977454418159244255833,312791155337426107220993078653280832354842733984074947858625323178666303382527709030518129276797601627518065128350298,2562387610756998405077064068466573718764083220176033174820496944684527685280275304319534368796427636134533250071784432219,2562385147229807481337059279463195623710433131940530235783343185673712322672164848419003379844488548248732259917076996700,2562385145726703525663621920076368895825779059143579107603557211496573146679546328314754503564510961011283162256929563229,2562385145877010250961147213241683426276717897575502826689431573011449302374257577985569231838208092990606357606156051038,2562385145877010250961147246636851222304282795860401442461258613387973705838531686636554305019055970251313259733332370015,312791155502564727900530669751495202633699396825235577659981367855927027297140129682478807351552234381849648468959841,16458891953818143569227199245614054489710502504,446097317110909466358948462,674797839240785327208719045990216367731462742804142692944877874425184739056728256493396173959163555795755685787050608,312791155337426107220993066421117295318264975796501141509731214112298858583102395799850766236621183191938009336488562,41979636580850329333271434849245405409648375220853379508907229891105254224007018583342283893614847882336166516559558691889779,38182514079275646952862994944031138723714142648438343313310081017885872372129799062517078204604323928270142808701,1159820562973945911117038214558069045273215,2562385144524194668115997990407471475531020851190644256119755964268290430308768514256169040862916253257756440410816881282,2562385145877010250957866170300892086832403817986440057017718115238084916247695848191788642187157614431426425315102139013,44623840278487657439505237056819888086503627647232689470513697705477370374002123408902013829038120206640875944346947244106375,2107400926288089573721252917245855881646522229013163332823453293485672421745241941301378295530747665409887856905640765530409086853770,30506011848043777960028201499140749,24989711411647997950219589423768208,6344164439050189475145842208614407182873921924537263851558854159211597637297219707666886556569372847895010307746755917331243663511001360015688835732,6419089453585306304831108285648127304576345037191745770122853324324288451128165563613518275765249837527199118641521225728877908776753823022311383704,25151990495518135063633940775215769,37682752606188694334918329576856246281491204039880047987821027848194884532955172536956976920161516825009349171402108787860122,5159885217327400907133173539484,40567315194272303165123300609860253,3803079213181761403835312872189122135540430931187229801822528400056877618512345457962563724438610160583566966100655710882,40288013329350044787363,13069553010992042246355860416995210182237063697913593569959,127415732791027481292788821967007610554068000174382171150620661024570581491113635769940742061697376936,56670296388592740950591980811704003628600180679872481531754313033746015644737030447688291840443651889228438151850,2308629783948037376709519607059730924839600,38182514079275647854125131174219715371309693438323138183182188407959327163471117976194274896540825857943933133493,1256565433097116160081015994642086037996838826308608433000598007052839892411391378773296470305702699705021,3803079213181761403835312571799641958644280462727737195725447324828917160544505776063952127269857974111555434177095639745,20991059103942202244068942957213067676670902065362665715457119429466921761686572798929654898572688842634575282133947975312066,312791155337426099837853654581503088424666256686488773159043363563528932944558796311507985411027742638295905523049158,173312846951771337219896986231050466900164720943435163547527995574616985408864497096310840175163149353582319402108899439600050888,9119512736544658969438942668938196660999048978015058952780523640148302089970367859796573427077952010310492875,2756205634712410691587547903243882348954449211238605429440249607035613544549047885347816542472797934126596453519151514321858978751184,3723877190198438932060203426516,5538024653227494419881265423322046809700607620229920310087114791581270144262954645053643609596595017484448553375933506263,18824324472458768444223765541561050,84326678756815467179079131366260502835024141781378714546067167835054321410412818100245916604859487311877176926942,344805736732530968754394463871200651933171432759221096687860754762534717329020237185177187616457211806457049817129695,562238001002689666489224322550633664670037806161162486718826014444579880214778186314735484889433341272800,44715231907040337175265,40988052627664655637924277101400719183087287698660883863159161550876277560106931835647324620401911092505451806102703476679394,281812644075325389539402783025867793126,10986197245148810469888697354204221472630266632939226014439,1005714021973202088498582451799584384244771487081840698396641475588065263120285597726351526231137545462504,36347989615260735199092076455142122,344805736732530968754394463871200651933171432759221096687860754762534717641263348371079711007862778043219685681505004,281812644075324181794246853297427456749,2085256124882482761292313266875339408971252721567205849328833241873479083944744224295289834008512677035389066478747271157198895555317,2373951369919640836139287036107546890478326,2562385146478237152149607614196923500650490837531316200550911995628248364170852615086530062199905118101859178404095566583,18012839910544921304621054748467962,2341280274930123644332304671070783234548475,2824648595312893696035999448032875740636540377163539224066955303014678418048627281087136429395958089227555204860215403262,11330145295695090796410666288185233365271651071,18824324433768419273541641257100032,20991069220407744657402386658905667265401575112798434104021972284851880018845502507724652937140825493200614930246399506359044,45600675622578395652872,2308629783948037367038113050142697527190281,11539956790859082649242256681169358157419611023383139974929773848784363506756337544805264674466040953128473422103440385348697301811569424,42269215117471162128203851665416977,199852667299092644658197012460315058312048336733129543796265126715475730959872512843405534692545501606030178843524899246556226354607714050838,56670296388592740950591980811704003628600180679872481531754313033746015644737030609947568669657015280806448440097,1392033866098228570820447152111020305091068913422332835154114103261969030440732614113169466066493630577911515720805912233336218166054,36031625721251014385533568118926628410049033317874513983814296260246243962308454953321412059376830095720115285780147994731303,3723878398533656491556548158248,37970849813664483375029323817427754,163707095507465858256234090525961858784857899148078,4075425880011240044155780684955446246387947197983011305641332543022429845506912924373946253164066420886485748350527316783,36347989616469513300632329734071089,309094662097236994541398775180475777662801723032595403891256242658808600845205395630183134032188701233703304871125810,157130338308266154443240226799142852143397593162550,36997412994932088985068412476891959,189558958430644020493737226062113325607276861601576659546574830324091446783024393377333806087836113128969063055779495800809300792,289791500822561956476607513468725764921,5124464893285100499112581342395087680803868527320596864786123047071891594725256692893178255348116054537798255165126583099,40242806535670381890522439967318844,308697109349905172318898092132516092841439641863124626323384155349541799351312108400786872646047556381804491483338387478114575166,107677697782156332955455546982673157297491663838976164132889408,160191122384607943726809559158115476296,287712548676626289481074857507139746411490609963050057248837836802817124253787554023681056064611578375114315462728587549046055755,1408686131118241389768169972363223228767710413070011138110366034668200254737097080903283863141527618072080792481771368467787132543821,7798457533734377778758570592586853186751431633550852817639204137749828644495188439747251750812455769473131344,341258444614206373135644409565447175138872782875632466,2562387610756998405078977912850758854197909159624761093503662436035310803867063069322241624135847939007918765058239341396,281815158995067740428888890052562920277,774387659149452567306987173804236628462200272577979555348634509739193364473337101102814546155668942473995762379389484196946301785844013151399102008703165274,287035379276942957807873434118084725235801365375502107010762492226232374996131062838072023837629040304076681286067061497132065628,287035627364585074915748105188779313193743003838939277926694496100287520138653796782594891982641397114348501641680046399139455838,2351395182449469767788270744371574032045459054695839737763443623877323421725613213435563579319667841466226639696377627451832867595103,20991059103942202592725528576640115307535721393330632743049665182634517113872402675570875944402575408028361017130492000052065,2515520800531717032817194923410529249076070,234044308884176509494623292905254154968067457414058446024041166801647689522241541833756659248602796279341554575247321285016467770232068210562934094815945854008417133276018623226730,110464539600624349878909068442263354840943759143518254555545782291692730027587395393122009951120761707,159524722504614782244198385374002422637,8337787506284596308575813576713638351112974185445239923566,4922353070082393895314600862576,1592496034482283723989679660303898511427812724248224625,3479275619725248328989568457027598584719188850,115709617011,205712778838913311648423129355998101982504283548446366685403915124,11539956792213503757860729892295547045476722778686934806210086217798998559034755369900828032499450524587248854322097321230068497558643573,51971345109285104324532614252518667274106950522724052378828195143684454246650320341737929624879302114330074098902354094341905300810049561049926656435065,1829383148663174986145682856347750964460212227406209563275200458890875037527496539485212091261,666203901915185218680029465858546582480497642487310768497802883323157783199505280697188389011438110244044580638008190,353584464723875827563219733036420637568,676071989351143648946309662314291244487428566415853355663981812869014046823559641538066611753259244302294540764685185,2562385146628543877446586562087107128824058072977159493629794047523676516342413730152170544019827245754679897753909306287,233962301564946960096539601562290135984,87699286843858672958486047150860634193153131815913,9191500927729778282234564731343071882346488418659112572132489651290080574605294473212519544294277611838261402568917999457520732406014024758927139839]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 25555560929937491646700018013816999698154554365776062716407011072564301639862955161412389397193858713193713821430233217534357958054879923561097983612689400723763559991799552809577654057027566953383580254261266719999884067076399636353250172755977945585556956113076951534121808259932373106129545253291548873109830411053576410804636383073094817152484128810882790293582478633038047428718042596027926418479240273098464095599886676133687861458686032086082330544777099630195298035897220654480101089869790990006823256692543006889394993740588369096818967290839854685030463777142151663704181796608836500011104171628622658429669997687204472444427992284460574486866558103513013931899944728949074210484590069105791450946436177719811787227013255920158139179721305352591888611745869718012177269838482696414953042884556203745586896660582754563972786491302549146527346712062791917909032538543180855027893443015684784114424584893353005696462222996986063676602461072804361736019128281517742987408651141595648690564384520266888824755150147279273161503606207020606334514635416779705697021522558524253468471581159228178497775757501157116070339024950103582965110657763340748603809518158894455103145813309683229391129574893894578841297426912620004822680246120938939526219045133840005872782713355987321348608958556898411409106426901170109983431596143017617544911409351325791301279242122406180745429448647739995418989182812325013795005683907194068008900355971889720281917389699591608141321699290642619296981591432617899580852724001288518912079872160679917570517512770264473753808626010312449359755860589198061821220017069103877208594608111174304193862392925253541940573588684400885528224601166967394244053104037639436840535313505126325361026529111653876115859058212654050447584947499814309399203675854945405063991184269021899793911816481519997073221308585164756464864334894471210539127112288905299651657806643719413702878578545329369112379528695832548557716132830725458049719569228156842096869411195141048950668553155308316484425840312519861255536156104657428526966071568130268060442761582378195592393310549049697553034506146651276522954675136889904320175935751550014046805844364510618989780114112439499707669153480511754071635395961039236538243391626864510873279030298168318470154746084634488708298644674638013233573584083715797013557365136101207979574866342197064244501597451640785258546854907461564159165235252905265721091325868299045275922269164286912320247572139505226131602846394933523579484157920537634618117427225657698009895862435921357521237648153787347507038005978098277540982054321317388691078969510338077559723470546281504338898637219652358992955263261044643497948499481924269222990862539284169455513481880512854283025649184387119908800715898084721572934898336252734878548150499966485724070553842035808489204098045023575027201159800087075560365804071719957006067176700041113333387108403189670725824473867704138019099522391251897883625411988138198944345791212939533457105851891445087665464491295483844855257414623505729780344728125442172833226511019876342578213264983356719553491896998103905020115164819410965058419468882727780771849841704080241407440085397468163218320765550695800542795555547288100749213875496880889577373012320915127547531844003526585403494017427069222649961893123949577664134918290743625589314052785924597911775758648780779458830216894059360597730813584708471892)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [312791155337426105033675624645755171523030400407726930074054611175573689608961292413518966419245553963014874011378696,172477532835062244841273566764274415806097544979466,426754503997075399563650059,6344161390467439097503605178889239627863704583163704216456435131920922273737442973210198090525043708596715573624904697581262253671730677749609767973,249904843351555391124128105038241080358,2901987845311006421903693513874058344997927,15991860620634717729463187234365783391969040579337460252824029110710295198413169942689609644045374791938823420609125669142731480786641960,51022670073284440457300980022875214949710083133257025754514334335258633280,30506011840787713996911619162809436,94535371519146083955258444615373954592552581031646284443422057464965209136040425950201844134505501757607761469159198363046512988378881959115,171958921685593582594955234737415436975588946407310707935970265757377088587757161645826982086045381650632067020893332448317908214,171958921685593582594955234737415436975588946407310707935970265757377088587757161645826982086045381670439107649459416846703895867,2562385144524194652434503418315174063718135154339670690126795796197114887937052851123973562332008743352359905157005288933,30587597048392841823832122020242920,128983229176757203416770591458862216051176894801395,16458891953818143569227199245740157480716051962,4242378717895723272071175659694837524141355829128843077115,4745363680059804396873072687238293252816735582807553593456168222107135]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 453176784649988622251962146825747752538702906928310322144517168559331428845509956035474741878351549854440177153710098188254895132531570792598438585868497880650433434848071076442361994666553336123324990780174029566208818575612457939257643905550350776282310950090152347657396344270136187135294612797056668714588972527170695338345815948633776134960151604860879744162037084816716584661122528299032920167065521431847657526588502615705511169508132182136341530828975843162989889119268194436126517450224884705523540193893546414750929315258748493670758844507082762685204938813302134212873691727565684524579742236094455938362723008230000127622536987519100006071402600779010287712580278072617627059731325281184781372964444678561773138902827133864701412186544934460796160937890144677332491531875422279371775796616076435836694341606920466156105109605372465275089246087832912248003848817690567814778765282455973231280084429165361524849743708598043878435343432627822574820179618235597713992689956825481942292869543550818470018927803864883904675842115046131856408253563312545391392042147082072320062653762074257380511996584745519818267906944494792869118855861633448944596037778287593903452770341165968197138053836712441610461037492161188472071108677906494760588430555948925302215395986248665399895932691391232232953735921756625592189191008374802305500919580114523866964007078744853785130588021462478346915569788706180373963813505305489345082318623959036789620120673151703722122663800012166627199824603510053300003053347576193233390989408438962899340818925136351033373692921575009686016504353959025464883939738967906679565463858051656745347276944419376541311719095011886198661443047275252114864020839788561872027520747717226699473229890068095476579453637733370760273922116823951297943310086318470005616500607796646052785160540293494400764959005910404618232219591853512495749300155648629212265651697703219083729685716169908719039411658911314542833752193370267131068369693789809185835097116665315530915316266272589249483620543911960631929979131956321039226227168150352200916223311050808507366808624699303733751804469678072798557610782322787310746726205728419952157747486114652218294138184079072662452276047716164401907555010590873379094586911770466858524231748122631126950261848918307879828464698049544334918834375375114012114253177871474454613502508805541647025899453534749162233476394424738507761179569121023890355063481461793749402098974172449963058250018356754044986077665609481923239737832458659107111035195302913898797609695881748214322227542944479089428213789972136711060909755355211148307521048626169072567969547124097515018792786212111048311284995690697279299269053064995421156714399446360283881470983374609159178737674477736287857797164985096311468287479138136514849127279065104867075938636981885456656836357800057989408896835256805757742374429184354988592461)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [24395933370301928683175938019740691553821824671607076574356828278381547387755666552689388852581663763707851014951871281546243968545695277,38182514079275647587098232184576601739498006617123941930037674251155197265533540504828581939750656161611339900853,5124467356060831217440360699342248576682996553631840478262953930409971132682249989480112536679972294847275697300475848630,38182514079275647219942857863341208452234521416130648000050415169905390410582746456199161416867867852734602520503,171958756240019700899398101661256417090563230930609497177905911584553503018304083144086215828106562766581340834893861983600355264,3666997061890962855677743837467857206550857895137753389685204697851843,5134548109776414952745340568303392865759830378838192303199557853061795976664490061436593638122807312315363628252926158796,35038498446892450904281425063242764311010908859314222047212218289335006713394904997774336926081658743998791430975573264017357,312791155502564727900530620862631770606033326382539055834905502620685579314670114415108022846401040061768700067424206,1408686131035609393669088173940023155502046392422587735735403360243476708060649874180559306562239107721675336044740364971166683736018,5003421930249776658973827263079646961233807301216009452471076701798804178984841500731782150771200037131639386795883472853,5659424730763426646587682429790666807231840256956797227434256319511218878423791024441127384265788483718959118736754321367,4526201378212145744371182020569,1621939344660783941232053927830338195888994308513527176894462634254826238240588125550055943430038929075416961367064642055419527465287545472002010,44708509831130265238782067211533737602418624314958860963972179374815368035401218250819260045011971732998292628728945930512348,2562387610756998405075149990426204007151744148580762265399737448487800488589678814071175436657241606306940073229089351652,3487741284629268962624206992278080519669406489560544664828737241108637865278440160999177144220372733385581055222019837834643492814633917317383583037112144996351]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 13041774383840150699678847333136887718939557025657082388014451049888694580046023165458518638587035978447025332593721881644356415924393235019453696487142370199308703532900646505687037952367295803569472730289774023871398186868909152005138444621933525987559811519960682155715283004296949844563659229153411079215191549160317063357349948120406659411522469336316390621429537248220713740468902308670556147984861495842777902487664517309225328614021347317135704427585858070773548089464788380603344460822673380258835511779860725513948629329205698278962389859850237610792626184959309610678465327559098351131537276046714197303260896572747344738399122969301696582608086167124399359560564924492742942970719680282930555024476908968415186711824807742865851718937987907140402007663275304665339380510062246377264460022620616053855148885977957694306073277872673346057366826499092337522090494120978163556296652533866700642371960618488284949192758869224406924231046732755520230340882986972633334482760797929421286069243521903172426605561522431685883839809914932713087424406428036464047658833632716915651107463235758253031571290253897939053347098654478152213037860196643540488683797916894147293461456926332700472824329037460482326637293097410643458484283032721893759217003729255938824694048143651616749491811558549460599502722535099207535128445495835737130744360901545813920850161622260252488796480593292229847792178541691433341471450252592599155494936246091838400062007242945405392390568387619128228021518588774410589506968210899271541234240721998239580444981378887633744190460363464697799729845825025282383483005758190198216502388190621333810914017656734417291152564136806065763566933099377047645809511176898545061387131133097469895173699975625474091921444118682054549165876780435007521918862525498580881217689261350230921725148048552723975785988236108880820235511297036215405837517916065545183695771833533303181952371884872892082602405420636454385567169928041462427947447719791467744079294988544198341261780521017135346394825885952019405857600902248156941530371783496025969052782847583857922111847097285089377358109538542220207881241789906538266620646225228705132560976541145284141924111231899737310854959696249041164253188501476106181791286019278514393802671691859603558458022838671264935016778936623174929864638645588889592799613413056827865495047310913366905441685639448510711808519939484053143159263784086295213364645097078496770578830364800419397523015202710410828865889749259349536056274404430502006186578278595889483374810021033893982764698901423579307921750301029344347641364972662120913760542254507996150108208945870147599877182028483386128045549607344221997777570372918675243579514373664915090771579613445509859075841656661993683639712176138749803459352225122200541600420523151110943233023848)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1159820562973945911116743066652889692383391,51971345078795928910642960789530403871533382168263155744513813149553829515623632642353332613180034849648301061749521673042122089408351126299695506368772,38182550829008197860029081875731821443933461051886289482710925786712419908478268027950272099029877708887670499672,25111423198109535113332885581654124277511383157483258131884379,1426910071581469743996708209593721449350532665812461876944020355976498966495207505581447741427268147332947212696732312724816738423232115261942113,9024147946090807689510450378635171699385282889940545579363,754362846835011458335276052703021018546061956404750695,3644777173820909651959187286376,2783179368958860153447034431850,2562385144524194609871697138331673300374865973870869476669253159524591765579918280979100417056760039464120363305031281058,38182514110632894597106853997023073804857965525630007817866450636291098708074331900391733524924253014160614468003,522114313347518443003847129811404971273427710870299046728963195473470321008642094202445631387063812908792715308804529,7483536245851603440833987815980978607636826856772906809873120326376835945715989444532850026073253965100651124130790006946668931191660251357965347674325080189364,9391073337005057619747772562431990443611126983497312006707155072581662933061949583545642520422669407162810636006870937313614376330116702867743156668,290172598689319272512530877,26773880087272767449926807406619070,45110396656728470197317215730117055,45516044848801503605796160755837376,3763488853013203693685460871617,5003421929948979708330427592691981790036759486378831869009666363219743256160599126846119983616694609560639056541250595266,28559851261625537006028333647440323,2069001871613459173593639282677774916889028,3723869935167637605399876250053,4599945386497643351430460153424834751158594243149419920388308059065982766001770282303957747900026861595490861403548527046,3723878398533656487157964777927,19983776307063703390506008487597511636887546312,1408686131861999970441983629430608770166338980205146915643427527502864604587324881309291412275492129816366132323391585235283757607370,676028400052184377426912283120367042192352416974409989412721719997198900641865619482163342280853050648795607071828427,81323718495506008139652034406560862119201041036183243575733256170734960344290671793615256542215591994968466631116,254547866806943696446815584335368580196686123238184307779398589095883677239348660192296122315492188996466389524235286857409210829,5738351814048855271098763283863948781510223906521364048334,287035379377817019673024926896324671865158321801150018954426787596017251931061420734955058751209245406427164253433668780446296528,41070664446240822753765186191956973930526814147859456538630398842076100599015416942467993503030220069600431816084722423015890,171958756229932787313157824400877982155311618433237748052637688751240145118537134515200787288686686359612145780427545140327983571,87588520700018228645897998331171190035591585080974305145956820,312791155337426102025771891616491179640705199440942268416413001110776709121828368479632591593743179802002508862302695,20991059110099217201308728215607529117635851228184565214041627605476372003549325503194165838662743409119226219564997688797678,8148829293749205784400248022524278977373420863355539753127007589985201921357894416337923601597810091758971183994645971735669108441013608973425361750062677524932750766379444670081472423673726773602815]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1416665347847299518263482222484382463746950155065540668024824503216868454778659423077751412522916670932921645881018273477179489338125144445374453587226416014790320371374770480224720921521452113700384467344195081140853303368945037834842011302407536879706166640537850717584193667470802572171782048491076791312259821935280423549974959773103249723012130889281885127384795851233818889427797894997606996101859018280258239040987840012498140055364576317211288866961462501613059343471839287647046792437781552990635460816761313415697517583105612061882182050744028414688298901430882633192054162022687990959043770947492914653645853365771604002741019359005745798574992374893242782286727218677173386042273810738862602876468471915896172069221332374084149643235837608698834544117431026052649015348452851709614847413148460061647153149953355666547129492634598301377145155299540003113816633385932219458287363003667208119325047773052836328437222618273939168543785735096916633334030967886019883320801462693435722439580787338332635508684529270958573880299513161245105738606780799008033728444311643428027883205911110517118217983201316435076804394755131752264931825204603199767007256782924408584609159035965291349636249679545460223215908807205587508698602135291320470654906652427177441898516078200473859771590128670421873132653739494233658837260725179271909223459099301308382861522380106303385205529636405181895125853793603196197370661167674131071732512305433491680257473773350206038782008368584316062462891482097989697284069795227312999883566210255162612968834659308262318156906876737452595593680975474341743705092612503443123447394087043716823703496101892574228016062055537439611894936737060341737438120633469788919325037636336716462892953259869652855351070268608321917771809150295406187475839464241668015290732859614074448041781175694634536142853093903063667155755928259827619205696475232027887581618802403326854272336253266444615528445250321109307419004083748442028010929383682056854557855269268837225277187088791354494250706572256230044992516363856646924531200714828086522687897012022360262934506711208201595483969492133554062720941770484729293982731712575904821394282589940938346610292368075253166431108414872285331209930597330436277519406510257131983540105079594999392561560912673928715466052982005449478821630902520381980999509271409381242043704541061542860449204252302608520602016265051947793457072722921828499670252177070875116088059939372805160740066891304730484397069536362524087148135450341999029691338869112840289077131974657872406130112591489108712365041160092571815076970601748727204473280586066681180392774272102116248842189911999460403346570839956903571966766888460635193456362924721839366950689909068259666218710291590176655972394659512699446635407311219587983548359421962751087660555940456048329157782030458356089583738033872680040016086039249133133659949723221964903428853307494083753300596030165596258705256)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [94535371519136606808882923265667090081478953616081311424398429133976017697575955457059107152475591632804611802746434136593421237655840074304,13044985212682235194463332020877268883933858756115729296069,2562385144524194654675888865616428452164609416609905172261703686274259579226966101470056100539280853789519684487851649743,38182514079275647219942857863341208452234521416130648000050415169905390372469791808371355089327469512773981023024,38182514079275647219942857863341208452234521416130648000050415174655360000223189511673888251036802886961903807283,38182514079275647386849447566991281514964721663728431186034125280219000082998389771495482647815604596958644251451,774433763484839174422088997188294725164621174505134816774882472413084349872327470198612119230332838508216438634730119767892787851230761264982918,312791155337426107220959703855843596770712805557838976716340085405545533572020229674210495525650035111255345268370348,522114764616306125209917224189739699382759152267851563491028800216228058811815439012747583004763944118801602913086454,3963062314478317520023500127773492255680916744885222215647096259818122336110330077879123847703137299382752737222261498123482774648954635928360745971351900318836594491632639]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 8235763045590123867123553244175208684420382784505214163539857784674318615461952625837117473293121063597116256280904525692694643613807304784916041861400664287080037624962289837874303218243013081029545254117251313873644342773738319732065466350657642263066835195954282606146533061412391345539102321314668027618886628711885891361890912669739450422496904600861473856060102612829820000569597865163143969988079043066238309907897634486546441981966181964571272565261599545739918956127869677640618478382893900717433588566563817814248520383576294748106608802965042632227018839551062086080625070520748250892782693768934289801657054441799676036293248073523845926435282177723044012858901546691500174228941211246696822275537537034436479814766478313460453669009374656838675507372598004371728911315020529426776868148896991765220360644036367453271063194384164157147946052085246144174058990317990536712265560587900864710856737561082338658246697351308603396626522671194357268148163529591056851514120575469730410206857863423049324884067818049046855073425513522865449994997317374580209334728650178220336633958344510685044240308087219872569220312172149581104301435909642429981981813442034713688115108421304235812160530008841154812416204847111594001364821879531934469169627239724191810989644763599088006223565990398671011465824665058266808080420924279710268916251337825324151348976729763180112393485868679887642327412896645764902192559970033720017075599998091284441944725936025945191019160850849672734625893899082237398976691302838863360182688259138775026030145174413173258842090672934945448242319382124981939934374628031849260273465670527450518353653072419421160300178139455628892648248558275771480737061411245320799378683417969533988927792899815732828022452856978287825496586125507145902016136578422808661301517931522249485915181926483111506679253098051180810782998874961064958391930912497959785354791157449996113508616611167058383939525261452705611963283048660585291867683576599777911484339654216754411503391097423750534160516396021114149514488201669137946070653200733353334766939682883835819810853314021709097735951439120649043514971270066178715051471750945882587187790835866375996946230731661181926945162175405019083667172794670035865775335827982814824556111748740194487737869186761492097769102082912537002875438867366703712630434646350426653547915909534353394987156632516481660645788452185583426348399752064834042634397056119389903756784595011933516403927480906293846883498397259049513861500911573461922988443188062897503059071198150349900999808784579995254271767444718987043344547229307642541726497827236249236471170302406567224408358214088380173411426181107683908680152323886198493413596180375202149829265294964898027312456427595766267968455908510398321423079307192580137703664708606198698287023590296145681)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4660951425692828029778180891521143609891909352555010742193654195545091598201878882845741435502553406027967549,40242806535669791162333527121767486,37971087502988024648448987171007552,35420883234627208653891,26936109643867417779956117622107206,3733917319425180065768449551432,5013505146741091112607133602046398399510608727566702267245795673263477204076353573304240582803217131800448915678425099342,13045727514478734424337981042334009654467327545787353738319,82528319012590777459266316200475005430593976086054164860667207531313117524961370138449023966754304648563432467536,364891909048585995331683781792820898901,1069699889406013868998261845081,5909997295455062718740701211749383691392177806876998904933,12971374537598099352688137584903616765240314767000404601962,4745496987223230417133649021266538436152844566852170083282773814127730,12258957513590411341084050697503440887420993754368043893050291250666777732,233962301564954213651403263746882579590,122767824947900645568674615696976651419927495098959412836717537115497999196129179934055910819884018823,2559086912301887650048164632692562303069327,224648781046993419442196457792586493072,135891329276226863560544148732805102869221827093737635437189813407339304798867663800078088574030949521,30506011845625926320801134119922834,1664280615443638488827203430696347103387912793898462355,1089019231019153335508809222588621315583124,1592496034794521374706001814838440868686768037797375125,1408686131862030231182742460374964492981016621025902222102960470379325453875662424256366964589745437527192572557136891296068300549271,289791501119667565757524818067067645081,28559851265248772635991076624149659,368943106121565880305695968624433422631504647786785009329441507202106360368335990379373182126352985666957637559720475493635566749,233962301495612646489965377941788437662,233962301535236401514927777199328079007,233962301535226727747097546726480325792,233962301564954213651331181950702234786,233962301564954213651403263748223282339,4912451969686253803995791797412,40242836260739172444785331632647339,165118661042306708477925778419719096069848748986009781238838548179355243816694298785721516,4660951425692827997176156128677580283395826075290170569408251230024961981391938101569484010760047637920066852,546329209269126762632302446688593689638892361587204096438724308264,344805736732530968754394463871200651933171432759221096687860754762535082704429569910906738531619728761470689923411242,107065778460608850265677198616495065101089477778196250826485036,28559851264043978941089957041188143,16950243382032016258489582540312572082906770739,24941062413523633851112560286411064806450616718774927576717876556344085052354433865179895038845989438744235222021790813341998218385403189,233962301555043439782094423179441777975,233962301564954213651403263748224855352,3723877189607836898926196862265,204715715834702797046487874998929108283,289788985585893656755284062024847043900,447606166437974528901801482594923707482724822594568421091072650565,20991069220407744657391190122879412066151369632885136944737204048583430115014835586616208699627953361368653738167519204715863,2562386379444304767747948013046806711569034756281479891898158177137725094556525007660130877458214094586412806346033442166,20991069220407744657377749466508071533781075537318566152687817229743711527114700528292845625325004410166360644177382456012204,244591987850332830451106925424691031484,38182532481019269939424386466835686151618805226264851903839042507804501795539302752046899845159979219309832547773,36347989618887512621907166960299454,30506011848043778158188775535848895,1408686809526929360758689985573962727462785604007638580615729960927727493937961636785216305595423615148324765823613727487607041011147,85175122133508940499292995526119079468504206339053162094407119,20991069220407744657377749466741711419085443247712181216962634184382298870968447274398477664235033501101570004055268547210704,20991069220409849006627395733912066283898321442998255561765996670822690403767560404483098592203762506280745920573016209731034,1408582107127341937741698362543651361340754110503159136518257574963851948847649754559598863270122666165007406934658194904199103895149985331785182,4536115777825301100790985174497,281811183622982011441178835392545435106,171958839053587632560742558596487146332149723549375560642512912785004653854002848837135285855001858510274078907768548131619319291,13045727517036719101590237639160722680409099958580824583676,16414992837470811285772379234982570520812629501,30994037522091017821628415673839102,353584464723875827563219691251489123839]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 386891888689042722594325786315555946447695272624872109778649139424146530646231319575923275661986090216596362104255412195580021134763567609972231062357370775489212785272822148786107526819378472443979468925271105659992866971246134656454309641797969069941614843181689124056860718191937671107665127191672987182723331244385565983075702348738494988466182260638626501987824804482555368597884286034683217273266636492522496300950444547940263230595664099060057977106176921917726431679157080618655079604898179916077859450893328756076857719418320841238855203051081010954484554789403125928312443170074351738500515398504543711930970856595893023214529348942467188166243667095626278384098299887742773377724350452462914259384389024337404992384423432658417936227977688995558263130795995851641530146578249342193242953343339066898753581349733404938202389563379677010823102705713843711886743678170350826054593574377675839048448085733792720798489079049080328888509382111211651633490987818352452106802328859452898494247081910615276620932271187562088415126954208625149563377516501309174702523783166329954187098970370409024385278623318198359029688966159050032355492366931791183565238346687044729433747819136662316108102110902095589159896952556613016673642333830963060417178781713897513421121911248502956915819762024644147095336077103816346257360934705008501948348346359802848404440464927012896902966026305396986363815203857848306547815308099734772457718826621697141212819164450073459610061263055700233858760154526937716727129898359504757846554075346241589272497641354348815881631831460993549398874090541393694625882177810287675184031419487894108611346771835187281735541301825752842350666491095233278973431322795161402575137213614719922258753759103611259322961355675650829314026490832623097416446253624126925030662033569634538869879149393771109330418780339013796477619666762977548715163508406902393432453649195973914229201665390414543818366875848091968933538858928962502144541246798720456440184988680440416762775437561967082844096128418805069410801052666509380950627995006602645465998133606979251111303036801908837783535521235577850789816800872445264670469118730544216529348482356569379447178693933638065314119276317656066465530669703322731620362660207071654336507946663584455210225764126966723292961912024903295004504857204158553143086118239409124004930436558495172932187149024875159704150706165287853382020246762957194116432618461374821226996253146661064894320701251662952938843172080389960620587455323398924697646917487490625233608832828017496177040635461554253332780555523359637849630136945496653342268093974603753623732091139708986392367259424714743734791780483925525513031994874091923388805488340870649023713200117150917377392686829392582873167366947600070220187072044895878802705552953358997149897414175944365165728081888271547799708844380967753647324994189906006228610611599046306231035055700392877720891240390562268314782712879173694002907504897255813564941362732011146546938973342834925137689521262033582606836520176361681063491310990742204901243646693235735808141571664244717478397688835985)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [233962301564954213651349196348943281665,121319354978374359577964099074269142554329829453323,1687921514361104516017138574120820961127948,233962301555033768375591555938642800144,36348464991490261164546344451321361,29856964820278106541585164924268050,180786691055414826935007816193742941717,1499423606410422648277332364091629995953364712924312192307876941535469481303318884211266530866,22068687892321207279888501615799907,568964071288992016604906118912035847972955963113420989704747893692968957555889670540316241168757623467821,20991059103942202244089101753985289696374813442327165075795296706252878317947387077549782021812474409200105532734389033742126,12775265998220678804257770508992953493184820728499219541808,282480259840117746647797676485285162801,45367528243375334297702983137085034905459857734646979351158638323940146228766752317751372627968179269917191437005192840720178,28559851256788653135966705682493235,180786690887019920381739585985157639988,3268310416200443119517873319734,12775265998951518836801695870511915566751999804931871944503,5003421929948979708330427592667537358199299192139566548852975169033303353387642424974515869128839428512247588553092083512,289791501119667565757524826864502845241,4716002118273135931316213534113065785594418910506046559950917620124680851143014308330423245946706934225809210,24487568622627189143082147351732081937617268540,2674044787859239593324167933757,233962301564954213651331188545892691774,233962301555014424824607952324516163392,12283359695003922373087546697964693971963417495319501858239339522914002727891500965379683473534792,2896563935180319389331789792725976390643530,40988032450142041825698029167591770519698923567243493454526172043973088091644027499884264313511805827888923230568051873263435,2417937900687169955741003706944377877229859968172684593823703262859648611592368008992354226665472225296344743137713569921500042080076,568963797081644042624953122219692584831858169432462640381615580551337978441196486923625281526577320013645,295172730840964028971106063632868541438618255091632765392141197384326438702236391895832188691193841397249925876166466538204933966,40242806535669791144319127806848847,1406950368939949107073995426726954530306998999320309585,4660951429520950776456412197953196520928804682130891651383447951681756862628346994721825463975816196517900114,114575015434704245785227423885705013374378392897916774901965512225768145422364105452086511418458547459274619313435989404781137588161576872524273575636820,30505962323187766345569868097269589,348932166708926524136348511668171517783,1307705524235362103491457352333503247477071118604857828405319833857885,233962301555014424824607958922659934046,2562387610756998405077064035091776282499863182753819015921245154017269523457575773897009246574244420812024655963001827167,21696115886713367581569410883856090192613504910596813965340516,1595404420911704179633527630281171876694242875129573222,122767824947900645568615322005987208785135257178008508433539825977575626130213557540938851037344804711,1592405421380714755518802917125769275776385130293178216,41979636580850028591384917302914525839946011250164170921043894676579060463009856750020480207513755617286011437327866531000169,2009122805207763683062515743160093160615788,69453588510942876296872773207780735399345108177728149372683174779708823258812372324798796921890254701,281811183622982011441178769421579333486,4660951428426991653852909501033238200694339738811601008948638081398602175288884038261170861226332255217102703,2562385144524194670354375467201655802557251943367404848750420802018246353871846264822491296154618018098258575031871319920,2009122807885527038957004798872593566379891,223313372639547727800986676800262568903835596497401792879518221381724985454711383062065016,568963797081644042623981758118139784391435126191948999661020567735480993683568659254263442462177736372140,67492380610014564464629290087900892619781348361983244250849978343346991437310163323008626383387340741517124939743,167103040607650535712067670706713016219241315164976671977323985255682718308312185142302910963043691994941786700326225050559841025908321398783]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 21072653334971821518355307533660847323970319244862023761715186699065911704455125111019790025303151044431794531618164702872431788801953274243684962764031681138802769891978665608516326752133430257846870866473016272721478899653688041531880264537307577388780074618856301648589869062004884376506325703536806835859626464598809733922515603355420993335624574295881669933028013815978300755830920677072342947857108321161944922033330254500997562580447136894299357828596573448041891338943888419691548723569339015313383679004024375025589619035455493655928937379222112209655614411742983005123803551585513254796606835464383695546718366282424182240389962983330893259289493101691992346757091846613327759032344811051818097516985799195324187519779769708904768039177289958125609749499495379855170384715560556725414132841160334519636890903764554242326810499093152503149115478865071115386968155083154310183711852436444269604460766191379367151968789760359467336045272818785997144948879984051214343435532106943916310960608412800643938629816001075415647188801893963001877795610852294965619856162312995591251568303492265426533604602579650171975818716513472768728943280831799891781749985300916502786739354122973121317944482851502736228300441261308556764337209056782862928579663105437233942797128420062522369172479825352906812593436177232590747257972089059718560194714274381304072300886157652571852169690021277527713705018474696090988568993486084266597243165509330554455045127918398214987598643189013755209032583134171345335657716047832700370465955421504741776687089046340993558546169620364722370380026679226014486472923990352966403413592577320681394685332728349191823073083574018947474158684315188492958099318516127752505381631385912359362892167659137460863839287007510977023490566802626525116675745191653542488663260649729358577081410641303437240213247213656658991105366884570236066238533995386009772748969126256895410556949064080570338080682351194587818397710381323474085090488285269494243286472093661343107903664740054599863826323016746230693285158154546907533795420265562786542228891428166448976760769744254219782379933679884996995151197993647732894524867962786093499248982656140522445308139221016548181120820329713431678238220030464366009513324953834549037321844951060414678838531445205174544845122027178431622708229620949827255640881187470834015574267377457835187909364266956103946024009261871987401832332719513171737538624648539707247447577062439726814655426514892615560587651958791134804624865719933913662329470704621946734893366583044870902186495623944946110484179788284624722926648177414986779941794584309154282032698527844800222874383020836234250760196072175864324089620972378802581939248684675595615533846218284009085033484030830836189442212266221945910743111575557597576107019931430130421298788570287411002497158711964505646283787973825861637422473860027979060275610627860769258699148423557925184917133601246661683293274742781873912041561735142920220820057992127940938306352583037733674527948122174095467026076294803660823058321521889555054)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [30506001937267399876005604162711869,38182514079275647887520297974386609736940291169054011482976229385771065147873770712182301052612608706105911128454,3644649025912854795834472444304,5013508843535256683809226830072872794192904872282298447253506911370900046548452461342279659533187133860290317806223864209,204715716399246984997026656185748173202,3479275619725248328994404160306048305324994964,2562385144524194609874157928953282433639503594034077768041418054962509560296311899114298849373127072055450339064861012373,1592402863396037503262206090412743334003972336822333847,1592403594503722544380508974947903811350509427505574297,13069553034742291292196923496931323401928383117491194409371,88065822354778916904000615941299499787845015712156,194385427414638031679541371719454257294722452238749,35957838158070603951602345933139628634022860435648894715670942,12721219451481807937169613019739243611217284878330004667654783344752880040631078104280869260950001794915555384595028959815580324974408095,233962301555048275485535035486210896288,281816538773349146078086672142931603873,2562385144524194643475524449603957221124093375454215527443996020900171293438060817214134718614756378223430238247711781283,41979636580850028444601005879783654162833478749463442525953170925968068845245888819472369119973263432213890592240039551414692,30506011848043778158188784126800293,244591987850332829565536994730944410022,189558958430644020493737243981165355651492354955518757789705136906512400685821070538858870669836719539145282221236540940165951911,610769278558225062052054149498532933339271609518406725721910120479238400160111530759539700895402496417152968492691880,42269215117471162128214846781698473,315254232085235109345185244914633355192198725906946110444435702095474237041231413035874718105741317803381360085283242,312791155337426099838421103559710511948271191382458298274568531765936928868335564369303019355095945853720129752379819,315254232085235109345185253064767039165240974611822972530286136647030740882715486380862165939679342693272676026397100,315254232085235109345185253064766553475782217549350393074535629661749636308165806450198371430839154844778318321004973,38182550829012025649015548110971341876780904746207929868901002080993132960467936147188647060685888121012387688878,4697654129344748099821586207468585799128556615174966968532999713125019137540417364395070441074107561694835119,38483182627592176433738433217057613677659430744455212540675126108725380103876291863681798507074989684873024876976,522114764616317324754614755345456156741166817094582238104049838743027591565555101652280769575837032075912944510153137,312791155337426099838421083187858778894180968771535267436346458730951623756581014855577133880603469729315467791806898,38483182627592176433738430730320014822962111900611505437394455674779475689696945941283675765668823104380821680563,4277166614813527597926506278424808118921393260878189807230758197274782942527708949873220307000526764902793242291575304628,522115065284854443106262973440528334844096645209811267286138548206650467759174091502600180581094509582789206131978677,315254232085235109345185240840561827504282428378493846848245298742852721708694871314897574786681101784443392761115062,4660951425692827997184113786157009938505090360246538214016101970948373015346104336812415781505845023121453495,4697654129344748099821585661033670691456109386950489158109972645462209342137388550274466022002322089841897912,312791456391266514116735370125077839783093916168494242554366701396989651117744985700545982255741510975370634515820985,38182550829012025649015548110910633473898850712741696684312767115160557746747556787149527922881547362099724923322,38182514079275646952903741632650989067707078266040029442693591557325182285458251474663473031712211764761539490235,312791155337426099838320962870616585375860447950260710996024420739603855291456943987372293993506420724231620561842620,522114764616306125209917224189739820829214928778428935077939781972676505871186587211381383857391738781964643090936253,38182514079275646952924112987060806748143047033688619517945786442174143242660047760084970631028839156890124530110,312791155594304672539232337347378333032463786151717515300246853439537975635239789722123389802216057208571296827421119,157801685469491919271240118959746631813677440438328392575683006685489452656221093851981817224786390860483876378479457478795566164021543547328,180786691055414826787433848210903544257,1480973334645177345138397129039038009029059,9119512736544658969445906408593870581989453252736667408287341503566214085223034620597736301270196291096392133,610769278558225062052054149499030256575681396160562107970056941319338856310908878476980164872295655914165501868224966,180786690560200123232940349524533293511,28559851261625537006045940597928393,29856964834787577866380953269088714,45037000258980209998253902419974783036072344700535279459106415404382318222440212824675952949288670807518980409936194780115403,1365044731868317484069351657248773435774829307583803854,402582038136814802204471761,2009122807885527077645582631695510617043410,28559851256788653135949100611318229,180786691213871151963032048638804373974,4660951425692827997183616462920600151310754817168497733241265767378625950664053093022275787331503081985782231,38182514119591873565866959703170567466270467932646571007521515525034129285698276939152636665428113455303838773720,6770976878199772746317767264689878789015851283150957826273028389782968899991051345556328279328595583965442521,670512476541635137553519058059565440353916723797275107,114988363820762837567218544295926673895,17363000514100379571524840166896114,17200721430230537642048863770620404,568963797081644042623981758118139784391435126191948999661020567751818537170528714254901743149841815548412,4660951425692827997175658562503801113734636553764446205238046999253608414187816101275978851423048891229123070,157130338340923956260284398272289849025302354997759]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 112492273604448009565803619751647893646860248787110249733175391576443355006640289351473054938274765616712202934027298655498682131765065735236714398271679205663800841436280941853129753661789253277582553559282342613408421682090578573560960010152281934105507670823848379399581965063132039445169395114884172647417841246826318858360798060511124191942897765718304782686325884467413952986652650060112639121639659167008540539641776270847145530132038727701958400444870096056796202070205395104736938384082865273954595819817732179994986462712523613648899938541618659266442361471528282010182997755080871094929509708735733896713901700766201978685250850539167917974638842669485975355712292660067868923141418119377069746057802138001925734417084146722489296453140107502469835919436429026589959804662155244658977505614349689679525809972398854175537532897785681771321950983187573921593010471064734595733750950736912964271018885119349376918620043699265156177120723273317172242780970643054998116666206124486926934338923700591765978295171999750993518869668353430639013798516509991216938855734119494034865616920991493202753342738682433098979493487991940772142662782782289479580229657254729210659132721196413433104192873208887690654285869453794120244134816135158531117584333078666303814767852585980356128968984014146160107820093985569007508125582010947069064763175818220658233398891977196298370008097744398292364328573323331117027573629834890747794311424285133406288525200789852098504628427229120561360485449180674170228804044209206292786438268119703321722570486118333777050161484527775706181207298691159575193191048171608380511118161535473972305906465398197463591330639701017213869477432248632900098309238488705350490056353323667999431547667192467527497966415034763839709549957065755484347845768442526964614726836292533611683130996668397427417504427637333917499733738926719401996658169988993609008090363797412235167935470068281885963133626066746574457029427413347358423170573367286851050605872825418358068290520845108256202245924263106074556822354324806383204800593477354550467221070974417419567730191722220843233909007495223862870034098917426302362792809617070756619235292223586881170564636250048643991581854778140130948017914154422977847221871591011976780531476261479719037632644084670328665240756394346203271528824771854877782817464626403920305077510898666589015069517274455114231820603211828961389035750054414140660853344940249642725434895321699944781329149417121318418731351205150722655774383497559820044376892549601588522297519796759011325280296293929483880471336660679541362515351489831827404656625323915656362810470069305301452690301525991780435133592504343062850676068474019123058123406135415558838386584834217819206321588736064612745808064739428115717321043351810431317619111687434877011023746064770163415696839062102677626141879339657655573127185559002194697445869699279113563491539533472116987123325164464435054186251629950375188010415309750282596634289960060610090275296554765948260533875711127600859725714662377358653701029366206561999052342080585302614993040243596136047756197172000859419769314536)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [312791155337426106947753656861355970992050785924348841372664943400795502484789673106938869381037311900092915603583637,233962301555048275485535035486208832153,5070913132336810622118587708058,4716002118273269430505958590993215474451054507513209228983564910922802541243503197063284535981083369356243611,38182514119592420478717372503616908428309287129070432142899767217385903428730351013703750060813267881079940952732,38182514119592420478717362556423679397991795619830670991424145618271984917131449883954782543971238523460477104797,38182514119596248167485732827291331276889251457220039037928208740035730015692667301703381451836879671520267448990,38182514079275647887544752353781549478789372199247862936167703676540476959711578974009710329072773374740843836063,38182514079275647887544742406102623569975512517314924020908847006495056382881404397574553628209768746580111897248,38182514079275647887438806588625579557903959841169655379247942105257879584664235632818929082790253874256850039457,38182514110632894597074256945492594338493265299008691669155420911393797587876051791181826230878003428550812742306,568963797615653039238301812049879744999091279641904062758611744228262955333987304895745769476740234719907,625545030881879713451542388336072077835410448933009638407106715130605166731083328652356747022729469502550526843269796,2562385144524194654676162271957026328655230089040167447575667598539360650393025929043031920408159506412877760889557725861,5215247115260539538803393368988789077418338318181218804304717173666638084540829461609242344806179194577032333811142210214,5366550819054694338978544882973340554429844516979806119509638620338941656143378750357073127224937270637729785293920383655,661253098997324129928010504675479050305218088775146715239820486165379881659917261041552208898363038492674888793436840,651402597448225510124940744650443146853948153957530353572833412814318451217042958388698642334641809582473231795860137,646477346673676200223405864637925195128313186548722172739339876138787735995605807062271859052781195127372403297071786,656327848222774820026475624662961098579583121366338534406326949489849166438480109715125425616502424037574060294648491,636626845124577580420336104612889291677043251731105811072352802787726305552731504409418292489059966217170746299495084,641552095899126890321870984625407243402678219139913991905846339463257020774168655735845075770920580672271574798283437,2562385144524194609871697138331673300374865973870648593794944808659973472004038024192051296505552390096762252721981076143,20991059103942202757857432482341248147138356429364811485681696022003796575506082880726352415476843588944183500968063647462064,41979636580850028591405075826180376571627702521813356360762558601644428490249180917660825109903842116370994677274267309159089,20991059103942202244068942957213067676670902057948353280327743014219833562947117930422972963915534323295765911440862528778930,2955837852688968134831372933077232717313649210380279182041803677805955511988229928555227085569601278496559854552881315785888713781939,360820050377071305521407828744779384437701319626498923589087363013422303709500723700589243843945468566474591620224769993394467508,11539956782058857383999221756226515580817436991194531097095932979064251542261392794678786328207052748514761894373842241920243916599308981,312791155594304672539232312902448929531803671411832913910560910637286052622975395130226519044673639829635405514388150,5366550819054694338978544882973340554429844516979806119509638620510593131168648363913542566606527551888879362947791565495,610769278558225063692659079303643550744718281454732874670505450530474957536264013205946144944482561406991699657470648,38182514110632894597074256448169357928706623143626443522334580810937646790528334350717849337718506416017437209275,568963797348654659748188051750502031727897265316565997464030147984882754356209839173165700723869973852860,2595390792453433684315744176370454632825296698060120614848662170516167924865925003542563459299189942822053859480410223060160713175741,41979636580850028591405075826180270635809314851747198489218421441912984281015890621295558189676095901879810902517512249914046,5124464892984303537271004506788993515143043953536689158903379891894569101683917304345853529586933209227437193043845952191,2950292513300726505112216104708946549906776336229527548891464596135450021772070425838221592130113527430878351770153700572153702888128,5366550819054694338978544882973340554429844516979806119509639222940708252899267400945123454297240880443766478581729964737,5124467356060794467707810459704708914374083647231788337583327516328605740682863109573608642908249948708789144495151231682,24168796268959551529879274329775690136836311746392289680518875256891398159930402579843953830584846738313013197998708044825818329356808899,171958756179494520783412780705489450407288029658712910072444870765906858318365992565018244246258203666185765458950351789519647428,5003424393025470658926303357104582962343606147171610471985114801217452163144503697046111804684250814036173498955763659461,1408686130622419114257717499539369577736503538964297590960522229423840115551874191268797183714869079696072349910849841821814939038406,5376637732640971325656888317238977319563944930233045273856630370220844371464118288993679052542719253726879883567411868359,2562385144524194609871697138331673300374865973870648593790007691871249914448232423656256625778859551978003281965144453832,2950292513300726505112216104708946549906776336229588286938931298361528468309047706651805438762254824792261626487931092796902654194377,5366550819054694338978544882973340554429844516979806119509639222940708252899267362829509133701648347400146805051751510730,1508504272357902778131440728954543024119829057034102929802813336725110025277234759731126045827669114926743575758695292175194272150219,11539956782058857384006610233872119302183844807081344999789705603487314021998751443168369974992349216286732679648805318693699047657681612,94535325958626159689721624627007615638056443831865598747409882973540605673310018729330650021840530919927168237385744547212974882383684809421,9191500956760398419556128866231775226331226413077210796603254479966345549574693056079866403154509127229192025693380684812288380796357969776348345038,2562385144524194654675888865616428452164609416609905293588046510224077239351922141318854311498596957333716866846129500880,6110449276794632150973850846842877750066440566270492862636597688694498022893407097357783688927830408842818257,94535325958626159689721624627007615638056443865256693467466903289732779216179756455390304163896860751668671309692623692090746831001629078226,171958756179494520783412780705489450407288029658712910074101411235229088464157210264339580274248973566214451945412373800374350547,312791155594304672539232337347378029490449375329370023304430252329973065340221470860712414393280200827447325753455317,69453588510942876296872773207780735399345108177728149372683174772397582236763753235979802704498242262,38182514079275646952862994944031138723714142648438343313530775342278612672732824245698957789341979267220593816279,45037000258980209998253902420241797714337431716633918653374599685560958729626317484267811983656504628200084316295163526886104,2824648595312893696035999448032875740636540377163539224066955303014687400072582603543731596640529774973350419052053508829,1256565433397489337007393974978885965426932092424613756457002302826642618511391027711199047652681743184784,233962301564954213651421260540050715548,74648409204474059125790846602587044514478584698881475973763392057847604786916589580240469924136465309,1677026496120563267219174400007322886517663,568963797081644042623981758118139784391435126191998045512677330998077403747761387998714161706478692578208,4660951425692828050148540654865999044490791551627153445224703549648314360533247693446021366552362447624319918,154871776205268018252620851326902383538,94535326075083705023294523962764878694582505621053935848834863264477920042137553287163208649061610842499440637258626048500558427995504751555,94535325986354889956861300501013732176283624297273112645534876514548667782361867362595855739031628409347257065428398071873091371074387555323,2418055008900715136470278326444990356921219508778674491544539585762038512946989430559019622168054675529382541331323184557022500729855]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 19031087999739546951376780262596669898853279893799793205275218206569194106206587076888663476636985453198413919221098502268574007635805103304270582982910247854891041073050094045561590621832561345678625281944122076922285986174496341794677897438416171890611323973279917066744983290778778740416326188466548931474978592513572452488508235870305689923549748218361341934586873591407628793970621544323337203914441185955703248527486704069446348208442350070862493767408734748189932141934811835532448659667104603837787431505242217023085909405722483996280387883933355413059708898589969031293256749027887099804669516147951850253894787104356173445713284901063892261988344085639520258913385258271437862494783153033048365663437669474090186231531420123769440343243245090810471735979023652532724973536030345331456813933940344017792563966356449225640850390751068721290317120188897292484158946510198163703089421696165925089101559098103598054663768787212376677591440706322575694603748864754887590197220365555933602346038379653933972134788645154501335779433996842948713157986032298121716940496557793495193917160408447955026743741460660334893866596488333645265060536880657603127865932812281599593434575639909734520046544228105281004411602960633219859314528933267327043282372718303819278799976704430692492601711447012668644508349099684169756894887051058999629367787437890199301764454590605955136076210880657437337872611160517016436538626972799031751605047506312062976938280170047461489476609198408151593499500928292111433362037125292470141455172739348650152285162477641508535510340156069328650090344271873211182536270115798325007745300112285998986037159396519192546441305332639466666977407845804464459041839593252003433047036066613875979874990614767168616030060841995598484393590280006637903443399922387285841384279164108711282463710474370123910660453994837489934245302159709661163366978441584824237716634424692283094137794162080109736690385616789583262154924542625560993373470242982718642573272756022473392929273871088800537885103433765945722747210415425967210982332127965479940662257164483815310598049269202781988689577686024446252390259223713028914073937497280898494960278155420855080731957415956327878568527230956471698632503802971512552960057451783058521511950754500776385821872888039402549872418819942389806488059015263152186969559511183252130707609660185071501975507915745389821220469043871766584265394761113903849571755436184786123121152460883827634662859383719509982755134706365721463030102845365362721591349843646821779418525055076814488037163955189215938793609668698360972283720019660091271981238073657303045420000735219159232294492334479649692649464272707708763955736303916536852665742782998804548596857236285045062592308283231376672685879639171959995227458071080593758726205415047161559767210834656168426632652638418693189621315279658925697776715436492202000102977834154237714428551544857456067290633079292933084087343864261680571047330714557030628335292869632506776741114139640655230552022246530721486889377405232140836616555208099519260765359548391833142503637122207333087801363430527758153416235730976901020)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1621982886116389002086717561184789714772311735314463046134968251586348500151318212638341740297661143454939077291750010874484616072616142302196822,197995957777879516856288764793065150729041959877253789811397491648724182147377711503703825719929338800651742833435860892869218324564219638871,312791155337426099837853654581503088424666256576006908421631798330115690940912458936452632996997454151246747120284881,312791155337426099837853654581503088424666256576006908421631798330115690940912458936452583468515402731508303378101458,38182514079275646952862994944031138723714142648438343313187475382094200554308608649795086896076980595368508110035,312791155337426099837853654581503088424666256576006908421631798324127186911496977822311842456893178277106079880033492,312791155337426099837853654581503088424666256576006908421631798330115690940912458936452632996997454151251146240537813,38182514079275646952862994944031138723714142648438343313187475381363405134154754377168059018672358005069834204374,38182514079275646952862994944031138723714142648438343313530760375770248151856103085881091221006153976817396069591,38182514079275646952862994944031138723714142648438343313187475381363405134154754377168065063596603983395060561112,312791155337426099837853654581503088424675303274744263132757891843599191199610386465118392756434859935159327771440345,38182514079275646952862994944031138723714142648438343313530760375770248124615568748485971478723975058322683442394,171958756179494520783412780705489450407288029658712910072444870756033830974420797379968907017184441762756995691749100232330294491,312791155337426099837853654581503088424666256576006908421631798330115690940912458936452632996997454151246746851849436,4660951425692827997175658562503801113734636553764446205264985397432891616774361419492916440273922734732457181,38182514079275646952862994944031138723714142648438343313187475381363405134154754377168065063596603983396671173854,312791155337426099837853654581503088424666256576006908421631798330115690940912458936452583476978031096810891926156511,38182514079275646952862994944031138723714142648438343313187475381363405134154089763170166560735906101539694032096,2562385144524194609871697138331673300374865973870648593790007691871264889724893177343135844042184766998745734170699478241,312791155337426099837853654581503088424666256576006908421631798324127186866895487425250596173821741695771763487651042,2562385144524194609871697138331673300374865973870648593813045157874154478469162585897251802153711783171100131632565302499,44045416305794837099781229094821702201867836868469106883433515992849206148859431370472286407105303841137121221322462348817638,1125555034958903081459006427133239911998169583846995177,407602684108034669998964184030804536435017267221525402314903347375548047755903967730572869882541394054982221105837360,4660951425692827997175658562503801113734717440187269404555125612770273371146169532313395223987354911346111794,69453588510942877086230228168755755491417520517515441718382416559533056082182963449793983877499434471,16588297030789412048301700238827939986810185044380449997042110368905515192519904285450088808035816,2756205634712269464942929950982839636362369841993583126928576753878068215746319587246641033047289178888675764857128564446323858847231]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 6314609921829268209288819193491915667844216544812045460147667347167724423890725056206642190467876483939144183698947740622349041073227638535421716022662085282154262646245633130701953813642522659795324250528595384551720575884899726646867576299328147973424521103149663291401309627718656505418851441138355176018649296948035580449199710663423105667598394639726213969488841609245247553206446020079596724666248007140253899664410590371227311671983167037996769098295480321065166483477844810889304554582216888875124004220406679777346765811630145085547879313100293012912599743381870754976667524737041115653515732866178504124613895306324828547258066707067530241862990834871921799363911433416024083867850945407740924431282149034101881917197390446554036400295640583001695637865609060453193395698145059827673384256858253878309630575022725998619439174461261203828052984236989273657912266335883566416766473184954974454884756732357302797304846255475964676157760869209039074758014845852218276452354949157925698631002778425144473033679959735871221681753769890503408855644432403912398591059056536966285853316775832614814913610372558808750366810583919721501580036216740407259244675391282804780999510421843223332506449473970733213967520375031567425272596761081321497585608976204560450343152993531790858355393212833583327003688504244634564189330409509386547865318148547933506663020973755546768278330458053889878355397480221189518395063284897702135657594285268040397939910392834168739494229648282597975526784985782137104460373373843123713389698164812904829623564306419071610119031669526033050816600240847927902196117105757091694129298053837810294888301452433637126861200361806209981608029848192925321512503683407473354293251747078866656867791102282856315334408304970296912479527515767561131044147177611807927130262226339267668453492008315093619281695540364010787754527398603564359605751549916323413281170042728290601911804987609214563528489149532050686588125357788039384814482980398103864828461700721710491346298143191461618639667261869979709879593616590813636064421534864555253713871464181679859294806429565662289995328785950957353884005490977711739074732574287820791481460483720032021232247030097336679545429635232517790970501833079002228788354833709553751221969106786937690387266937548913899115805127432676247187805159190015932123783725446856687557759241287576506196584682139522904344893868538894933281798499698436145325635698274879978592266126536273029978356661462288086088575217783198310082310629992978400520097981810070239996259124547871789304937992954715994042245677276801003308688811481527297078264709704353568975929097003592908068829258169412099335917864292380928577160582586373818220169940013910376323460513048991780331249228242566875853375043500353770792990257089309855169772593648724958155128436977480227754501132437227564223375742313301964961398126603128209061044763838341627750576405536578829)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [5013508843534999805238712601949761379009008346063204266887281663451766484653128183690011095581794887587399298910093686274,16588297030789412107605343988511011876091464059064752790505685648418318598381996743406967356241456,4660466868015507106100423069263275688934155459607801609652712357357687586330977195338352511941079049502443218273908667974,360820050377071305521407828744779384437701319626498923589087363013420294889750995135989515289097174376634476838032384437327607367,1952131423417323941584861722945041917964970773844904816018558241053502831837545159019727739751632664706808701083352762075843297130101,1113222590450879635523345686215724586961857157233798549988554351669821984740918580111850277912052408366933,612000591251831030913362656779890277934616546822078593862826842603735456574905597279495378226852197284499569479104350,5013659064134984093543078328685511795926580520975136289164864733812572045667968267794116505352660300029517353910091757415,9119519460973605974207248468592900076867773457703410681208245958446358326002914496066194424598958339063396224,2723779459450123829252565105376508089295536244631147680597007671899794404536828093583013204919219473140445039554226927493,112330628744773104741812739846245554224561932281469098306175245944905975562057609009043302374865797973780285097874823631965106690769508227356266613291007]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 234845111148947300484120587379567016456400015882599306975886698076588823908266653814764834040675434357351339813495923704879791063937128142130777540699121191525797972893160938044864088751680595534005751704585309172088716956327950721287721462970293561095581259543544392978141715220793632610079981956268502665505895941224657367565279401795994555075417062117650067466474263289084707034415101236238031104280998205177836447834982986590729485607784273875603920687825894945183471294803826326720511306177886143896223797812539660314036976716157822002892289805996831515230603725740652639124109504933031117945664584969412146302469632924660400390376567165091577800355775013760458974177292401070008641089502648619677835440690464073361914766581949255555350830883970827182869188282792796213254182120266167260793838823511063313283874871752352653200254724431450402235607606006849455121413712413833889475008184587222425315584044192821954693851316297351592800749550771959080532720418934587663436361136290325854139104690149045105352337713821226733332353949780475916238838500123970581832206204320673135836361922655881584139016498764995686817479626688474522957925918040128872739632054002625648174463011537434630338886985108787496060806165605260790342208946066778398705927356953843563478412975759019584730896869940432078250415797021054440849517055896377088406126660898553962183168236148299825822970929158899600967737681930964424260587575680496004778012273116358295325826179233773051065149245409766020498847714017452363500620546177300240539665951980046181708969664765590099249071341305785023954632941938833226050427074344375176695824840470891424283144820670676692202950190729006028254327631538190348389978893345229585457066542778479502189398991388598426148980777296228761353140555144725859199181853276210197337912104975450597801983484001213507027184502300934477592246836288601927723860598144518651710326780155577782525900216524454186940859784203927852828831763393363449117799344718653510392584003397841364904552281431371067778826859761412898199670070477346111866835597357822449987607246383999854054956936766066831679440904083369573721644426168503817597944669716095939834327383949147539141201350994395978222257237055547775560621964575795036743729067382440955067925861546313529097922328948881284665769622345169041295244884474321241127575199009716128205561960787649411011687380869118268309195365602780108829831164500246072465130625192875519237188051396010993184176032515619536132724729405983455424695286719026484117427103357287286711617209551129151670718430389778820544217447672439251810537128967462480797291386526183305966862189713440413138507767999818005758462441215627790632666163385351566319507968779662584838329211246431500755419777330694052296115265394522630591747154422568348220804921035100)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [315254232085266466592829452103557449617261753418840125203456623074124124462567946658927351024186560635101986089449692,38483182627596004222757498493059806337211589849081362100801422992567849847568777031758667479564229707527843068127,312791155337426099837853654581503088424671684771955597001650905250317669702489971778097591488808626885659081559881952,233962301555014424234258105368425576674,312791155594315872084196936146283401508051568167341004485203643890283451094804527860512451372375794252724191214287217,951960969014134770864399025561409989505005158196803758575591202780198871042328582586672726750111715146102,2582562669242502918966471822005983421258022391894154527927029384459018285752320326383958052036650202679085551359105284471,312791155594315872084196936146283522954512772211312900263859922238488502969312251182111636427561153576660844052330872,38182514110634261729027946306919360535650826192302368711572713429712701904766282618573944686303984650234642938233,38182514110634261729027946804242596945437468347684616858393553530168852702114000059037921579463481662768018471290,3644641772358009209633389459836,132938459391451952374420138976557152638,1073195599497080955697113769366027925216718667984949089801800116538884510207924998989342379964031747165559727637630027424156867751259676617062789,2562385144524194625555378860959171289569542179613305058139103533563141973156255862023625379803361099666908812674601171350,453161253772615786588161824146595954169797327652041967238380964980614625229293460296172030933544360979404837162695067,295158435142476801237915491570358627575237860379997672117491058664978350244975107074024795054117329495994696228229493488930109852,1329339804986473839910827030829672563118674330131347637853590838646097294952579448916539232517764011509366934872349846823473356466613574380403105,29856964820279139865432096084900258,38182514079275646952862994944031138723715467837663402856239182756376858050872856196302300447358420626599475001763,312791155631000650395307117336923365971187366751740744089938724525375382885948721276414751536742682661272684106725800,2817204367983098890320846088939490440731541233002008431973272757663964598906057139413588327145162264888494410012871937925073523030448,2040856853629099231170496252310015095179624975506259712235547072837951387851692189317203927515414657585074246845278934526055397046712,312791155594304672540166872420789288427727176852365674407745661793536907629470486399428072236938292193241684353595863,1786179842640599212730879253995166527554799702123212839863721306439860873891199464,512264263067207505406580384296811374899651732451914255018335606504436277832584678969269846518616457004810027684444654,312791155594304672539899874041299053250622035031027547927051147255316773797483620412872860661188359743681437433444848,139941895207578854206404236587231535846507333225430325989038232441599986014642643337258830017334781428741045911041585382896218016127018711551]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 181813974576046393203048023108629333297492985176964953485382896067745279221090550599054890586938612880620008209908638826668610657011785544906732637028157980151241078741721906627758499640850209632535773728020038007097242601243855041824886791359408458260181984604949675245673877743683508982965951174730489856840981946024339921210905394668273375987220312770508638471256709614771223243989733712314655555510544387917706375530027094094814546111562994959911021239997922036946136834716144577614582167005910684229959190997007835263122837748174161453228681116350248955108832343560428994045423463436470254997563233514652011564585612254115620479865945025845221859326384461535592629857236470691910429884482363796960970969452145423859701145772622185100262537938926783055491565535275200951519214040523708402570443078101025124363664967275641936915028165863526067302765191864275257110424078907308569090571388666071642701276747645731154621307817767569164893567348761431787733421228052575057094982659593835833973329293858399749017597000246982239056095109961774886727558893077820293743063152805992936035711732112878653574170211937889646875045818888484998427753566103748047807899145544320767620681765229620832425474162817588096404344321496682177929161492281923868547124177341798524795810483606025809610970837412502611084823483465368603566639753652935996220881666917328286888976527131757374295901151559127317509829638278170074076721991114489029692155524536608629105101341475923856854881907274985907594671252681851600821473910702504927390341593626639260849376323134890158433647502247202834289121010780086246101382992262214971281038839207587101871992077565821622060231287865404279725118239426429127965010049878298381679614170400809588603008131435384598355996973115705344241620326497559078899265705213688128090309899688581321660879619987231417152196797505785973180233904215963960851120789450818305279148544010571056767985015668012916703345992977525180128551871852630100347177737651407955893071641367095225099437076479835101307013528145600877524932113923597549061508659086463192245296274093541574165566176737650242438191768477754218088291678890391851331765582878042903305620808152590209776831021201358991181193742207870145690034284824058429935247634619007061556346404150160129461130405375004953633543489676183434690613400091752135053934352699031601381384167498322608877065547447409006058137684908205283573406764707089213937859963811215267165476783619001117946746996573003099026986325069640086842995585343412280230303174510132669277551583027100931627520194979009513752997079880489824771366187682345459326177213847984267772595611639687245227127051486975774686900712930944850013330736216840418044073290564322743309961210257913335902899441338483649634686065984578447719987592525221634079374559895173095544507555333027411159574661773671073943531344816402122338780584959165867010505753776228)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [11539956794244267693984373588147385986724032757151856632552437727807755767503481314928438862984847605929927175065884991468660745813736042,29856964829951874696118778789935724,656327848222774820026475624662961098579583121366338534406326949489849166438534563534707303160278786025210646097935121,568963797081644046106458610699727296053398839198561457954252476103375713534382157336160995510999689837448,4660951429520783902469230876853009409858010185871938315092638838184104750002735883805748851432845652604861433,4660951429520617016247897940072070901764812385201192312330608415071698788341710941317948612381554070578641919]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3224056916022908634889060165319915097164090757540526297196818299854555881741191619709137014269193263002533180460486632824933648961999435720144311400415803327255660603742778447355750301682963751609684166962189790058804486169895828678268914726909076389921880985899064577921625491251266383823901848242107083086033441132231580644105315753554819926795891636607134952410527797865189388256365471985475785401356840192574396858172125314429490348796337551215049959601944216611123019213852899118802215646948001252409600917203490775533516657348069937396357203983682642031940212900676686472691380101540912620781819250787068115536869895105069390672597871184581323115004654035406253016882583301208913293570666876156897522031186649868313458996791365537073420260852945056812783262082348194772633405447901814530174507529986040378228734347928133808402566332485172550006094438058085672489644867134896312667125179502841217130140277150381346807215484359679458213138576841464622105853908919703018810019205164807204554177207660869890121829369197107728116704455818158616544607904796703247830522485064449732426525477333974071758018525644674339659109880986599459200876153280860783679099044730391920068440017359290260029791370841667677786721266328256471567654419863630542081872612660038193742700388566040726857744288605389668595679692586794886585607753308042742353115726173885836898929651334072102913978070604294918323214781696100577691217211094293980054686695910485221935686552339636873158411939576943081929155268794230383912272339249050982078140630270751617243315035427285454632860324683414179793219923885038835282870769941820824627006294486671012072230169687164804852314032569680789923851249153587513537856897279246349983479907391550996586528855646668689275998283680834197334422649459530687954922421504434982382369834017843163628382440813001112758838144572541772498743841506911729396018595827040295937316431539981960832847429682483280212182133493298158909232460303343059432628211327073207142220985480642444855835001015174606837582682457416707443069103095443642708016413743876566102186353633929287094009712783830482623031199448603031551234793289264174589786658083028505799886845945083342558695881440399108101720168494586321827699722427526738420157219477506456897426873492023386707972885618176679918180754853381673674431764905131665942820572952255732809278316059085337724118896605920940807035599691231524746316470114911943753643144235380650837734977495935568541544837512074343126792890409561457837715623244111615499267862989804402229524790840092413340446758887878229510176559366749775814649858403485195564228001105822809248220179264881211575916056074060518865714576916487119047735405277056300308581935079782023762213979848809003289035234430956995054858330646007998631992318809060861355816364471172519345790812)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [312791155502564727900530620862631770606033326382539057480410059941891621469639296972458527829136905695348563416038405,568963797081644042623981758123567869966120147830905529147259887137821433377627779613404525068167623588888,136964037370040206893734040991650229496244539257398346722585107023940772383547299280776777345617241185283801282363631602433906045114975894572,568963797081644042624406746593754098530662070771168522695235318311809537018771918866930127779672140921972,568963797548927890291341203744268412118184702773892698040503756567177627868734858906550167254838754262133,233962301555014424234168026778808663162,38133128897534620452414878149983356,312791155502564727900297046169441353093437441326123282897446697048794268400427172006623252069044976821690886990707838,4660951425692828094974275673939696464893843749773386321803009800807283451168379172288124500998638000972872837,171958756209760191904382753605615037508895786214170812822479078907427080153057736479556919488573682588061695095477468635871689863,131005322204239607639762429823172963920522753793007840600040419587428210782179162574885374690574914982635161795590661856733810096646672989320,38182514079275646952862994944031138723714142648438343313187475382094200554310602897516190551391290789946844101770,4660951425692827997175658562503801113734636553764446205264989416651700707381333390203670117131000254409325711,4660951425692827997175658562503801113734636553764446205264985397432891620099621978538805581445006042043890834,36030112684213072837489260086520177987739968892145970533638853933987755823124787299451676862093543078176484592011364884659347,36030112684215628106932718255006576577862342568298151599952810245178857673998414061630564093049922109546920791176790266723476,3107082175728649323029615841110590468759062341869299834081386164029764864399093440881972499120133032401883822870816210069,36030112684215628106932723723300278821845224694080098502632339322805469925991668333156042720309772816350433213219496047787158,25453217183569095254258612970377957120074238704593304240794715459146626188985457646259138731978546556468515967214288527015063,4398207114772415576233797462368861364356206591231653796630983238950881665139628876612168981253348280484256273335702371480,171958756179494520783412780705489450407288029658712910072444870756033830974420797745567356470332335658591417884436879185023188124,568963797081644042623981758118139784391445000826427148553196806762649797726226162163718246283993117998237,568963797081644042623981758118139784391445000424692637488449237877159274640935511533167497838294909172894,568963797548903444366744854638642453801783548026674035630922684734321151461363888584409404793074485410976,568963797081644050582367738387807075451839072519949018858357208847737948071420722013650897473210645855394,568963797081644053566671555481313525169961001521096201992611786377568732342990213865616823753387421056164,4660951425692827997176653451913984641952406792264340255794993876025199252818154969870529275865635511920082085,568963797281905064875659611675657603410098762940533103028708932228511737020814656630767400942616329698470,568963797281921362657322105500545625064237050935910426872347496578794882329159975658771045155143759805607,568963797281913214513416767556200551281483413423266220998772832833792337767362558133571991808319026216104,4660951425692828021632027493326546064317747730865630593021168455662108858622491715703538559274157739065064617,4660951425692828078669034830692156479834227006327415633440153983170552895388253716324953851150694115782540458,312791155337426105307148682235981861566435178941047243750983673822394796768663023382843495172005609415559427546791083,666178349771873439829578840968862462567730314774798541643115527995285372258525347257608063797436579504877395591150764,46276480200464180997421645889894047956852949024030879320278764660211042612117693439415401750208603459263969695822629149195439,522114764616317324754614755345953540685979485238590925755889420483116961918149945771208960741248306456870550291725488,312791155484216738972610097658608635471282701298863059392139676187232358737013929231121433869727951590548506325138609,4660466868015507106100423069246976913293099808903426692964319763158236307705790667708887480034256427447364311012964678834,4337894956863720577812886384408874559136219153220799218074258791010954196992168332986101858647317402243134328325015714995,7780116269235404211426528944319675540549260381684553112007028608376828131035618593648928066677933338056047797,4660951425692828078669034830692156479834227006327013800837401267039703357374657892570574962230888996945378486,63734712477576431300006126603836491257540461404833628023766432215201118436877888504459808058482118474599824997559,4337894956863720589012431348979154463819918865709378771285022294118174350563474233444142917195577165595607022823352155321,63734712477576431300006126106634701299006207449063278414451773407280465614769062582685195357008065729288103640250,522114764616317324754614755345953965644799659616825189388583272638942537513531478949814525225843487590628637139909820,2562385145275783349769679075435539466065562553003277387332977367441350372913150433903330682054190945236122534931710721218,4660951425692828103121423718488546101330061383209900866896629289443695928487390708453441111343130005154675911,774433391025431488609919916338067117752909728815598780022148973935800293204053036376543226024377209669854434738306415696518187734797741069548744,233962301555043439782256559363097148618,312791155337426099837853654581503088424666256576006908421631798324129014858990303339890053985568998873955746241952971,11539956782058857666458663346478768290265809316079359268294058922222626342575560217437631205067357099015869803174581982462325717184134349,51971345090990259185342532816648854174462421783068810352176592888552287099952063432556136301503014645107146692639672735091820268008511249037049618087122,18418250380649432011517205115321558,568963797081644042624528163399518206597594537140344992626901048569527121429457725496760222778503758724399,453161253772615786588161824146595589897140715753001075024718904924168078984890651530249191939556416394417936783228404,951960969014077732363209842014796598937098681432903780481868630914660768524482064582192424960811774098933,312791155337426099838187422935178344349663125719512546222358125301344147879322360709736797591462494773009851680407031,69453588510942876296872773207780735399345108177728149372683174772397582335805002040925965970036604408,86969696017874429455129451000377298910911892045307,1408686131531451808525297206081121914565642545051024968126945714906114544937033596243889407349823114907958428895339628902831154642431]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 6505702810315164215353001372686268900073967117996949200250471406145783022318620807667479388145551340593240343958955121129546612435072054735960825987257643260898375342145288155631454309787733371378895662011835962946560483787908787109094576141265541604398275820835836627268387552142294644386770188042902286507575837257232417497550267655933004239353685924852602005034681906349221477361624942825094388445880720352477329271960147113837383155282066924554643089340504918248428207624140843095645157917435854163766457885290220137175474933558952344566635851800628029447540891149020895398643087722413452784530142339998224039036938753814842349582963106191904007485040728131705548447646615613682582404335463651030776475407622582290690261151510789340616956750978908079010820770732384739280397807284931131475911795971023529364621774252085413743834337253355675046109957372909839413844383355371720228268298379710035688730400278175473372861221746045364166387128010960167356074653991192559149935282038264333666906544525805522264267548246356670460960111814298580988539824679517821194857136775998362759484458840615457202819097368242761418796045830849956122573111282623302303636659747919268949342006722031224747927045137176461171150825193402299981789894693968257225399130614412464615275679694577566706666068881872391799802423233065385736752892237505520952004946419617787907676161182645187510493239896366393158235559805705348082413401291440122187938105749598550781712061526726825710890672780267408682557824504171088998636762425230771658478493129773704623323546212950239092859007281170492792226714800168644984775710116007429862808654299299717242833565308126556541767787962924902921813647331471693462266469189634447716192448184975415129407681208684204073001576420185455021612751185656796945665301721544084496614391738045764886452525848694375724172488058659251678723171671654865822430310694480844093755803173129145346029582220477961097838501254191430351666852625936900164479508717628550396956097302121270509020436332258927301786643840718451729422111452631145068531723284066110610247902393550116625810977882064703242420114542637963762716699053126982244009892025383148201554587067479062025293186924014910011433363223312308273335697419257720161805880542262717164436468294781482542158562652940388184499746733733850248527347651061335430644003832338246719309756347960353455316613769505839995362319940724298078969693576454747600788440550068403573045877676852458999361243400332977511636482731280086094155130668187933244482017825412828658691489179257003133252045174451840977848775512234670673330830818335062860061582497323055760742432238318686210918166102988965801041126602453361185836042770318649542847927136914947992251726891775434526310567127233055350984588552365621299439128626435488964818383252281626687021734606045254482887825923843113679130297611855186224707282889427015725233340075982333543754915575806923461648124613913156913290794081430667714563371262947576032505004019454407225297907549483329453567457640336412949153057872409976405715270170095984239938150377403218375289408953558776570672156225876585125953885627320941505087295106264838306610559253656320571865373255670861)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [951960969014077732363209908714660048451528144251623067102103143845736942016184952180727157187602641174019,826535263452120696571993141002827168876715996406482693147703754191764597230095939239398017564392642690564,568963797081644042624528163399518206597594537140344992626900468739250295738780826453791106413504229391877,568963797081644042624528163399518206597594537140344992626900468739250295738780826454971860166008859901446,629437726140473926042938220312804072402011192649833534076504713306950912566241776045880798156491216502279,745904452733719744991925218902363174864336758506035309891304146557068089867610145205686427806614786522632,790699347577275829203074064513732060426769668450728300589303928576343927291213364113303977672046928838153,844453221389543130256452679247374723101689160384359889426903666999474932199537226802445037510565499616778,1037071269216834292364392715376260931020150673146539749428302729682361033121031068105200501931923711573515,568963797081644042624528163399518206597594538747381128573859306245259878915262487477792362066850810543628,2562195933499489109125957502791711197732005900790926272347974224519781832903583206123926638738631376118924346273839201380066836725293,69453588510942876296872773207780735399345108177728149373263005049223272913662795319490320378749894454,69453588510942876296946883764941438065315035440055325633878545404415365612648919139599053609913925606,4660951427333366291461404085252268465557735215545964664969074740802111545932284045325413926802466158726463477,23251835699178735568430844180281304141998739065443899979522012388984037466970466640753131270238901376894083519537383513078148966057609637921625187071730028953107367832580112383]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2442314505953562446274005116563635449359501444789608795907499046221863379549871171051875107514812464404416087916456426514910984094213901984380934511464147984803242966834709691915091686506290299344796614710467765117766929594789714530647994593551708439454963228626334669119808458620967337688996158946237284608286004525964078222031766603249210870170775141084077797710137408994236217070232539463443526804925902253433395933811694753711273756078569031776844738145106757250890365009183789869666050023608863990411475960382222150848117314116184303895551122762945088511328062854108483514426692356975158659951980943760614502125238112972778361788479375965314960474014049526640021124050717884661264392489306409760720019031792088554139023172921252800721487199908376783808079526300489843668281734929448648855719131797905131076807787561967443172331916472425197116363139052816907318663260158028746076891505271452762649814968512122381758247128014797828366379690963967309444141766750033609963126997588757268386188297589082120372530459056512734374919201350939276876627652737532829839204136265225584728435763680617567745599680275165290798204162213041906770409982657652945873656750331061006491513012631074045882783265265906673408269741808530275763010236853757156039083733154242065815688240377865444555599821932618691216338028860310815673424469786391944334012733506731502899983623061331990977538582951297745562417944529903998617374271719887150170775518178362391137077095864313905303859471275389348169071610145838921845372927851110009857749082460210910658087110860312061208232175148942739572062211522758464110041502905380916227307264972277351082090830915398716405954725915070527461164852594027348226035175858292088511014490920663426440315997499297764289935693799126598767186734594952651174566112999168112162452701802175632542201852429421055999839830704449981632306856229103245698322944802927870555966172867596694995679787892593399634601358816644322616328570343385964558087765389684620829696558713483010076667379456083678769325368251197291989486068283829200761942249182916521638485631402488868695113342530328088122669530972970393789832643470538477109779387023326090173057750334145142026919164350207334764863391828448527939608866801263290103110075072968579188522954328550827244895734041219445504127769604079807601607463488471542287170201548576561959112799197013367828252287580224492934205650452626094602025622031017281896740585094509990637593905660863738392252926275164131023599174912472261873073035171840580216214976295091173487481920904708110946567508145361721554435923221849371457847679423612575704991916544320590409129803700148983347369676663255776459996390595479410392309493625480982253086076557595221276822133967583194491302504133839605911983360939143482298475271831514153253045339649871612280827561370475602488519461878831319757432563439132469007025992051402536941)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [8478221253777206579208102198215421801677869650601580733970114107958689237886200238082758224756765]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 30 s24 16384 (Replay.Compact.unpack 30 16384 1655338845192572784835063870518745756571486061802356286779157395263018011859070774868059542601719257679354822786166828358901453888092823753003138797458292)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699979789313877431625943347743627153173094577353312113497866248 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))) 16413
  rw [show get s25 16413 = 32566525340634699979789313877431625943347743627153173094577353312113497866248 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699979789313877431625943347743627153173094577353312113497866248)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699979789313877431625943347743627153173094577353312113497866248 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699979789313877431625943347743627153173094577353312113497866248 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=72 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=144 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=193 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b36,b39,b48,b49,b60,b61,b63,b65,b72,b76,b77,b84,b86,b96,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have b8 : total t p u 8 = true := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j12.mpr trivial)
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
  have b96 : total t p u 96 = true := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b36 b39 b48 b49 b60 b61 b63 b65 b72 b76 b77 b84 b86 b96 b112 b113 b125 b127
