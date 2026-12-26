import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4342021) (leaf 12645390409731))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 40133315338247)))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (leaf 40133852209157))) (.fork (.fork (leaf 40133852274697) (leaf 48933166587913)) (.fork (leaf 14844413698051) (leaf 23641312026627))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 17043571204103)))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 25840603750407) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 4210959)) (.fork (leaf 4260111) (leaf 673482905652448238364382035976))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 31339638366229) (leaf 48933971894293))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47832447000599))) (.fork (.fork (leaf 31339772583959) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 4276505) (leaf 4342041))) (.fork (.fork (leaf 4374809) (leaf 85216110829595)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 52228882915343) (leaf 53328528793625))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 53328528777241) (leaf 53328528777233))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239724199943)) (.fork (leaf 56628003266567) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053773) (leaf 95115071037483))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95110776004621))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605713)) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (.fork (leaf 98410250559539) (leaf 31339772813363)) (.fork (leaf 64324987412501) (leaf 99513654517813))) (.fork (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 66528305684533))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4374837) (leaf 767577834835439090877182820374))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (leaf 66528439902263)))) (.fork (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (leaf 66524816023605))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279119897) (.fork (leaf 66524816023577) (leaf 772530199529286403885239795752))) (.fork (.fork (leaf 70926620696633) (leaf 4276537)) (.fork (leaf 35738222026797) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 69823350956091))) (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 69823350956063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 60, 92] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823216705591) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (.fork (leaf 69823216607263) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734143692805) (leaf 44535388905541))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 4211015)) (.fork (leaf 4260167) (leaf 812149115899509319876720754696))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (leaf 4227401)))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 817101480593356630685620125706)) (.fork (leaf 4211019) (leaf 4292939))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309323) (.fork (leaf 4391243) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))) (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4309325))) (.fork (.fork (leaf 4342093) (leaf 53331750395977)) (.fork (leaf 44535388905489) (leaf 53331750395921))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 836910939368709852820780105746)) (.fork (leaf 4325715) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 4325717) (leaf 4391253)) (.fork (leaf 846815668756404478836625522710) (leaf 53332287348809)))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 52233044189211)))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 67626072629275) (leaf 53332555817045))) (.fork (.fork (leaf 53332555817037) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 68725987057741))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555702301) (.fork (leaf 70926889394269) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (leaf 4391269))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 66527500755017) (leaf 66527500738633))) (.fork (.fork (leaf 59930565173323) (leaf 67627146567755)) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 4334095) (leaf 67627817787491))) (.fork (.fork (leaf 66528306159669) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306044981))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 921101138278638931019851006004) (leaf 4227445))) (.fork (.fork (leaf 4243829) (leaf 4325749)) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 69826975260727))) (.fork (.fork (leaf 65428660084791) (leaf 69826975031351)) (.fork (leaf 70927023808631) (leaf 66528306077785))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306077753) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979507))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))) (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (leaf 69827243696219)))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (leaf 69827243630651))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4358525))) (.fork (.fork (leaf 69827243728991) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (leaf 4235779)))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889394241))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926620958785) (.fork (leaf 80823031193603) (leaf 80823165411331))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 77524764762243) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4538757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 92918464454791))) (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110512261111941) (leaf 970605442699177659059233914888)))) (.fork (.fork (.fork (leaf 128106594902153) (leaf 4456841)) (.fork (leaf 4473225) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 95117487743109) (leaf 95118293082253))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95118293049477) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)))) (.fork (.fork (.fork (leaf 4407695) (leaf 79724190736521)) (.fork (leaf 88520417992845) (leaf 114909770817673))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 98416693764227) (leaf 117110136283269))) (.fork (.fork (leaf 134704470073493) (leaf 86322065858587)) (.fork (leaf 102814874558491) (leaf 120407060602907))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 87421577486363) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (.fork (leaf 4571547) (leaf 121506840682651)) (.fork (leaf 105014166282395) (leaf 105014032031887))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033818471898054197563752480) (leaf 4424097))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489633) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 96218610196615)) (.fork (leaf 1044890913106887354177939357734) (leaf 4456871))) (.fork (.fork (leaf 4506023) (leaf 128104447402149)) (.fork (leaf 128105521160359) (leaf 128104447402121))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4571561)) (.fork (leaf 102816082665643) (leaf 1054795642494563965795006758954))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (.fork (leaf 130303739076653) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 105015105904807))) (.fork (.fork (leaf 105015105904783) (leaf 105015105872015)) (.fork (leaf 131404458746023) (leaf 1064700371882245078263190896686)))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 4407727))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836)))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 4571573) (leaf 106115288703145))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (.fork (leaf 1089462195056333739223231430712) (leaf 4473273)) (.fork (leaf 105015911276699) (leaf 105015911211163)))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 139100906021037) (leaf 106115557138605))) (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405487))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743))) (.fork (.fork (leaf 4456895) (leaf 4555199)) (.fork (leaf 141300197744825) (leaf 141300197695649)))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 1119166711812874212685653246020)))) (.fork (.fork (.fork (leaf 4424133) (leaf 118211393151111)) (.fork (leaf 122609976598727) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 4489679) (leaf 4538831))) (.fork (.fork (leaf 132505178595529) (leaf 132505178595473)) (.fork (leaf 1148876064014398190837610709072) (leaf 4506065)))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)) (.fork (leaf 136905641107669) (leaf 136905775325399))) (.fork (.fork (leaf 136903762043093) (leaf 136903762026697)) (.fork (leaf 138003542139035) (leaf 138003407855771))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103053766869) (.fork (leaf 139103053717661) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 4440541) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4588003)) (.fork (leaf 131407277777123) (leaf 128108608643239))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 132506789404841) (leaf 136904835915945))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 141303956250857) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 139104127639725) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 139104127590573))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 141303419363561) (leaf 141303419347177))) (.fork (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005287166179))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (leaf 139104664330421))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775538391) (.fork (leaf 136905775440087) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)))) (.fork (.fork (.fork (leaf 4456953) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4588025))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163867))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751857) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1089541) (leaf 1105927))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1925227))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 2007157) (leaf 2023543))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 96216998600721) (leaf 137998441078801)) (.fork (leaf 138000856997941) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 13825064971) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 105562780467216) (leaf 113259361976336)) (.fork (leaf 131951059927056) (leaf 136349106503696)))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))) (.fork (.fork (leaf 13825630286) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16644202616))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 12215148598))) (.fork (.fork (leaf 12885426211) (leaf 13825064995)) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (leaf 16912769148))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 113261375242286))))) :=
  ⟨⟨⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 113261777895476)))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 105565330604086))) (.fork (.fork (leaf 13087719478) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 131953610063926))))) :=
  ⟨⟨⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 12885450816))) (.fork (.fork (leaf 113262583201856) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 13825065027) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 116562057658446))))) :=
  ⟨⟨⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 131955757547606)))) (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2482187))))) :=
  ⟨⟨⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2891787) (leaf 3088395)))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3580043) (leaf 3678219))) (.fork (.fork (leaf 3678347) (leaf 4071435)) (.fork (leaf 4071563) (leaf 4137099))))) :=
  ⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18858770448) (.fork (leaf 21543125008) (leaf 25301221392))) (.fork (.fork (leaf 28522446864) (leaf 29327753232)) (.fork (leaf 30133059600) (leaf 33354285072)))) (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3088531) (leaf 3121299))) (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3678355) (leaf 4071571))))) :=
  ⟨⟨⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩,⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4137107) (.fork (leaf 4169875) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2482211)) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 2891811))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3481763))))) :=
  ⟨⟨⟨(endpointC h 8 1 59 1 (by decide)),⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 18322145326) (leaf 21543370798)))) (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 25301467182) (leaf 25569902638))) (.fork (.fork (leaf 26912079918) (leaf 30133305390)) (.fork (leaf 33354530862) (leaf 33891401774))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34159837230) (.fork (leaf 18322194484) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 25301516340)) (.fork (leaf 26912129076) (leaf 30133354548)))) (.fork (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 21543436342) (leaf 22080307254))) (.fork (.fork (leaf 23690919990) (leaf 25301532726)) (.fork (leaf 26912145462) (leaf 28522758198))))) :=
  ⟨⟨⟨(endpointC h 22 0 61 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925411382) (.fork (leaf 29328064566) (leaf 30133370934))) (.fork (.fork (leaf 31072895030) (leaf 33354596406)) (.fork (leaf 34159902774) (leaf 17516986432)))) (.fork (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 20872429632) (leaf 21543518272))) (.fork (.fork (leaf 22080389184) (leaf 23691001920)) (.fork (leaf 25301614656) (leaf 25704267840))))) :=
  ⟨⟨⟨(endpointC h 26 0 22 1 (by decide)),⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 38 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 26 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912227392) (.fork (leaf 30133452864) (leaf 33354678336))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2482243) (leaf 2629699)))) (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2728003))) (.fork (.fork (leaf 2891843) (leaf 3088451)) (.fork (leaf 3285187) (leaf 3481795))))) :=
  ⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (leaf 18322407502)))) (.fork (.fork (.fork (leaf 18859278414) (leaf 21543632974)) (.fork (leaf 22080503886) (leaf 23691116622))) (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 25704382542) (leaf 26912342094))))) :=
  ⟨⟨⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 62 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28522954830) (.fork (leaf 29328261198) (leaf 30133567566))) (.fork (.fork (leaf 33354793038) (leaf 34160099406)) (.fork (leaf 18322456660) (leaf 21543682132)))) (.fork (.fork (.fork (leaf 22080553044) (leaf 23691165780)) (.fork (leaf 25301778516) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 33354842196)) (.fork (leaf 18322473046) (leaf 21543698518))))) :=
  ⟨⟨⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080569430) (.fork (leaf 30133633110) (leaf 17517379696))) (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 20872822896) (leaf 21543911536)))) (.fork (.fork (.fork (leaf 22080782448) (leaf 22349217904)) (.fork (leaf 23020306544) (leaf 23691395184))) (.fork (.fork (leaf 25302007920) (leaf 26912620656)) (.fork (leaf 28523233392) (leaf 29328539760))))) :=
  ⟨⟨⟨(endpointC h 42 0 35 0 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 55 0 1 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩,⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩,⟨(endpointC h 55 0 42 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133846128) (.fork (leaf 31476023408) (leaf 33355071600))) (.fork (.fork (leaf 33891942512) (leaf 34160377968)) (.fork (leaf 17517445240) (leaf 18322751608)))) (.fork (.fork (.fork (leaf 18859622520) (leaf 21543977080)) (.fork (leaf 22080847992) (leaf 22349283448))) (.fork (.fork (leaf 23691460728) (leaf 26912686200)) (.fork (leaf 30133911672) (leaf 31073435768))))) :=
  ⟨⟨⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩,⟨(endpointC h 59 0 1 0 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 17517478012) (leaf 18322784380))) (.fork (.fork (leaf 18859655292) (leaf 19128090748)) (.fork (leaf 20872921212) (leaf 21544009852)))) (.fork (.fork (.fork (leaf 23691493500) (leaf 25302106236)) (.fork (leaf 28523331708) (leaf 28925984892))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 1 0 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 13 0 (by decide))⟩,⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4342021) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 40133315338247)))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (leaf 40133852209157))) (.fork (.fork (leaf 40133852274697) (leaf 48933166587913)) (.fork (leaf 14844413698051) (leaf 23641312026627)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 17043571204103)))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 25840603750407) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 4210959)) (.fork (leaf 4260111) (leaf 673482905652448238364382035976))))) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 31339638366229) (leaf 48933971894293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47832447000599))) (.fork (.fork (leaf 31339772583959) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 4276505) (leaf 4342041))) (.fork (.fork (leaf 4374809) (leaf 85216110829595)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 52228882915343) (leaf 53328528793625))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 53328528777241) (leaf 53328528777233)))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239724199943)) (.fork (leaf 56628003266567) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95110776004621))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605713)) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (.fork (leaf 98410250559539) (leaf 31339772813363)) (.fork (leaf 64324987412501) (leaf 99513654517813))) (.fork (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 66528305684533))))) (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4374837) (leaf 767577834835439090877182820374))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (leaf 66528439902263)))) (.fork (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 66524279119897) (.fork (leaf 66524816023577) (leaf 772530199529286403885239795752))) (.fork (.fork (leaf 70926620696633) (leaf 4276537)) (.fork (leaf 35738222026797) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 69823350956091))) (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 69823216705591) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (.fork (leaf 69823216607263) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734143692805) (leaf 44535388905541))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 4211015)) (.fork (leaf 4260167) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (leaf 4227401)))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 817101480593356630685620125706)) (.fork (leaf 4211019) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4309323) (.fork (leaf 4391243) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))) (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4309325))) (.fork (.fork (leaf 4342093) (leaf 53331750395977)) (.fork (leaf 44535388905489) (leaf 53331750395921))))) (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 836910939368709852820780105746)) (.fork (leaf 4325715) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 4325717) (leaf 4391253)) (.fork (leaf 846815668756404478836625522710) (leaf 53332287348809)))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 52233044189211)))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 67626072629275) (leaf 53332555817045))) (.fork (.fork (leaf 53332555817037) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (.fork (leaf 70926889394269) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961)))))) (.fork (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (leaf 4391269))))) (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 66527500755017) (leaf 66527500738633))) (.fork (.fork (leaf 59930565173323) (leaf 67627146567755)) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 4334095) (leaf 67627817787491))) (.fork (.fork (leaf 66528306159669) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306044981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 921101138278638931019851006004) (leaf 4227445))) (.fork (.fork (leaf 4243829) (leaf 4325749)) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 69826975260727))) (.fork (.fork (leaf 65428660084791) (leaf 69826975031351)) (.fork (leaf 70927023808631) (leaf 66528306077785))))) (.fork (.fork (.fork (leaf 66528306077753) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979507)))))) (.fork (.fork (.fork (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))) (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (leaf 69827243696219)))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (leaf 69827243630651))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403))))) (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4358525))) (.fork (.fork (leaf 69827243728991) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (leaf 4235779)))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889394241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926620958785) (.fork (leaf 80823031193603) (leaf 80823165411331))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 77524764762243) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4538757))))) (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 92918464454791))) (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110512261111941) (leaf 970605442699177659059233914888)))) (.fork (.fork (.fork (leaf 128106594902153) (leaf 4456841)) (.fork (leaf 4473225) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 95117487743109) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (leaf 95118293049477) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)))) (.fork (.fork (.fork (leaf 4407695) (leaf 79724190736521)) (.fork (leaf 88520417992845) (leaf 114909770817673))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 98416693764227) (leaf 117110136283269))) (.fork (.fork (leaf 134704470073493) (leaf 86322065858587)) (.fork (leaf 102814874558491) (leaf 120407060602907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421577486363) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (.fork (leaf 4571547) (leaf 121506840682651)) (.fork (leaf 105014166282395) (leaf 105014032031887))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033818471898054197563752480) (leaf 4424097))))) (.fork (.fork (.fork (leaf 4489633) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 96218610196615)) (.fork (leaf 1044890913106887354177939357734) (leaf 4456871))) (.fork (.fork (leaf 4506023) (leaf 128104447402149)) (.fork (leaf 128105521160359) (leaf 128104447402121)))))) (.fork (.fork (.fork (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4571561)) (.fork (leaf 102816082665643) (leaf 1054795642494563965795006758954))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (.fork (leaf 130303739076653) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 105015105904807))) (.fork (.fork (leaf 105015105904783) (leaf 105015105872015)) (.fork (leaf 131404458746023) (leaf 1064700371882245078263190896686)))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 4407727))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836)))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 4571573) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (.fork (leaf 1089462195056333739223231430712) (leaf 4473273)) (.fork (leaf 105015911276699) (leaf 105015911211163)))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 139100906021037) (leaf 106115557138605))) (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743))) (.fork (.fork (leaf 4456895) (leaf 4555199)) (.fork (leaf 141300197744825) (leaf 141300197695649)))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 1119166711812874212685653246020)))) (.fork (.fork (.fork (leaf 4424133) (leaf 118211393151111)) (.fork (leaf 122609976598727) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))))) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 4489679) (leaf 4538831))) (.fork (.fork (leaf 132505178595529) (leaf 132505178595473)) (.fork (leaf 1148876064014398190837610709072) (leaf 4506065)))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)) (.fork (leaf 136905641107669) (leaf 136905775325399))) (.fork (.fork (leaf 136903762043093) (leaf 136903762026697)) (.fork (leaf 138003542139035) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 139103053766869) (.fork (leaf 139103053717661) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 4440541) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4588003)) (.fork (leaf 131407277777123) (leaf 128108608643239))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 132506789404841) (leaf 136904835915945))))) (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 141303956250857) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 139104127639725) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 139104127590573))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 141303419363561) (leaf 141303419347177))) (.fork (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005287166179))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 136905775538391) (.fork (leaf 136905775440087) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)))) (.fork (.fork (.fork (leaf 4456953) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4588025))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163867))))) (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751857) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1089541) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1925227))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 2007157) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 96216998600721) (leaf 137998441078801)) (.fork (leaf 138000856997941) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 13825064971) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547))))) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 105562780467216) (leaf 113259361976336)) (.fork (leaf 131951059927056) (leaf 136349106503696)))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))) (.fork (.fork (leaf 13825630286) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16644202616))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 12215148598))) (.fork (.fork (leaf 12885426211) (leaf 13825064995)) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (leaf 16912769148))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 113261777895476)))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 105565330604086))) (.fork (.fork (leaf 13087719478) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 131953610063926)))))) (.fork (.fork (.fork (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 12885450816))) (.fork (.fork (leaf 113262583201856) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 13825065027) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 116562057658446))))) (.fork (.fork (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 131955757547606)))) (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2482187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2891787) (leaf 3088395)))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3580043) (leaf 3678219))) (.fork (.fork (leaf 3678347) (leaf 4071435)) (.fork (leaf 4071563) (leaf 4137099))))) (.fork (.fork (.fork (leaf 18858770448) (.fork (leaf 21543125008) (leaf 25301221392))) (.fork (.fork (leaf 28522446864) (leaf 29327753232)) (.fork (leaf 30133059600) (leaf 33354285072)))) (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3088531) (leaf 3121299))) (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3678355) (leaf 4071571)))))) (.fork (.fork (.fork (.fork (leaf 4137107) (.fork (leaf 4169875) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2482211)) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 2891811))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3481763))))) (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 18322145326) (leaf 21543370798)))) (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 25301467182) (leaf 25569902638))) (.fork (.fork (leaf 26912079918) (leaf 30133305390)) (.fork (leaf 33354530862) (leaf 33891401774)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34159837230) (.fork (leaf 18322194484) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 25301516340)) (.fork (leaf 26912129076) (leaf 30133354548)))) (.fork (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 21543436342) (leaf 22080307254))) (.fork (.fork (leaf 23690919990) (leaf 25301532726)) (.fork (leaf 26912145462) (leaf 28522758198))))) (.fork (.fork (.fork (leaf 28925411382) (.fork (leaf 29328064566) (leaf 30133370934))) (.fork (.fork (leaf 31072895030) (leaf 33354596406)) (.fork (leaf 34159902774) (leaf 17516986432)))) (.fork (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 20872429632) (leaf 21543518272))) (.fork (.fork (leaf 22080389184) (leaf 23691001920)) (.fork (leaf 25301614656) (leaf 25704267840)))))) (.fork (.fork (.fork (.fork (leaf 26912227392) (.fork (leaf 30133452864) (leaf 33354678336))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2482243) (leaf 2629699)))) (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2728003))) (.fork (.fork (leaf 2891843) (leaf 3088451)) (.fork (leaf 3285187) (leaf 3481795))))) (.fork (.fork (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (leaf 18322407502)))) (.fork (.fork (.fork (leaf 18859278414) (leaf 21543632974)) (.fork (leaf 22080503886) (leaf 23691116622))) (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 25704382542) (leaf 26912342094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28522954830) (.fork (leaf 29328261198) (leaf 30133567566))) (.fork (.fork (leaf 33354793038) (leaf 34160099406)) (.fork (leaf 18322456660) (leaf 21543682132)))) (.fork (.fork (.fork (leaf 22080553044) (leaf 23691165780)) (.fork (leaf 25301778516) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 33354842196)) (.fork (leaf 18322473046) (leaf 21543698518))))) (.fork (.fork (.fork (leaf 22080569430) (.fork (leaf 30133633110) (leaf 17517379696))) (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 20872822896) (leaf 21543911536)))) (.fork (.fork (.fork (leaf 22080782448) (leaf 22349217904)) (.fork (leaf 23020306544) (leaf 23691395184))) (.fork (.fork (leaf 25302007920) (leaf 26912620656)) (.fork (leaf 28523233392) (leaf 29328539760)))))) (.fork (.fork (.fork (.fork (leaf 30133846128) (.fork (leaf 31476023408) (leaf 33355071600))) (.fork (.fork (leaf 33891942512) (leaf 34160377968)) (.fork (leaf 17517445240) (leaf 18322751608)))) (.fork (.fork (.fork (leaf 18859622520) (leaf 21543977080)) (.fork (leaf 22080847992) (leaf 22349283448))) (.fork (.fork (leaf 23691460728) (leaf 26912686200)) (.fork (leaf 30133911672) (leaf 31073435768))))) (.fork (.fork (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 17517478012) (leaf 18322784380))) (.fork (.fork (leaf 18859655292) (leaf 19128090748)) (.fork (leaf 20872921212) (leaf 21544009852)))) (.fork (.fork (.fork (leaf 23691493500) (leaf 25302106236)) (.fork (leaf 28523331708) (leaf 28925984892))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 33355169916) (leaf 33892040828)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [37193103907136902041601,43893531317140859200334999466348547,513829190448619188720340998,249914984625695158228834904699001540654,26611551472501694385986224773140530,186104251986542214890497141950568992831,186104251986539797038821883895200616512,4476666847251496850742612987969,26611551468874179003327384360587330,180786690887054981592196098807461843011,22717804197570936019325552790081605,43567507215594198805125342282715211,252573765106100831984798803976665862227,2341300876828104719811335405163223560130670,32886730854116157514563312765433374896712696565881,25151990491887668129870123727786113,334986226631124635566015799560618381553,43567269502090665129625028923593008,252573765581478272060221599536183152946,180786691055414826934773596026428461363,180786691055414826935007800800579948853,3169205089899514502266808701238,34400878286054996355003299541553465,140940972346,145237709115,2439314167801031911181859215795346656301374,281815159004971260743622292214492959040,337644439194149424428049649083057312067,41216362200273177183272971102196038,337644682622678749505226878858565652809,24989711405599679413259709092335947,233962301564954217193286210091148644687,42269670743487100654289191162679633,146314006867,139865002324,142013272409,3288099320137791868688260272474,3288099321908733349556975440220,1484759985806680735895459857299617038740705919328588126,3723878398533872701730916634977,30506011848043778176203174583112035,3268289863133344097525284802916,26854801702185222375792807223038310,37929982867170267763051,212692057929625910616795628322530791789,233962301564951795799709967101868380527,2206991148294064896001969964121238533673771585601999573363,25962752021863400093065534578921846,25962752094399687139706233443357047,25962722379003041012121119165550974,3169205088866370713557492830592,43162096766047774152942870219264394,751328401830199965595201289394025873053751355124289932,43242750948432238402841872903016846,180786690857339584946068513693184037263,1807715528375983369304425462182405211591060,289791500574969112473387018223030505877,285803329997958015855437189731939979671,30830530399284353119650688324735384,281816538773338266188432059822844940697,918363976761232659249717830354387486409699473821245766328470765953842959746437933768825269298121417003418,864610102948867578479635809374411327448126966141312275331906952832783796362638523627433473178104244572571,285803329829594543882776625237187826077,212690516010896621932307325074059301280,25962722349988821341376621411570083,2341300877963929563555027474510490168103335,25962752089568706389893164498194857,40242836246231324739646833957540266,25962682735907564155164629111148972,4437082994599965164110731022765,2341300881777161219535163002771723456516526,25962752089563983807211123655053744,329669071219445976475389449755034128817,42594189297145527381072347183255987,35374632025900666463176820036080053,329669314529129430118844100839923421623,1247606453861272098484958439351615299006928346168437345799805089097592206334446045287563524527549061370296,44542568424457712653901311507501498,200727545010123037155373195676716569019,206045106198739534249954757431967027645,212692057454248473050364196373801210303,41945152189828673927506035142103490,372204367044940739490769006057225261509,220668399459952862018772237913366630855,1807715528375983369304425462184607456072137,220668399459952862018772224714126823883,171281835018764403150128943588748671682052919588419230216201370675200764246348924309567786247168025625716840401687208120067133900,30830976061325863755319076650914255,30506011848044368562085525836173776,200727545010068633427437175704557556178,1229688495923849664800498901107067744781955182190560149520605176289881871365004757724516504581376204444116,37731098447200706521520284953885422952828710291562307655450057954705195600723003862826981130119514691098216862167,26611551472501694331934218119287256,3941850149484205748954369036761,904031575804392245143645056591249485087655456158093788,309094060760171707246380805229262229958738092649287218676695469734864335677615331791261929723572348973283980907483616,1205051303759991598201070442267148354009270097467280906795669370877208319257498534777577588436887127822817,934042189956477288723619926318366596356550992301888313072770689660589502844699060386491411751022666813923,35038498446891548568466741866854117118377654882172622992356601465127159077674051318036842345660955561140641131379525129703910,265862475865002157194043504385235358186,380176407275923842260080016913644009504578146004177387,1807715528375983369304425462182401990365677,1220729516955236227674972538231127463956121615947923453539969294583954862355759661395243730889788377633263,206045106109543777467506061348937241073,34401264537855543892709526683783668,42350324925871564904188193846432245,42674843479529991630971349867008502,41701287818554711450621881805279735,42025806372213138177405037825855992,41701525532058245126122195164402169,42026044085716671852905351184978426,42837340469862738669863241236419067,42999599746691952033254819246707196,42675318935560134062768136188400125,43486615319706200879726026239840766,1205051303759893818484367036020814857722617081720979004636705296179280160782022987325326852155388526170623]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4949892854749075580593936294856002614665915206396058655949144412574843388595778718643317492349224042836000324220253011568284334503053928707757122204770744492024888461199184409201452691490976644798905135644997480979165056899218635907933556191617907604357415993583468457851912472839415365730754100678239461510101619671742365866385072458080308942195667481020459598681801818544790129990842627704226111973676948432882182650867228540884954179796322494513941977202385790485921378069799240406637437120521252366337765578792007528616260090199481108454465860259797455552870304845487223697689273097616311429972011090653291792889429265262249647908428583593239683531978202769866205893393591863846913325804078569031370627898178638445267494101384423755854426321273255762005103508017088580039088172473373666916714674902905998610358495997119459299865300623491104527672476272163725752344866479603613645933076276755706967044320223864758325940199449765236383662069528648390755178492797515845971450386560207135429304325457897086553009502562852908270400827460713179362309868049835591887250717889370866598611888465450590320991028238931340420328080312820296079652968037177536073533147035563927650187792582320114222577829206145444813263760861179387516117551375640316971607057858358078910805701159634193137445709797980270727151776518260293505341763390637908022814862534649312076625627209445639879894485921826062673413075041887898438262310257182370742078657025989023093885011411405085629091724644460550742893955745053390436559361078348557345565309698116825708924613301972066766606315066235751628116628526009881601344337781561067022511592109860127714931382409763006181656765724618074347883299712134452194654599521598870844519338309822791024818691618035562141737114567921009968066876044214352677876761152711452139272643592946513142527450624319419677819593136547501252083741476682452169618130640951918333466616122693248574979513879747949205201367815762351625991901988249605394606785448579320357368024421442539783556084322272770069312684884991406900943521095590021420690184856696935881322795486122319401955993208476603722719638301584415180533698278687290279655150537073602967511203295114621330070650357297033420426158628865539366754599759772278285225976489523910139024133428943524479713160360428337455912530215082374832193658157671029917476267130887883233629461911635465477338111741664330645860530384851245685812487676634090947876144378297102916118404055921660774657419690335208734210555157623789763981503853175365059655906051327237816104264522680146600404292795252068353895565107197935928865384500815849797488036540614614601185635209961618020592681176142735313325105385940401669014804708410202497293252705208920336610514003243531454103974935528760737904729242335867259488370840831837765564240931908609125648992602229511554619539798074641429272714999560925000753117940009763044894835781888046201471446558751772040064294104391326787636506231524633995360209196634302227157176628204527671902033556871968317091965702455714557985409249471390782574381399283871748638731336920441374746036909063447278886840741554590447003996652127299388016843613659385472761537056679371864952076146282291649254910910489922365284817626039755624557641304284101494030875587864694596646432799774736027271784590064362698532286426951876150631479810578123339290620803260930239269068019054921603375590260137280400759249169414265471719167179437732613395490335458382557752181625455566)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [44461359499843887198057040104985094,138791064073,138791326218,138790015499,138791850508,138791981581,41944676733798531495709248820711950,41944914447302065171209562179834383,139867361808,139865788946,139867099667,42269195287456958222492404841288212,42269433000960491897992718200410645,145236660758,145238233623,145238757912,1211770537986427231116039362862520190556982018212682953241405263482171536395563470161469484635203347517977,1211770537986525010832742769108853686843635033958984855400369338180099694871039017613720220916701949170202,146312958492,140937826845,140938875422,140939399711,142011306529,142013141538,142013207075,42918232394773811676058716882440740,143087669798,143085310503,143086883368,143085048361,143087014443,43242988661935772078342186262139436,144159052333,144159969838,144158790191,144160363056,147385389617,147384996402,147385520691,148458672692,148457951797,148461097526,148458738231,148460048952,1238647474892560881642728670229341521894441764179498747660205132693737038849725401506040014554462632907321,149531693627,149533725245,1247606453861369878201661845597948795293581361914739247958769163795520364809921592739814260809047663022654,150607008319,150606615104,150605435457,150606221890,1256565432829983315327188208473889076119414928157375943939405045501447373819166689069087034500635489833539,1256565432830081095043891614720222572406067943903677846098369120199375532294642236521337770782134091485764,42269848960903835281478738002481733,43243404621879115461828206064210502,164834981778104946304777385899448242759,159518069715737120298897820064782914120,127616597381139409817474135336864092745,167493437809288859307717168816780907082,167495384920639827629739691174061806155,43163225779453746131677400647471692,43487744333112172858460556668047949,45191149885203199064922868645237326,45110416416619516040888584421904975,44217990394058842542234905365320272,25963197756440607443559670334100049,26936753373896771997326899487871570,36672854840490146402280107889758803,5031294213900534324130001359444,30830976061325863755319075576123989,40242806545342526425211840545428054,26936753373896771997313700248064599,32291636424574613711617968346075736,4437086614293784211702045217370,30830500683885788332523516058833501,3723878398533908730527935631966,3723878398533872701730916667999,3723878398533908756916214698592,3723869935610413541557664485985,3723878398533908756920510714467,4417277155518394959670354580068,4991683760158784831759117455975,4357848780225334956892925727337,3248480404358026903089242706538,3248480404358026903088705835627,3347527697054273456135469601388,5031297842006212819711761977965,4991683760158820886948710453870,4991683760158820886944415486575,3288099321908733349558586053232,4714346501600092891192249684595,4595504256057592763350442840692,3684259480983130226464554357365,3090043418600422826864725463670,4437086614293820249297305211512,4437086614293820249295157203577,3248480404358026903089244672635,3248461060364195340917863092860,3248480403177309174984658391677,3248480404357900795702069695102,28559851264043388645279596993843839,41216362206317068411627154429088384,281816538773338265745710202053815702146,3169272794910591342927906902659,25962722379003041012127721604518532,220668399459958907385740074008964403845,41216391921713714539212265485668998,30506011848043778176238358955201160,40891873368057206489992163032306313,233962301564954213651403246153889747597,2308633109533045621389528261846635585475214,26936753373896771997313699174060689,5457542364489197304699364400141410942387036234821184150680555216447856604054377026388826368260646756170625499654088921751,10055260169681056921915014858907243230419768753728103901032299138157281816175619310257294573481082069568295577,25513157721147634890832986995585722050992880147189117816738463,5531221893601067047596593882825090231511880353,3479275619725248328983523385117586881175982755,3114405128403832712753000328021233302698056496500839649957,212690516020836410021178806148493480614,30506011848043777960030392469328552,329669314529127012119036443856387707565,171281834938069094459913050155439044832071126317214048211534797642435562677239845063594133191622761055761673390070890550928708274,37731208588888147857224219388337674555510021075352443686120052457869181601271402806550528530709515231338036302515,372204367015233805325378681560091398838,233962301564917944105729211220783796920,10544838505996790878585371873455051089480949450164382470841,26936109651121710621469840138179259,1256565432829983315327188208473889076119426447492868814154464539165374989205454894215937465580850035921597,40891873368057206489985562741314238,1916619174419807806578237947275339799302847,265862475865002155865607695309296112320,34238985495089327422093531833012929,1238647474892560881642728670229341521894453283514991617875264626357664654236013606652890445634677178995395,285803329859305104825625751834766807748,233962301564954213651331188558778077896,522114313347511717207234231633754147502363904102432931899332195353148457526042399441024216089561918802335666792403661,281815159173344405303593612030386639566,3666789717468756055520180534594975302442822852179804280407148453794515,4605846983339102127685055875480264322955613634324239969347795666868851651730480824278392179875675674987565780,38182514072554772221589369582627477697908956851500859880096652001560706401086544520987208833395852450392642261718,36348613616830967308897256181633752,212690516020829156466243086382749717209,34401432955729326045929113350574812,337644682622688423272516633379289797342,36348613611995263976402144514282208,348928272010818129802198241841128772322,25962128096456232452716146101064419,5031294213900534264751002129124,329669314529127008725411999445253886693,30830520495764334128664042811560678,40891843652659379770786331343196903,329669071219445975590504187168913101545,52093929536524157817583,1211811549838758665527335357454854534989166751177191259447421090177488069741258668151723457750580664046320,218001829662727834747198721987784577777,26449272401930184010181749831209714,236968727547448260767086522290024252662352056466834517009813836535,28559851264039846780347651235779321,2814875558243352006872210167063627717481210,307070978079099702552186973643090629371,233962301555014424824607943530302182140,289791500574969112473386972039515607805,2814900155290158355559207658944893569798910,343615741612568149783125404800753406720,249905249059174629048298761330619093764,269408099157023010857464874322448136472502234062623494,337644682622696886934710375181049500423,40891873363220765341772897511543564,36348583901434321181318742463746830,99639967436954155279560344552999197373611961957568040608994066,212686865177196978851373818865549480725,200727545634048443732645679314963469079,3044563283066340295854652872512047436666703195200976103865789505426821834332808752283483046940016282251422228497546865061624214033181,180786690857339584946068513695331816230,2700646372324623240917706738804126041772843,107069113233770075964654000251119853755270839671903934306423599,107069113233770075964654000251119853755270839671919328006083378,3723877189608053087101741962038,372203474579310141894088338353777873720,4437078158896686718790319641403,2700651024622568841397317967286723029668672,1287202962679106736687261877917840783126101621098419009,186104252313358385261837534523937788738,3723878398533908730527935533894,289791500624486714044802218223879197511,353584951580955029456525739244800512841,206045106139284562441307294615890334539,353584951561122601090581810463697343309,25962752089563983933305310782460750,22124778546456907211651537655579851583191946068,206045106198746787804854419809362547544,99640555960142467707419937048280584291007287312212905751221084,329669314529129430709572300759698510685,269408099157033899893044085076450046244453651451056991,22717804197571231167230731606037345,26611551472501694331934220267066210,350936555684355638941192705867319153508,4437086614293820233901189403494,354245183993957794326849152608494523240,180789044280397931634582743388680098666,186104251976621769467129513556234736492,24502874167286566609022247913329518,22717804256813466701143979221193583,181245382982185712283525437601411127642498677511024,1341088528850547207576482719799430839476078809672061811,212690516010925636152086164764332397428,40891873368057206742191543141798774,2552298233192628668995632880660690649705607405156155738792539125955001486014498653059884760347382910322698852206005818231,281816538684202956582497904731738084216,281811994919364948582176132473665360762,186104251976621769614739479548425147260,265862476172014913714006429475520648062,34401432877147376757435356195066753,354245183993957793293813470082250150787,2057531177830341763255346674779377723858558995344318434151972017039175405643220571980845650823,233962301564917944991317048532981879690,455767690506018993347859341,2703702151933648721566110946190,26611551472500956462171267321205647,10691527065739337668168565762784534715551985237901076337553,14585809183119039235688467693873269225347169884833097026056419639728254014841902165029275438257044,167502038204720104756529083238304879510,30506011840789780320504644432991127,4437082995780556760637812773785,204715715834672573900997489475398570907,30506011848043777960030392468411292,206045106109543777467506034965490144157,30506011845625926320768148233294750,186104251976621769467129513556235031463,1484768762309598666152902183735459308652965177974854571,289791500624486714044802229218995475373,30506011848043777960050183677711278,233962301564954213651331188547771995056,30506011845625926320820924791428017,233962301564951795799655915099240567730,36348613544294975410161736666747828,28559851261621995177147189905331126,204715715923878001794837172006498735031,4991683760158820860555331113915,717525161574549329067330228589518008473068374864370425005232395196,281812644075325390720066467934923658176,154929522061197964722051639129158319831460158378946,40242836246230291289558373325345731,3169272790188170816862733472709,329668097535028352350492895297073058758,3169243775968373949579543352266,2896650335486922270927977336381814061732811,281815889647099267244372945263656178636,25962722349988821341376621411341261,265865153450081387399248813215248290768,40242766921589419978316412020593618,265862475835275876673440246468148990932,40242806545342525866765486751486934,212690516010925636151978058582066205655,2341300881452504015382672551962631566988248,285803573386873259675482277098955412441,351586728002387962581041538487933834203,10128652125392739210284074511360036072505879765694985237253115299726328104667096911530957292025687110553015261,180786691055414826935007816193742738398,5397724465529006885500142130146,5568527965743853572411702517873029513081190178723986716208388393391757271204145532431058087616960934122925324795851674599,10128652125392739210286561127556910012525258833381488896991901981017663348210450824115535167180606091538043882,186104251986504738041974677508349727723,265859879686846611030567468710196941804,343610791803286033674377261040223228910,186104251956814728838563429157848749039,23059329904700641910780984190823566856069157872,5568601844956428688410967465973455322699008289886849727334278775596194861020504441930381369017083453767307289711201063922,467725722168228990297598725430587847305389067205243323373714318620871252579316,484814970777868088527393781,21905774902143333542426947486847990,26773830558788354846927137632523255,26936753379942138965160792841163768,26936753379942138965160789619938297,25963197755239945819331059543708666,44867007691916920606535989697025019,4437010451524300507314308256764,4437086614293658086721343984637,40242806535670677038394628600501246,3723877189607836879129082041343]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2687327427798317333699610201762019599835849988500575394058443082706889226161326092047891064661864543436494150291512419616720658161219946436384557191911775411439946524179356166193751736279625763646493564649637449706637252684285353543564899817204311795623969074807205120524427271927703720871541682555134626504168014997014341623586000261977584067386355588456965463436027679801468819285959716762600217845204717106596025283338567074244017663373723688953356650793252094224258338018282845454761588227048317904648925115126219108572363689112851373615843499658058886621534030194077576754348180720595348697974905310235031365321933576058342024637729487657136378561024621531538250874129518426206067143166138764616446037932807520126250981453238006260477323001799563774636919755985374067306388097296967424024881866797262729983750237880149484435099467968500398538122501974137224925773442742793581064790244393075896274755012931204278075089750067360773527688180153410954785406167478983154785646598914701146966115188077204865978771324372366727879999177154560266388872574184680714407342221267634217719350372952670180530234539530791888164786200721578451080623115120620104524741848331390454437563011861433762098466286897493137773484452098976495906774053190092886614300096363258821960547500878717602087773214328195549212988814850282443911354984114941293054834445786418216635648076526608326929948851502088256627495812454763105001376409224493189671102364380557183887690731439801684014754329672616654446633068620442017630602191964159834349718898138282387360878731520953462887980336910423798328972703367042071017220338179181825888834409349130693243037412152319668720103431897832986258454025945327751915953265898985385655911547908018194621572984586298336403262952131827610306502931296042260822933032628797295473025620216241981209925623610940353313616081762231174857384938789294991591010595421893391007258150896602748885403741260047724769269201650015241547859791701535718811062397451622072485886321770655985585574852187126373136366649780326903531279946234641914468975954648226329644567006932133586792294020082590818672034138641872637345812607953329227236974240514818383053232195697829564311411342476564951651272423704474245601393885417969355186051353147407843669398248593064204102352868907450384721986098723615432346015372345938102153229167999564496492636387626057567022797629496829709657912226148847338109775554948938532168099107444976408398624392530435250373591519598063720931893224386458804183896944386679055709857398358669245013840452663640744775956143475550885971530763522450409210698647153676433743797234524602802039379623632620176233007682885844203390100757966769071634592155775827921328272451937577645397736891298956006463702992719141136832848373071495732611324283130570116443289447447489861571629295137234233218798952771516485184054993208880204465295534542177409346531868487061085327669253648226086821699073157003831417929482225915915778498298213441138987629961130731867889413306484206291360759937798147357657535691362452055242727251451711744340507993205643661483588056008394394755143247261674432067391944637057459407548442205624775044123645493032527285205613339160289941551633430127094516732648174166670653662428974929468363977833613688755277479126243024135849505680636670342753292485547277189497858201285768487241959014749953108636180094483111526491517965746468423159706979816260431407292835225562567144011019474228167545588366310515211844257281292825683013656017913030649394978101225099861063294039007208000291024228110197280425408506213912886465141312749283105259083004439208212096118625606651844292974392936192428694064525565151228491394202782990987307562877369449147032589482350883383083609460114139278800267660550373442674615860653889599157647978690217228418446278324888074622207691352470141235215388498576116223438398085992136063671693008550834414079646966741146108501479524420168347585811357669740060832117464732088766617673083259421637661585286709815527600256600035467639184166221547658698420306173462760102387341548724643102007642454001691935708899084460792977898181696696522250495593461558525175100485149802267185167599603896576754078580594564222227688124438627758171360811126298003054)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [32453915507237153225034192329905152,5308427139790646515001352918018,5516497788721093635854842369028,28559851265248772473837299709252615,3723874771756197669658719720457,3723877189607836898917606003722,20445897028229885302797323232220173,20121338831472439782021949282227214,20445896999212123640973902074778639,15577564092362419610404890259657744,37731208595615584674505730623084475354239319179195885087766874723117323160322926316308112738969477338544746894354,30506011848043777959997407119578131,265862476172011286936547585587996529684,163707095806951563424863613256323665909027014186006,12163153803728328577565910284213934884717501319787528328215,679723090052084374308635022098666144562158740333417782337966958854263914126424674799270622886721492647184258450953240,666203901915185217858809130876637017204877120381156769921909768008065692604801371276988147398115630743751515592299545,1287211731689061386545984753071077159515751818330379290,63734657391053676416898709916229754333784656262504020007242678674520727190080578727274477762747133467562199847963,12163081962518817783149456122162540424337363116729341318172,447606166683197760683615782468577704922341420401486074406953391134,1780494285048710844200252309672510845375916614718285682433638532461196929662218132093661189151,55635704398676391728160,26773830569670458164952863059579939,3169280052007283877461758481445,13069576964273974769410437655799813804353867091960876078119,21905774932368840270103697900540971,186104251986503528821133269484504781874,186104252313359593744520944820638880820,281815159450642974103518793608595772469,43242770778445114142980012639425590,94766666807,15745153757304405338360521699106585456322647103,2896563935017990779398043879188531699061825,186104252313359596696414343177611482180,4714346501600092891179362194502,4595504256057592754539315237959,36672854840489556052283616873845832,26936753379942138965162995085644873,13069576964274287034289060568319288050555597470766064571466,337644682622688423272246417401647567947,373697585963564131911777863619632683443169458989450436621684222369305238514577752491401685417208188671984483395000386741686342732,281815159004974887521045105129060308059,212690516010925636151815924593944466527,1524566032273595368054529731136138279752800,3169272794910591327533938545766,2700641055169211539279876315016958179710055,850780496270947030184113091622970377538553910440664842034571482220,329668097535028352202360494146526385261,30912610779272366369140161559663727,353584464634741726735062828236680893554,3941850151993125098955074540661,354247131343001714000621606652441072759,94768632952,348930787247542048228223717425398518905,5457542364489197304699364400141410942265589781759102844969396529267903131767527874378700258458810058877526776938718401658,21905774902142890748511584419681403,26611551483382469574447648922145916,690830155787969845215352563057625994265585532213428650557796759333626478907936813831424399128879401148477169159214206,40891873363220765539926882532463744,233962301555014423791446169010584720514,356909400496916180094762251680888394883,8386827364323144773689526587715219921422374177395412407428,354250944505346348348954637560327705733,329668746621656901094343174866144334982,366315296692171233885787275,186104251986525289929022537142123074701,311559842698841707422718158936153504723797338747241264473051044551943278330433221483240377728247475789493890457900174,16815589504900396403865275542078612630493303959,35569520300643413922968,73348596419527750456473,135891329264001663277370032808086198560337235361387771531995780375414348797292197128852560442703320219,25151990495518135063633940775212193,16815752882973031264018844044219092818731308198,40288013329350044783783,84326678756815467179079131366260488018159847890723554068753352957210201742994563874014466741007053794269242430639,22717804237470505995342924239606960,690804152375832307131016244147930008680023925585589056861691527733403758208288810884828966167325208479099201517622454,30506011848043778176170189234279608,30506011848044368562052540487341241,2206991147198206369505637401433013694905766997897446003901,544820047530921246336941688427400880280833057664111813,42269215117471162128203851665413320,2052724147767557444167490197129870675383510,10691527065739337668168565762784533509282550813081605510361,30506001937269170889504483959411930,81320544232944541018233314416806513555334660717997709812781438540078955411463463419505461417174275301875285857499,289791500822561956476607513468725761244,3179183572912907672899575452898,26043871829302538359198280382485732,47371563053654512604389,206045106079863440555609041424758805735,212690516020836410021160769756261553384,25962722379003040868005932969006313,388068877769407265973048555,1829383148480738510270695006194335921241151856166268152448905903245702080856538213042062726383,233962301564946960096539601562290132208,212690515951475500046591039888205812977,426754503997075399563646194,30587775367369972208587614129755381,253903155390880393044806541060623799543,15745153735371900048732533245992720180065703165,28640664045419411847888678006297855,2703893177414832305747809309954,133427598595,330047521977629370054972676,4446984094996231338632289555717,44461359549411616743750903688959238,3763488853013203693685460866311,40242836246231619833434049112184072,25963197755236404044468907309569289,28559851261625537006028333647435018,3288099322646693184499247093003,28559851261625537006028346532828429,1486422505706640579242003248976725815694606,679722639095208023566710121860625802628572088602529368949987804549634826089072445372390971992111065091731770583389456,380175675588462988768275641928414807704264011692479761,135891329296597223263099096320059933508525831034270583741857140026375531143912792434156353350055073042,148883677931155638797698606565929522451,87588520700018228645897998331171190035591585080974305145951508,1125543340671128423985212530465956086749541596939687190,15746111981151217004351306873393275298763609372,128990008739388567986989593830309982194564688090397,329669071140206929201836254181430138142,426761587546799704031466784,1317143285667613187598888641217491863435376766791980321,41216391921713714413041105025013027,234622859526584358937813670010551047462,43243127347495326209808013375739179,3496198979155406643385023730990,26936109643867417779956117622101296,4446975634582358083198315795762,1256565980543906281922491253322424400873557242962619871964295153657037676881986731064733477598873291691316,26773830569671196034715811441644853,307071221468006483743758749000073155899,1069699889406013868998261839166,26936278010966315509361283783071043,233962301564917945434092967102612149575,30587775312967424449863800934929737,103856217867581424522463737713902342651320371877544287969547595,189999762744103641826122243552342881194195961353549,135891329263989727276795886537008780635609500959475980498112692851387085088396616949789680573899445582,28559851377683301132772476497958223,22717804271320576104158571121612112,250567915559458273633900463311363872086,50420795537760240583933042384109827473622100230594404563621207,186104251986525289929022521747618108760,30921872737681517312216408271469517117265674722441001374629289798364403035,28559851265248772635991076624143709,3169277634155644630605316527454,233962301555014424824607952337401550175,233962301564954213651331181950702228833,40242806535669791162333526314456418,329669314647975300667681436734557001130,368629582947442508873854855147717983827998672473377592467618829787,25962742118342347886217193354466781,212690516020836410021160787351937488350,447606166437992490392351740450328299844841674001001433064397706721,38734209426876690739063992791138856745017173710306,128626952999618272787523561836642186912851334895078,289791906777763158809924318839562704360,180786690857339587454879779502661604842,36348613611995264138558119378982380,233962301555043439782094423179441772014,3248480403915251002112605722095,121318374137635441846346189523385607780664565601780,16950308711590272831140363584301844052973491702,2177945404801116462586411520497713007826424,3723877189607836898926196856313,19472222506878865271443247440500222,380176407275727795746611374063621244163412610817037823]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 557558413229320965897619779673053980073502907714118517379270314661877093727890869817931417061129516613003443207200123450806680263161957073729644244167124119434436154931816370433770334110540591920648071661749048831619148642048522380530298041451173658030983481066903288346030854192893932620910388965562916843252756656273188362700415616271046123634004506884498373805021798143033249539810355735540631164213642172509232897008725005094011741306827918843492769870974365519874089910765756155771050746910624648614034069326178728458474989833713146284565996444078654637046826707079390923417264787904706582064703911177733599690425079951714597235608263802766179330369581818122189627965018335175062723921759325005382612401034266407526999481555015929362115007291861892419906116120106179902930759112687034511688333739651443967823994736084201845052763419671050260325784608051408084452769719467036044039813642307993353733805299698824564962685554038905788307194038815254096933881231716199038225200718801967009223482355307427681057309870489513720163733556463670110399537966345211854009326615831495759920677964796239779722993006857808182074861255312086350991699016060057247018579550713835176414690472993090652879827254025179444508878482904186766029262547550723769473456247966470452480023630581703911383648058622543870013498774900130797659391899040333895069215524590210635801270855014734342841500990124822299149131928638770542457495060243204803687694409088328517635965647900774273547604858790658774310554362160350669620620102228432023511452729999356806440579970784087741385672111748454596711300541170318571892744895516338774445800275235513571623150622181915271948898162741339734202411139580627591412885403369978256403270315808104474879376521329370161773822862254555302954060853507927375044204793299168482814313746557305825587584394527524083504690381756862248937705463081760268873952988380812241722146346540136063498832854936504470067656386980576386999623274789125331518228558277584919905791095936940320088450317400139287254368762306440333962320998765890071494102258538985751960767774485262325437722740569257049022026525498795836346550819944317247273519033337134871683285762322454941480107175734654930359267417901767075114355099401550174157719411803911088403585019120677206601435357219043124275245075013165440925808614208968912983285859028356353901834686910342801702434614362181503668385577900335819958244646304606860160498541485353710451298340835685793614000655945612570426598750796340492920066669855316177544051006649753376886066830158748550779546782240055478623882093640262431334563624281819015723033896621466597435250451187650874307744704046682644382801837479621250350100281310965852892952043224767809271951718606488908469085327177010513554457618803605945389778827755476085839128293084630997024859961113758656233998921747007343606102814929855652924537567992942660881797415478520903558778552634978035442207660500550224415847817963960490822060287481196625631456385497898927950372541958290121122152411271010687541958584787460953961777986405704358688668013690166946337010987706295291538256967676492210891822543070033061100674825109347967803222727350899273933285351459632532148664803739801093898813779369983794120464048773288350404080630629223098511731092533415695499573557853795832249296375689478397596897177414666371972639396582311043514498979535761269815955886617991553650054418856728155794214055519136995409394573250779660948976634367945228681708031856224909578983967015868635949732742346813908243111405244547211887739952318558451533431996126938120847976737733369390014645865924784236438517273874577006425468359601490611927720190340796062307888582124471376355960519976232753778585382861834436973403719594)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [356243407552692432836389369606797596161,25513157709174282682218376104739414928141933905928956340704773,30506011840789780536624645155886599,579284300198148260721661524711697622133347725491771614724228224522,233962301564951795799818077683256169996,233962301555048275485426931488470636047,233962301555014424086594065402703123984,27586176753566502289896292148352531,233962301535207383605547890398465103380,26936109630568790988305223232165406,99641144941285740766375142852618590250135326982042343091476014,22068687848796336359231651895088687,186104252075673900227801761947293619760,167497494776553424652923342283722233396,12163081962518817783158759987986129997195563074266295965244,43486684641930401233451228752942656,233962301564954213651403263746077136453,353584464723875827563219691251489117766,30921872737681517483879854822070529824324481022484722605762145268655035975,233962301564954213651349196348943275593,121319354978374359577964099074269142554329829447245,564484307597288428732311273049349832139467078916050305303250968663106478378733100194232972260031990961870,5268819102129108300886286178000,281816538654496022417107622021683222225,5486522377953713192277177360387315661870831314,579284300198148260720368032480215871863141414602268146634802173654,564484307597288428732311273049349831950740869625140222461179180241603413862061123718215612516367153076197,12163153803728328555771884576670774241985103502910233516006,2608810269265688781118967317744457423132746733817864549264316566679858344934610919,2542211317351640611878365052081983419866633153461541938712404685741659489539806865855727213833663668245576775110704076798,414715562186394327147918122671417265294727288214826328880929839103]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 868295759604528617081752956062917792589108876842199000056687162801202370924710952827517454788060342588821977415487821113496095085441251229287103735768905613169703108451508383363246583340831003093988205189223977654239284919954412523117621731774781293854782382620776455019054025353595897752273203821147934973530004749768312681321266373204260963033243968462245406796188022231313009522616471299301051981548796160925628396960345687542452012517562472163191655713437704388186344237653902695979740107866147938407080502012760518840508160122646004526609885417185377880622323268223522289170064764614373775682430414306333161093583372152548472553901892265454073548799003111692138464279186878215748093886465959532295317283846771580346951528626169359686267563075676453812368844872045123133115288072299847045910025557351381430484437932187857553369056424236936269170675037881134699962209651969100813876464982449539149391326247124973661868240460481481957304097720406874989644892562345565374415084200671111063687544668202997044268193814715032137547698973024662683074946548253607086299377207073564677284272273446827227307802532882368134417037622976629800008740558848999230603043876533131886711726517293749792023241572208055107035437017774190415813894821885847923159214008006371600365788403772534994517166640097462338513215834861583073679995528060131431537379931873582034427539519631298600719689607242073541110789140454673188942490051553181248757191063972312479139252087283877195572321165640640479835939709643302400836593805019867784559891640102635803811120928551703681662626531651030024647311812867984368042105049377236938830534501388926477303169273211757003359695561842602890411514637603932876863065654316361173030317575692226700633132838797849729774526505847159208729977763143000216447423215951496380993622367432121877241032720551549394293878602308190691189256997376227608890746060713060341887104239180033743372612058858477735721742601854311211456814525508085045286712478451349540773711875509300124396820791225945145836828684305069314354856242302028991330503666811516343067683891838782164128949364108567782780228144549247364794333513906012695489285734100449832299553553677038963306439238044030858479370449836205389545309178305335907442834858445232896476479295783553175146345671291984317585299090152722752399504798583124791922404853199422865230375823009292057025561884404244927023829556241283154973892923251484201525884585013991092440550719029314612489470811599690200247446959632669594655230855301731027575854211916491715639742716982034988159015855955819901586688500061564404447384682332016723412620967881986871861419320298018851163135102858526720315173996629264692369561540423814889418377773335456057577969762730727380610655075858991414719011243556908044180510954559932822992773902862209088840331536176578523648357381189997922422080940567236237470340182434367576526249443350278763735444446732247081920688613520008256621463253323300014934010)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [68906775829747122647987215948406961908049422561662624812155661646598589074567539122805291849810548776,265861258920425936322660413900134553644,5578585327524833078577420722442978024133028231620654040146250854746419269519606573751127009284758819931845533041348941869,13384316475413527314341267211116853882610968811953292069399200427272813266217918379679118449023023,5578729417113088818341777958028007756174733406161633510658027316540094989364121455892269736705032953871875674700953786416,3268310416200443119517873313843,26611551483380846044780974320130101,37484250245332836636206585845585975,43242859934308968200162970861475899,204715715834672573900997509266607872060,3723877190198438901274415634493,329668746621658106478640128922217879615,3248500954916242623680628398145,30506011840787566422932642013616195,4715995396304378732523075711112020779254474119246810055074392015655016984122064274650502490624523433821706308,2674044787859239593324167927877,353595011656118440685056017081438378054,379785911385652039044756419051420674371576023047291109719594797721294457670838924121791730746518011032410832461836112946209593418,204715716399240931513455381263373736012,8141604117560938647612656664960098464539896412902682368078,233962301564954213651331188545892685903,3248480405686282557185776162896,233962301555014424824607952324516157522,26936278010965872715395334322427987,265859879706664532434231938141869578325,1916619174420104952083103929555010114066518,26936109651122743585088175274858583,233962301535236399153384214796618799195,679751948998389947358696851763581021624495014713361388566018011930417616817236817291051655028693338597334151407442014,562238001002685590428464375162369666168204019372290280859898140576791780885378230777288948248719254460511,186104251956814728986173395150039128160,329669071140206929054262294993610217593,12457464818379631884300172095346802401603737879774348449916,836006312281423415396679471098599787358636996282359218794343471230,562241829125464863223470906924154635816474183551149603452091541143059192858810500673313503454881833392255,194748527886597060954438363504550474099199276325012,212690515951475500046591039888205584536,4715995398491629457306087635484523006372095484599979485967604452080787590532017273849878413848036610844760217,68632568481767671835818346101874039332440279318749753007498036653703570054067893842200644380635797664,233962301555014424824607958922659928225,1400961865891750084465633453931906459156453945992714404,289791906470754029510015992413751482534,28559851264039846654222670534547624,5124461198745517434748888333303735638782564408553778334464057105593236225301044968864978128542371981615790637389858314426,34238985495089327422093532638320827,4605902984340996306743370539130300047648750768189523189806453319365143516419846000275976241124110666370750655,1005714021906456569191372601664977183076528130450353143153612009952163278339230518510528200672397228087495,30506001937267399876005604162705611,2052652364263082177601238731893233334458793,2052652364263082182445058595743188119558623,1005714021806315858212552390796947669055156820754083657383457879780261949994520661096466906171924663081441,1344008606267074144280213598360088439062556313096329701,11010154420404110445133237179549595657481251060137778256368,33702669903584687839948155593611970571023626236045862921317773140182048697382096101064861285604737602374888822414072915744728412062810629318162398222727758154492510307270892031]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 324546322965740125119733122078536401376775210077286855135121488567301409184525220184767670392961937714648435020565119797885276977683503123766291896863742858554355182265561016671909731163735989108122693279773042812678812215020909967409256732717763551472278494466267387421868076387567940935183528887360720553919401419296206284900827952574264357891407781121269892714898371944652506994290250504578783042874462931260270163069963018424446019307805576466743345574098636296291845409988675951711364433411198456171201921465680284893681419500113843733725870208634155482518700225952292575570897130178243756757748996485545729141736285385018109164928213395581846771953061238827436613106477938224081080862866355766730359960870154631567147529388701723195955941026921496424306082505564464667502541609988951895711753042660591676454840404475172198362637159386502353823793160201523102402578371415858659844901259723193553922466968873523547757249150019380343261037737155588005419987908100606100958264093252081515909861140304052300345077659850346196802012870460984857424322177860503322489459264263493619911740793306833557286283304671649453722603022617092056152428384827739049403884112686509694983055611274291442764260804266116276100546203022291907564186832306202905001999761519397733569948221086540908988849967146789717486004194394585396466517674486121373631479605931204408910007519863156196686654717693941779585243820933292749649632579134302954211902748723920674586901211253722490060839785063258868720639381179490782688431723788810170595538742827185506537014136039791718896109462327482099502821801321391914279283643650896693356158628803176212359146104272097652085021920191039077089644020096188848473513649696843390530600099005640768148169037472200403502456180091225610738261052809466462498942467014335700686795782721390019618151136551385209569338394783298934017311775690237891991621337169332891640209411338993700851923968015573701192069803115301812850166478897074696964238176665701379650212967566777306504020749050340559255452056705489476239243523783651862156479803990587459145497361959859520606206351850507865266269411275740784061611174972909990560199255076958015604787256134698234119568225017579226357096142845455808945984914037855512271520277209477543576401273408652485972360905487193065093064919323129687598455779122090744122044376541287596626872503308881044935419098502874489607117148215315043754166278618024758342969915661499891627399026306734761953800150701948849490268494489847319034637577262213086937019002980860977145809754674083433511820750489896580249738849549415864465364237813338802306655090368736365577314662237937723800468215816496411652981985845393818009239699530492508492358704493038708291911593377301963445021694051060568273990191302379043601628814225263231319606909637199609751132671735284140015045877527694828812674102713489406332427805859402131440440216799488430538205845273717603355407058884861593021292583802952317832095187616546194949521297337376598598537214512588281024204385043228318571623656200926280862209572110326264460670892637190536323064)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1921983935365441812475122746504782826019401,1633827694752627845988924220107037827442621389755238251254381151378284678797873470363293293172,492562808608475915345272273486732884323506431959789728872259996472848265717729218352835676829928462503019131504269941,334954783822897991387290868061192475177833047628914330002203730000982430180365978007607845822349099669794333455915638,60127295972714345134920931822110947793396781123763531309195430470907732747495462928474904795963079266189300570743,609279202440844512943460118660718717688420015527143423245804533498805092531255921490274135159244016687736,2743949589077180345444686791157288756656808326176066191378052956168048068037558108175200804257819697728793595131944082042,4035074528120634698508470564544008861194192635189269382445476711747160222177415795974068154753978798079036773004916923003,4035074528120634698508470564544008860890628379651608678739461695710380521132489098498397999566918467618579708502498974332,4035074528120634698508470564544008861194192635189490292248467344089637723699038834827807937515377095529946935987298998909,4035074528120634640273466729736819054941386019165149790907400171858575567682669888082880429696157620972241659781751872126,4991215226395398250032825292068607735303536767198358923229630738422211318014669304995277401635698572905257599,4035074530224983932483360132066011168131682910506482907395085131301361635291910633196442666580516647262598198824733350528,40888035134631102464268904792626034567606573196888956299097135009154755117176170946521318519124014810346182253185,37484279964356112486494038563166850,492562808608475915346106680091276903203512808738005944274111740145824113065622435900532726187384478222233620789172867,4991215226395398250032825292068607735303536767198358923229630738422211318014669304995278139541505714153429636,4035074528120634664912299431876945702650433218016663966105191997503910213367446505170530442421316656322617297967983467141,45191318283739038639238790670097030,2069129481395296976457563914099343244434055,993848158881901505218739533760214541955515054213405320,3479275619725248328994404160306048305324989068,2384766726211749250832804596766291594404188212113041027397137893402445456387861929284851893081510719529216377525176422605928163023501,137395427328017941342563295300609867774393012198030,12357650346891415024911161591053667220187506599963346893432437729025471736580454896352000549820194430663495044491035737696733902042929809,1073202298042764064009308119977154829242948387595184123944781623121605711175177338998342421008931288354395933417270652050311175149398469428484754,669741501215052879916647627000404743658132,10128656612265062702342856419690962472534056028547066732271053516429975218768396596464050789469944112696367765,492562808608475908236473794359890280572612238107538633641293058744965567336853465550860568467785814415001217734384278,28559851264043978941089954895534743,181244044937473800445988390233830422494896011614872,1484768762309598666152902183735459308220619613747288729,41216391921714895419078755432700570,1921986594145951935965295767297415696194207,4991683760158784831758849022624,3288119874385482509203531799201,4991683760158766779976407325346,1921983935365441807634401953642822892624548,14986306753848729404987803136130174320052639132428603875296706880131316799310341564065824362306220,4605902984340996306758787620167406315609601084115259224084533292615075016039860422678801989872258113675041453,46359081902571649497250833257051264767901897142919523996415749783106630611193919504968093337508907831752210235098036399348400,5124467355609599071981315905073599331994947681232008968279401116347137812200960535973534837641962816618302010633775848113,233962301564917945434038899713799658162,253903155390880393487528398829653039796,30506011840787271275027462660725440,62275715339868768977339414839420044496422758440246152309873346,719026694807556919260774790408572487316380644891641250455903999446030894218905544448280037569967291472606,1524585311272286708493139991796397031824095,26936109651120529921753928060541673,5568285395790262962053011509689899609682859833978876436250600571695450954061965554890325384124509869269460931638353566665,610768827454549121127057176903620027314248474822442082930148220995260308799036399062583030773486099390625027887045578,87771813331000600495700047657296446184220508878590667111767204014797918965182403627459756347000724427,5578729391109676712154105506569418273962769563594680336422713372553505262469794342053262867804810942698896437358530501580,1747791264973750805921305399223706556931025,217312649592337718890967849579304850208607896396844369937865748993374033279242704903490275095831916961521487875720323285871860716,3238208354804752692683515070173490247438489691723519895107624115150364102749140310886340323730933406126417968165332032499,14583605046972260609409755068971774547039797593640128474791505324378060855324423750065118331609009652111306825408183359950980834798967807]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 67686478231739660694035040182734443250636607071342868077706783431223250956602958519768741795093140290934251423292278557514046748356195632143285257776023369538367466356740627326763857220425970760193573690732179886111358402916882464590676890078624294946621956654008354320656268927473005063115456199968473638194497007613554453573940090763645694669128970177172180412999991869147098962510304926904999389573255399270361080021474215822066762276920486640095651175570102807451744862302025698269585185015314146076672953429328144340851328337458659687535497550568769895476060032712977366571068836404630492991566724456563713240860087648764954163384024085495951624662136315931297139828879796984228053973296056111182677136742328231406605689364430345153343914660361325189484570314704523646409666318695757543388050857672457616635838057558124226366516892182275265381697053325919155233415208813029164590456403556324748714346868598083506726565445581523478650349664843558951355051730876138059485968808454067448729521562087115908274514528260760139453607326165690362946401540395151894100450500056951194980235633167043739347061415596985137420400904875435446642522736231789083788473354267132475147183822633497335811308463645500071017219191692866773459200830344612905933951400763470573269125367917780932726716594529147480532883028112168809988445295081272932792728848261718143113577360301282677760962017574724594640924864057592733890621324160373712501996985384396538897254151514635808373234411602839137516245614823951006841344515596594790017903414557044145310586932760066590907644425682094690431306919533150347379190510998422926222767591390186363850230912133019474033835356695653513492114669570170325730122349961984150753773457715390693769646241210853813268067094607441691016273991660020280317546218099119945992679920949421910002409816573565029176981628686210432294098476448602475985582602199048350903841312784890357512264970555957568899135192452889281763228975310528432694512183937514993059776505038815031853502682738158063980401486899312663358668727732094553072485082745153698522699559001195553756072856052764860492496314421572901679808010851283073338422211360915526183288522910973306872144536011628813609513837112650233531994693044337153735029889559844385552985316907273588832887356706805147524403482737562935359605338359025131256478899329859047626025065617464399534928301537709221429637073070118752965422871975139779989696947858533624464236505709330409729428981548279736826555620713025743693359103613905737470801037878008057657371957217689998945481335191621837334263644506335707437859510518648006966749771521298869765611739729593588360868469001401878563308497251722868581236042256658430320865591152248423258970230103001974381104094671523552152424227705718982082365168984453830039434568420114079316119291496585783538339321537970799646156466605559784713924061360429650099134412106153047807941596416448353156932334604414171091406184748932866303563289756347884152561102624668698333077747582926039712500967166280777005628361458204542141)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [121319355060043456867103959883122723962839407631364,315253780724700754789121777673814502222305567226668318413803663081818463312504864036217702758973282255066307013745669,38483127529870697606102115145103375061953228572348399801606596809272968632537213113642470700202316925321756122118,315253780724700754789188543565969852083741668041268035678085258205439609764772648782410386184805223539949773177068551,315253780724700754789188543564974841338269101802551624192410286009889258039055714175585741960454325378948174046141448,38032207385335369270489330187844482045596736124680308565903787212867972637787793852978199456612281495192869116937,315254081778509811819858655913803572278309794280777250479977612827652594933699813178547412909021792110190182849944586,4697647403548669141369886981249535380798014898429620444125591683301260083309618853827252453993023901452573707,315254081778509811819858643690592521371061147241078705833277287418372091118189320953046459585293721772707654291004428,315253781128363238913364321502661951591593683575337272560738260764272072844877043805581290881372646718652989436959757,311559843047451256487213169641914716371721589734669272821277573303598067243341530572763464814395544427686726171991054,4605853704214000360864052599695982974707346803757561708426364944379156643654134966153386542931710867119643663,4697647403548669141365908334590565036420592342085444772861487627033781269201946640844605193671209463897496592,5003631253107044858070368869212452312646412713105887691629841162381060228821193753704555266264273387112105085256475974675,38483127579145903187666547131191308575275495866403390872470582646935014140319721836041240302597585122722272353300,343905115531862003166615502958252774896606814126973378891386262297686212660235856734985383341313415957116384875559719597137566743,45615393968470397653324907664298257622148256245640913759964427618000988462447552304765168715795434153539263792356642781240363,233962301564951795799511799911164976207,28559851261621994870869425868545229,9119517221229431237234095225758044218583567433313023037826514427099729153289463280913242626101488810612333802,10714332682006909240197759723791070090847230087715298335402623664486877347749060464019900188433728,4991215226395398250032825292068607735303536767198358923229630738422211318014588175356862794954002783900114242,186104251956814728986173456724032462148,3318906129728176068431477086555985023595849821438979623263132445259126260538634233100348405970485231003946074167054540135,281815159004974888111431009471082798441,186104252313359596696378314380592455037,6037050595286870904146627251750110741011008128421818367692810936639779676810743160505624191649642671025266140,610768827454549121127057180977691979983220647359333459748904543098197096130908900334863929482248698917298440253840861,309096916899942095062427974890405585600076906015980626947157897467408636974562325908004020709093898000334921786301918,49455518525869079817385260781189533407891579432593096803049633414580449480309731195169461764862076549246186790378,6037050595286870904146627251750105312925446921728008429135082705838705549824784589974078567024745811477110268,4605902979419581925293053898197046448439698142319172385454365273639853032826296125356731260425075289468542461,46362168531376897909364117479167580261625080015770786589175202509021083184829416944140967554245802780890747610579452727238143]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 949333164519382177459471010539590308738317024892941151585920418530427898430740328348503427556327371551719014556699023706413945756587427136307030937840271297052582382758316520356879716736718739469236471538199418320997977820041178106621762752350460784506117390923329378274071441897143405281649996494350975454409186384679348788469380250995787155599563357979507201371195723085729651192220946726010860536111897104390127969714844487077597034743214142623362440625336602466400594549492295121500829930272978156475293788885589094747004959943415203046184925427337556562441047576090287093160850396088040844580631172499014271035295791956182171172685161196041978119453719743808977654785652055649340966051427752686185352613173839913734184196310127444529293960037634470581187436266793971832494707397102828204442447147532272128762384331554442157654379833570863671060341792008745781585293215714220068309094054310852663602413018981683450433297312712239607500914169298416426864890466308748599053728583020494103213177050047210743828817545407296068528782554621039229274388159863384789709684171277110543633219090060420590705371837359072587273713518301944951314572446220710675861691162477520841495040017284336347274330612247739268260176744547685421164165520133427247551948548968501468570988677047706299799292786094513916322368107977529654551832021042270711936956137967048697158722113121132161750726057587600696168282703794444000620765785432893156473611714262448964874668933301079291931525140743552938630854405712378210905705688885235259045922391648716588337572830230188250024831211641018666294554054126129120579387453888864913133456883223083352541686942344396463629144359900228461221184462381748960187900464907598723730314650425679271232872330753178157047552622422664472656412710601105696952826572016475201339456802001662030977254054215876855375029242101620277405548175567741731082785212864828580462705489192368777481061395286613836487088819677092314828545531382310361493102921151577762341689004914282819103213372596842181966221904596891242935257223069066399761294478117929930502462864395846612303536533195255090009501715770357189046639653469208437762989530619135442084627989290242442419937804980530783952032937234391969131744854702666291949861356753127378150444728058454632359985568887511442795464207711682113439793593265611558683289464440126148661624089310353314195627717851563517735416564385642310544279912537372537183313006163907152331741311295294151973235208810411621856840468334542008951887340065301281761322187482428191092678944718287934497977058997358436382776121755212468332930527391437942526320812455321652215506765865763471911527170399848028646934962094343758101715055921249999728384409552235595432291996080161674337084920480908090822384154461906350116438981364515115747422086226676764141221385601727152431277289323307856897351534996400537812800233839017912366749100908266439784561352737081758807347182858816148115299429419426850361731704910263101900865572060950193243572)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20742921026019537041438474619241544920517744336087187433946854710696227462814055450343226933279665627302862744884014338907847,4605853704213633168826563717255583290115556623807804665932676267886585035206840676628738731388673460457807562,562238001002669290659330336002290969481554774134667753443723182291632290318496438336970021708423495786192,4605894020440613295557651207504241598308708366801211486791795608701567015259510479087564328042043069257850577,5120268714971372010766963154642,562238001002640767679023891266552130211350768581202272772263221053046027940817914688502384525150754283229,492562808608475915345272285710938581688744218162698682040140701394055155093670374954128597926637088633580978023014159,37484250245332836636074627270287120,20742951291692311385389644515951387110400580035795622567903750891268147937435334837053780081476911616439467899178908391677713,80118090437285212702934788681395120261129398664984414229847667904026816523229622556751600894224649347728245104402,562238001002640767679023891266550694594184158179663655509359762166888257941519912756933260724217627909907,37731153544918082919027209971757738313531707419459133901936586717638405512532043341490320555580694878625661558548,4605894020987526145960504460616173319636395550901195389421888846557198448432455281233442871167111225896181526,4605894024815214914330775328268052217092232940269241893485010610302297009649873029832350736808259285686525719,37731153544918082919027209971757738312626639862233535823320483986526904608414440851233121370605399618528223534872,37731153544918082919027209971757738312626639862233535823320483986526904608414440688973844541392036226950213246745,4605853704214934973355771706294330067682316044257724691636427974380660929280430009596536879420752334103355162,4605853704214934948895922423546514077714730793132218886918931947635986298856383493791053258131966608252444443,5124467355609745876051262301800085181746557044745909400539985322424516560021844098694825531668502268452851239998176993052,37731410423493791767432107061550271116773726263650053417654673354806802497853255037827272737085080563239245422365,68632568481786073341970789586055994613640297298095776870064105937790366601259695796131011187922018078,562240735433352876844980280598196648687993003385099640522227929196910937637866534554706874510075756650274,562240735233104092227394960373663363734597492641096091551291732014375786904533435262771822945423060999971,37731153544918082919027209971757738312626639862233535823320483985796109166478526843691980018132018834175648964388,41649108592760665377370515037147151214247249629513903584847778585220010830955753988225470086401391798561723224015693278191397,315253780724700754789088402876378238002268144460329236942367920541941829153392859917807817931938130973202213360475942,625544579833261175318103186420663985655566822606075178623974877175546921824885192734479320675170609774764335093096231,4605853704213633168826563717255583290115556638618952619867785983668924611301080830645232920932381157274787625,2532094851809025517753720046294133901369665488630797601088465066084589112047889767309983122840735626613922484772831076138,169926009045152047443463984080826735984805797678818396961719435553931485750609897379000514725183780844572268485351695898114105131,11403580252514925791441899335401639595295035232432882616469026487255541164113880362280724848676731694657063173075708885802439791094112044,80719317338475314009274495714173190540137573397504944116748734392739061990099495795561564676092068375288216657709,79516863536095111396595081648617049982121223932463884342946601415314570969240816272508150788919066799335865949998,78314409733714908783915667583060909424104874467422824569144468437890079948382136749454736901746065223383515242287,5648980704179792019649052128571436172959455751905817949418579406630232962404754707540412688020145849468249230825341689648,315253780724700754788988270331449205821351595249851491173302167716054572491440548613998189951585926316328258522685233,309093609839968935272670904088639392257037433751390167163880766683475733688419217398405927011241649465840336646545202,4605853704213633168826563717255583290115556638618952619867785983668924611300675152736553134985081751385251635,5124467355609745876051262301796011109793888072573372509163166566102413623234512226193553250769793505853324566585810198324,309096916643063522361416500463777589738710036904633162230813321441317273832121639407041423043936867203049782746652469,204317183291587639602919455634839046605766096416322934077015579989314874212607696176284230659534422460674678806787685020272959533297912880950,360819802238993382856205198276441412914944668902625503574137649775276328529758496536344845194760757387536152239704581550798642999,4605853704213633168826563717255583290115556638618952619867785983668924611300512913272810359877468435045785400,9780040336582667566276219321459365266251147297971730252666951648440773496053485843998395719299996044178333497,37731153544918082919027209971757738313531707446437183730541178427253297138662475954134378911412413735345401732922,37731153544918082919027209971757738313531707419473946054275896220501972113277730904005822675567300877671114841915,610768827454562560962642140369797812733384977206254269823092000725138334240172600024172680837378496149510729752485692,41649108592760665634242360028001785717222925683310218739904158120276829431403881300030409683189468119188478663755661389700925,4605853704213633168826563717255583290115556623806800280558283120102323860960976931077142506929120695799619390,74556741650555809357068036362199277293495864690653655769315841924655940698864660670450878759797376135370654195519,9706648380870985277904673052809698484145657218318345256707348805580391964018654330140155125600472022208585536,373681307389709497576037643585384480352050760336894767722311271418148827082834826484855921613959853790552033270259139362378850113,373681720569867513944862514950624619743415162353927949438410516217450036159075924346535670657817204712512529085350283708289097538,4605853704213633168826563717255583290115556638618952619867785983668924611300512893459723183715883034542710595,4605853704213633168826563717255583290115556638618952619867785983668924611300026115629236281531515439344099140,68632568481767671835818346101873864086204120871526007064555333854292688682084200153103777393247625029,5124467355609745876051262301645262986907291778743130137589640356748682382559770532473501295692381918698286018437570469702,4605853704213633168826563717255583290226038503351945056388743495805469422915941180545596132279804072883756871,37731153544918082919027209971757738312626860866424315979488049987934004968359579739762735342096998759504902463304,37731153544918082919027209971757738312626639983566459861956902778215830415775131013526647384727031034097879326537,46276449932334343385701124888062780402626345982687319264206392449748155717011300796476796543541526882244207629255228832980810,31072162627993493176257773197586533005836389749986651430235734063953387197064356859065965772511568776799275601037525602377547,4605853704213633168826563717255583290115583601858437009214849852042725215864206481484898288529871051715354444,20742921026019537041438474619241544920020178184531052539138140083577104059396343635376057172591342325138751797733280243097421,1508502239610768435658100780157918361839295239253338243827201871218929655344293756712316663102935350580925104360766870191710280982350,2532094851809025517753720046294133901369665488630797560643604332983886071524093220735149639268994366183643694554968858447,44045386015502121930689111117729664662468831653152527291764849826083536197480285221721782860688569017033221708948313177431888,37731153544918082919027209971757738312626639862225307898333455319878237068992322857075147314572021220386801819473,37731153544918082919027209971757738313531707419459133901936586717638405512527390800116158106205486466547664920402,57121161466763837735440994677633932089066715173052197692610531277515678431883097956204395055908433050176327884627,309093609839968935272670904088639392257037433751349722303147665980435575490322097041800798545700024207679788693954388,5366547121509196881813979700222847690733676888157975556461663161774211586045989105021411602821734727524210486087052795733,562238001002640767679023891266550694594184158179663655509359449951008301942680430765897597226758260760406,131006139897798347657386245114398782866570848095115249504978225478711634664938640014446096311643313758500189532601801247922411258157092413271,12721069709039218470185823494997669483809911337043107334087255491860478185540588555110383920997096855017503706885855765262473730491260760,79967783711987687376349861923200602691377355008832331586800561764565044916392712161072981830082203421265841200985,562238001002640767679023891266550694594184158179663655509359762166888257941519912756933260724215211990874,343905115511675860762775933552013144110919300519677327102502422871361782760438892683592808483146774478359078363241469115027791707,4605853704213633168826563717255583290115556638618952619867785983668924611300675172549639573240860013056073564,690804152284085641616348260220036609650453043562365709887240033736976198696185468166194926405054688377518910435598173,5124467355609745876051262301800087668362739093679120177451226056528717062302598085433412733988386734250336302665054658398,745903631713690569787464097775393818478594154700009821128760925954796984168934336152258904964528343195487,44045386015502121930689111117729664662468831653152527843931532327545502810141025151874012026449887301845253046231472890027872,7358105801924941113893270401940697107610173518406762762734228512943485269828633395967374478954937968962412488,45615393951229915593134756869673589941909576033725993916585174224935054179546283258040087588714933399460804102313016215838668,30506001937269170763403694930829283,481953554601110675916587600836883703380541314993070054,4045161443811260919163344004371161120256356672074317290709852310356951113867828449449947813489785680279808340200828018687]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 9920604902415482524228202665639830223034513235344316475421930353586898892272911539707885857742591052750244700594022874835269362094075715931392202546803448238153612767778154336509967295532534465730015469440593680170920749468553410775328781705143400421551483113750120378092179129438894566356726996002115643281291519702077194792481989984654533545031271676942485863791637290833203000387935850370723008888987835117613226696574906128701284715279977118642771319002598969433200938214346318279227702194198284521065322515343156856226389116507720822116084613994730164390798828129600116735381979904389123986744377017441617752868953818988792015003573834802818050684242485614586813481467362034814670140499694908092334994300893856820282961107141259092174636285784449583872497059570833543545113033332278110824571703238885172728855788439087428443728724447492469782526976684830446070543166850077896699072413030556128147199286016233230610235097117584029583817512397890697610186288223108574850423212942295221668608462271455867371258847844089274362141475391218506399640463447077461089666378727735411908524273771203536828218831571600772867613401842409839906391826988074452857222799902456559562907339699125381297449837706669024031453316043938200308359464979478338219397502987512014088245903401170937890547231452871586823945848097849348292027873339132680369802078283217630868947364884481124795359444725066238947849252504433145131307946443181867415398542857528619254205996957659388190163013461952821427526987623165292708945499570520549317467975563086940642009350451316173215584292522122081022248608943835786803056419117464190640752337749776982035036927456085511541345733355275487546414470913325270446204266904305210763067969404337273470736118552073520612511527598421069085701166759534399055190962335980858897376094353157607692288799616689287879041423270788346876722614638731636875746329288700838608737089391839293476646015174258481014408460696040723389476271459906622787548978138609991656775829257868476346791599443102266063471275587360187981309674135693235453761255019342006185415774900434662988110541325169390796177789082745957665670535923107340770632092564857826253441072751417558161230802145772255880201500759026882017862810028672968585032790423544291034814741213863745041178033278617894122226610298669560401120514419442199340413899344562920038190118472831400422721924188780500165955082227329758414925240005478417761003717855696144816575999780615652195859097219412913468561089965711766575774505625425336243995505757312980872497938698838649576690738398117018417382931783030880868026686871222022153188292370341474007321320561534902556169679616158246172549502209664942045452463614142375615342771056248442577689613313490784932899431827445353635619531320848571735358869305035587314818405781212937512891003387485001298158763702534068788060084593691381206921504713594929954486939901592682366664839578675170741287498282077574151982569653230961795206603769193082552918717395572279218476237017568060679310556323808338452051014905642740367424065599142459335828476826779293426182074008330901261067254857478558214274376579473765230183815285568346107591473942085351400752440223513877296414530539045465481349904761537299605)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [38483127529870697606077669718194483127965748351756516782038544879214658383240396351682228128487950331278144938105,329669314529127008577261581697711349882,68632568481767671835818346101873864086204120871540973572919854730347692860643302866556178051306201212,44997404164303305083321460570770432514618328326669479685759101,356910049444886979597161744388147355774,37731557238762462776175289903613940850246257669149487451725359000345542883391292315490843940398846555214382735487,23594858167529844208449983543747379276386771074,5568285396541796588540638142606384759426873328607378913765377270856738090921457900576738083771499130394036557250463637931,37731153544918082919027209971757738313531707446437183730541178427253297138662475873004740496805732039556396589486,68632568481779608139897462359707974644414388602621612827394100350055706307734684416569122585728623025,37731153544920543876482071037068904176968364541191663722516170187131825353028960399365715015403759329565032423858,309093609839968935272670904088640181495921295016208995477389843609969644664338881202616397673251828146474910899872179,2562385144524194643470329161761041151615532300216352847784241297470072125245936052161848539211400191088248245239209370036,312791155337426103939249153029827646337830121538291128449745907815977160135273194938258087042016034891838891298496949,2562385144524194643470329161761041151615532300216573757587231929812549626767559091015588321972798488539158408221591445943,37731153544918082919027209971757834655263829958033324643236064893795122639687810586582655827316722937995538309560,2562385144524194585235325326953851345362725684192233256246164757581487470751190144270660814153579013981453132016044319161,38182514079275647453521625125711382609598403386764190437306503632910771616824561632750101355055800505058900156858,2384667895700191233506266889620079463002649706299319135497729961268956751624448935793405643993793140335270523248613833513768243536315,2562385146628543877445218729283043458553022575533566372733849717024273538360430889384223051037938040271809671059025797564,169926009045152047443463984080827169873470248894026934460979364575663898033417778570586182283420095944285597763327116748339126717,312791155337426103940083559634371665217836498316507343851597651488953007483166412485955136399472050611053380583399870,562238001002640767679023891266552130211350768179197976637423916267139646126362634917767973872220210569663,335773961831563606185106332379813232715281648465723524915196411703651211874562704326109782375269008523565929859821078978865766848,68632568481767671835818346101874039332440279318749753007498036653703570252144346675456989366881198529,15991843968369449477657780630493689891955713407475999108343272576002800430179670523271343059557736705128651242116926918738887249787724226,2562385144524194609874158029093977993071772883043747431443956583226822116435966761358310826878738049331828770202275914179,312791155337426096830450673902985042586935927686040033218778970088094461754397442136282978679873386803820977528611268,562238001002640767679023891266552130211350768179197976637423916267139646045232996502423386369289957253573,312791155337426103939249165254033343703067907741200081617626612737184049511214351539551008138724661022400737817240006,70273807532736506557788398873101792901844153708240667978774974737310127758717165673152933172411998666,68632568481779608139897462359707974644414388602645562820189757616200644695542928941897256249558409695,20991059103942202519308936493146449117515703258240869024190106922058846075387842569702508329775784380299029028839677969408480,4605853704214434245452939831854983099158481099802573781455269262689888327157424255097061914665295993311961592,30506011840789780536657630504722937,48152298642670370033991917342643365474767509431276211568571902987506328063]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4288196930109898888369685634078664096364642168080247829700891994647676245010386399320961726743274372820662119188775125301784008584087728401262345382852207036083565439155048301243714635508700337213770848178645125127803283109849347845669630596011602637873027416483111368180432799653081159040668306608507799187695359466667952700562450861242701813646028193150098890249725878374858727503771019135023369792812982768421922141423247726630162102332568494863814369664842674685985097627264470697256251909374496807546315563497702038720459948118221733710375426545568898128928283398308262071305594047539460672221066786273863001747804362546531569433670771053024685169615777348428908958318171325520020991237290065566296266928395094107435718039380122604928680243342333669038686581866845333941008502661887199313221089440593041961634263436742511967705227353855189302994276754282201225954598127532293440659272014404719614233209926287817065684904276713725527792300838937144476979521438118145052438776239571186799795048893965718637961793056133200544926164140734855142686425506658638469191405835165850862439883815927923826569776404847555659052714049724751909123583413950692347203854894967991206277119963915866056663628268016700925523679622693684640008671533317676032746545582484627922246374737387003344415834896165709178391369147360847985881178344142451454936426935360331620064022284538302643539906694768789779862224748819476767242885348622544401826094598966181523933142357956955442643707757439725008316468903610567517428064280194013085815738084425505418114861985750298381105145245228007920157570544705146237564465514190118609867731959126143641678175096605753020288111433356380170849727921770957687145103407657709610300958413801706329866595985875630553397339933868664033035606492014482570392725859488888801214350435501292103448457219668659539456106760992436489410506167862358727434334710384629171515268564603365562703194177331836941780256503704924093622953317694758091576333247333785052553798965390398051980509062251198085114824942045239154745696512367505960602309808273844302948573849631246814184026820549940247033655110227348741704008038893014299352179877524892588498277713626905741177919958975240554648553206162602390751166397978662535060059015689096955337994242631706230559869632691600538520257539337782686194466430334912219890023046430896269288354690792297344872019877199806221137476963655509874399933391072955529602115999020563085153578334763740207751798558864501541654113672635450167855845026427599984386756911538448692544920678792145301362550721891281568706710574669504053788014064813155155101271269291834619432847767650179934457554781093808198359204198284998416992459650646662350297560367827240495459110876015842836595062060922832298672166368122169189620021375418867590771245529179345037540917533581040172469950183410098111416628140986856649400699604742542875729535385682230445826261454343467976635419659148068966391836232639050913085353186838524802780200539193007745505769711079687706097162322156615999096127264)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [69453588510942877086148710537932684889836715171655713315115310759906395384017399701944115731028353591,2562385144524194643470329161761041151311968044678692076671776791588627856926126999965288574459598251224771885989237989944,4605853704213633168826563717255583290115556623807804665932676267797376607236148068562104878451659619371688506,16588297029294892437933799770371170535179532725273211730655835223619854649742028773633347033342523,309093609839968935272670904088640181495921295016208995477389843609969644664333436684745662657836414152766997456331405,309093609839968935272670904088640181495921295016208995477389794567117718985950796852249740428463141022766451770106522,1113222590450879635522677893784021992593707199840540204773215845283302761053864357237399725326132802855743,186104251986525289781412555755427701568,670513572756935440783799372440921282776309748688069488,9119519460973605974201777305878708163327649382739812516589987368069113636895235334681669303487766931001418694,74707103424297420679000054755658478646199782160282653998546097004478880319655446582693215652827219365577342690256,37731153544918082919027209971757738312626860866424315979488049987934004968359579658633096927490317063715897320431,208793920236145050045992084981464117139520994389252141862667191739393156974601063181712340502304303372932242047848114466979260561718669059071]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 13614604053497074922166936890169817043991812128674680904044570818119992974555574288329467725317641785443541908080858412450054622901389901980246273230146972877901951433629033259834429549022109367576753309193451059084747918331289992127936299626855554182674117961693084006604506834085738145214541252320185975124131447297885682616044099945351577436325756961653961955912166584137282789806131704487540517843021218858243490040218030890827281552885571460610689745362065531014779035748710491602772293092906557394868425678400346396980262112648164902350307676805777276466741445240056758750278552113800592294195496495698455332862064171402600138401007116590184317595634603870807439975944474639635057637506240616710315485306598099706655970244369542683207108626235791964357920771788360511290651063782356301585311562494382079127674562128128565158804105995599937238214224827644607617179958684403138420616575812379198803621418939362614554691857257127127395433964775939229973103445942042609115357300946693865138668329398773783369837748310148954933663220241966001384630364749913553831221292082772642801611571772229849126602786199008186736205777876398295062148524238860551636666009681178519854248959086954330985176738136213680233739881333177828000200743875933108532413830988590717983452893391358261780910769197806566743354208197529100332505832924588271346502276337802313148649682612226023456336683295480889247306970520615546040706915031466178260842878614513677120518044011856993420667799297853687139565937142695010904704769650285636492340320669889662344811029151244225164498614239588455973343097920609046108055951569224024588934598884173324894224202334239796947699530817683673738817329125245394879087006343268026130316701006508129950164566118935192075807176247751004089390631863500327688032260106311096275916814407430888012337177452436146549380458632024005305418481105352558897470422051917559041711931439701099912364959675130336276083902543503891070975758032428431539889556941502543861706443579615363654100023615539177583089406460372657352881348232682238610659256792359456040896202575178304674771463476186001385105735912426774169163402014059459498418915247956002687376118668687268994826050015915825639023071292484980479761256423755928301959406399331729722589320223096891857064697386192868205708270140893607113507221346228789500609472727834087343276455056620800352922733703571135871799591377302264911560487219765495858875832450195092020272361105245500235185620376760629308142511489873516305616440590355823638019089525513830310586983513478450865525425089016589980228480848702294993055350010655563567350390278777656412310794508051309203591061848216503497550429769295390619809540096914749714303461687368640121734525993485041644733630117885606474366068283202248087886938626957365032691029354363991281446929213422234107154009028397240865969941076655486112736210473125079975619219497)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4605853704213633176976697765479058209229400344602213589777804898682403125557757499171707801177784673277944998,562238001002681512874763384098634201921421598111491864635144441773026043706468738373860737888818978464936,128983095350493317943826121997978807315475684500653,15577653234929713199536579652265138,568963797815958862357076234303395597449791686344461727100980740684768380433003829166178599526861478405299,2582562669242502918968932579265023301873792895892570398608264795476938534396091686591876360175875285693481720208741737655,2562385146628745732207199422290194214418064083303072167991617813917076476881718887442173189453830195289654044967689102520,291097155236843444873540088201726701786417735044081774921435357113564399354418758900305478754137964840080018129701528969712608442,38483182627596004289519327020791383496760658431224987304151967932674295428343412458010165910176419371294161740987,2562385147831254578552818664793319599864351590006466154893461167052568768117927129906204713012172886951089492302988682429,312791155594315872084196940220355900582305119126438519322545574228588825233961245086043540929681524383698316077147327,315254232085266469053753597356812798343298678734853565175126510317382852069627261283234988209684844638170817142826178,254551502322218299310241641587283125058778035890078553448769139606690552146593461513833866616732001605172696964008415588253803716,38182514110634261729027939343726258366935241648800937262822606807988084355379014765024045307620473888847779964103,312791155594304672539732971530143022170243566769936269793467409007822252583371755843015705861105410458802930346730697,625545331495330304674406649111821498701394171944380820628431468275264350361491962778239677313814906417902069011817675,4605853704213633168826563717255583290115556638618952619867785983668924611301080800928625430487753557578720467,35534320707622490737542893025490726434235304731905649103043926355718513431566096836884892622217111558066593910724232359290083,568963797081644037153851146086101034821435948793326971134811856181367213694726185335637163046358088787180,2562385146628543877445219096434334756017498919730581620341103719703250878513252296284771057649283566692769774443079771413,14117646546336618962276617950438722,224758618518709255225526181915904346413303103436222351125336401986161532554318924109017883420997902135264916122661442170931750275,233962301555014424234168026778808657284,312791155722771952282320439172638864235629551762028160548968242393987885132383445425620846595287740853499250239186390,2562385147680947833096769037734852141582514583323668357163205826642682083524724134975803114292356697530804064926449116671]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1597473235954495182647881492744978712050676469167628799100191821857434295168168624730145154942854820205388621337249558178251642559623396905103826947186389855927547524685412211656671937253667583141671501704315213715622049024065928557493944486255917715630343820122688658786221315600638230023366294420154501231548599079573864027923978999053067497689260422351572276320868781073992224803266964386575681185746052501711719088740467449353561395436496349937514054601083153168439525633111632899967187054493215260774293843026503236179532801930145295777947652431098529437130634458230791812690495297887283904176616637139883384157508567188233285580880841524640976805159425551078773113498593526427592358817265747264350435487892752006380259778572965816348592075178125414093058637248519258166326671083896073382092319446185429700133218150173238576744231654870575703115800540033292097977238504151018396548217889040162005164866191109171141582392465047434000146384132150685846666085953870975875261587564933900492666037648344567395434253109250071552668434645910962666630451605503310367480035512527052438488441880663031317003169949070092967253493068986275200191747874255488089469893606700238685312830172026642879394423244330439233294733051226228253961604156845736652854189788046987732284167961579253320513240426946261534055204781834202678293406642148378335832617039961208018386938458207003388613759602480768895498041260250072335272458337687443742392443640357021406782927587772933636459233890121703126569489555470209157609661262395412374383249305361942075438985745634375772895388470324387454066981653053795721774171780672063725372996879375341849960673990165301094477670886530987270731105609983408892254540021955165134348770076171451083070169726903351714019818569751940740607538109321753848007550784461112204389328597144938847115970621622644209312182210164636579124688702657045258775957958126038257128233767378928806933669091725325066757425687937030058312056267129066769874027200601959388823605126083581264139264887545717308549753092167361463027403783840760113786018726814458926671683621338048605919251700225079639615929547461618554478059027353570992705605762564558636539233062429372787203411520440909590861726495171288371902011666676042242814878629330546715611825924471859132543279074231988661023184584323971654818098964904594745723914626493948605615986881260828553059671221358616322778646336200861495225095100322985029073767244154542246376091334188708958475438342310610297388396333373023619125006956866562176574570546506810690208761832160917832528338872459642102965572351202578380690992068827010402091691863958080333907582554709115291680970102492014318056957570561914399495576229825946419003053534026847945141927165619543058636644149799471315284370719458144919894981913018640693889199784098600766129321449465419111823088483026990839231790779808988779707135804642117860837156606334495993933472090270739665361514180622069652828037994012928230084800642310785)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [568963797548903444365105579543332722313142818667286648361515129140831273468098144426258419428345243608622,4398207114772507318418181807386756663439583951434716362468862006211950136143003981248655287921463953477765504802486330932,186106605379917811095299913527937214006,1350320191869736096962411541197402430154301,233962301555043439782256559363097142856,19808706715501455067259476048196443366065953955937448292076765907772128856028169422321713221964102611674334453985437017331050940150687317,69453588510942875629080341505186367272425582264464727968132109036250812278641787137677657492177397689,4605853704213633168826563717255583290115556638618952619867785983668924611300675152736552397079274612553000892,38182514126314935581337949208720036986133216764306229912229515457710126616642643685584433726591814633879563773924,38182514110632894597074255950846121514396520935479470355077324136030222114893217069376792236045472427124061218805,69453588510942875629080341505186367249387714894833069808552464230793142864465530849733859218286553079,8791697614227145137239620243724116068115723582235972616909512538001519276238151092275425954152468794809993321307323118936044701290639625335647348735]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3233857702203293087980381058513733537979451827054810859396248987175368999809004195809860881348133592670951376896156669226555826770663944961737510124566386113321898894634634399832828193026666691309448468610161683632156754083828262839605119661183293154474366163975440907686103867186198129166204969635524905315452014938005727434777397235799401970221406219354149197269598249551331351463912819689750984979948337884555923140146549841786724204683110505659050172146342527725260828695444245689925534568769998967800348949222621284240920205251714915942061973924644288434505341619524921923106938451233978153258323711157993540248331542012660585940129435756485411925747552415378490129755692506855270097663365658398914914139553081101765089968934645315122925401789922755942935611378831542515212590289164215846236800829397441068897805763756672320730910395813440198055756686662283784880044766847145345821950458387025077301579458936526110730311769498131190071266434234346501363640660918790579942777923279565091453464870009871707495755418080403898126567584653590994823993566425016544478282582080399124130719703701015129325177837649495705632842102313152792260631289473338174319970412557702825052734248398087244882783853806556616126728737819018345260806819407790008705204910697346163148997876100287321213452320900046740045305529165216985104822760767167951567130916265951427070361307970874207306950793214060340848238613129788557449878946195938764368825219938999213581250618039226588186831134973381816411462051229029037877205082833514363346123082514035579507141362795500507426973465900664006558823308104251570449076782764752517608645107829884177141892254857976724776343235440406957988540134109058744816571947479613017888199577454753331809850862455531028097060600698277232866003277239406711369472355774299518192265097140300291705860338505642884945578972523073494995174755656403736136427722365196423319504478032017233025338774269516936210014191343581721885263427519795133498380620750877705035671103273774349233619311904745680217188189160085189958758507756120898036260028398770230212368794738047713653376151016397723598808637514237148918843703702330968553091306786782045568434202157571375703921642922926661463251493295878530410030559896327864436715704893423671636424982560102020487802828701424070829869164966400896336810720554995951042146061755913387193167787412485870623428505102452770025498669677688486188607515827287862545553757155907259867786662735260145507163172557515745478441174489257766426465863053452988431535654278744985483678883707262168998033485968214500131836104780598089458828122403945182391631196013648323224164570480657716755072352596868213954158741581688949346560695913568672921808755551640361012946397304022138156822470143469401430064863981004497716628285980573574131538085232117272607311535804952567099875888669091655382881168948043574269815891831645570371975789792697175712941712100139274430898497196667198115470994461778817707340837077554223189153092789997242467660372523352417139886775948624627548316289)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8478221253777206497690471375144820220872523790873177466864314481297991072322452388214611753674874]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 123 s12 10240 (Replay.Compact.unpack 123 10240 128036326438821915828157290608852054085745185038655294457226969760819641553504715752172872600360079313921282946884600604821687782005617131306004574890883515811118907712385454903803321868528446251181188830071826775412729275281170810297723039908508099391552718127099687597814395401683618433430413485026552830111982184465358101954761487122066441917301606355330659051883732010820759350640675851586827372238903892289731253925004403983915106239246868776564930437503273756033151592532818419548221221837817878617044876131675586694474742212287328407573905277655534287975695183888702368589409282869578282237612227958563489739873410849788749655498667956537054015383905296946431188308745)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967241240388821705670361746374528588822308759582386751275016 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))) 10362
  rw [show get s13 10362 = 32566525340634699967241240388821705670361746374528588822308759582386751275016 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967241240388821705670361746374528588822308759582386751275016)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = true)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967241240388821705670361746374528588822308759582386751275016 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967241240388821705670361746374528588822308759582386751275016 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=77 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b36,b38,b39,b48,b49,b56,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j12.mpr trivial)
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
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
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
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b36 b38 b39 b48 b49 b56 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127
