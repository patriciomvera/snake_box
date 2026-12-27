import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360486915)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309255) (leaf 4342023)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40134926082057) (.fork (leaf 653673446876986924340606976004) (leaf 57729259741193))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4243725) (leaf 43433863536647))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 45631544647683) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 64327134912533) (.fork (leaf 47830836387863) (leaf 30238247673863))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 65426780774423)))) (.fork (.fork (leaf 18143619768341) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (.fork (leaf 85216110829595) (leaf 85218258542619))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 15944730714125) (leaf 703197093815532109814848192524)))) (.fork (.fork (leaf 4292893) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 723006552590849306451524206596) (leaf 4227365))) (.fork (leaf 4309285) (.fork (leaf 30239724216359) (leaf 25841275035655))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 50] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 22, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 22542605918217)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 57727112241161) (leaf 57727112224777))) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 732891937394506634678946267144) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 58827831877675) (leaf 95115071037453)) (.fork (leaf 742816011366238556284191539212) (.fork (leaf 742816011366238556284191588364) (leaf 742816011366238556284191588388)))) (.fork (.fork (leaf 742816009595297080363077369868) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 86] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4309295) (leaf 35737416622125))) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 757673105447744465411428859922))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4325683) (.fork (leaf 4358451) (leaf 64325524299827)))) (.fork (.fork (leaf 64324987412517) (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028))) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 65425170161715) (leaf 30239992635415)))) (.fork (.fork (leaf 65424633258023) (.fork (leaf 65425170161687) (leaf 65424633159703))) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4325687) (leaf 4358455))) (.fork (leaf 4374839) (.fork (leaf 35737953558581) (leaf 35737953558569))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 33539064487963) (.fork (leaf 32439015923739) (leaf 67623924949019))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 25, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67623924883483) (leaf 35738221977645)) (.fork (leaf 68723839311925) (.fork (leaf 68723839311917) (leaf 35738356244535)))) (.fork (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956079))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823350956063) (leaf 106107234672701)) (.fork (leaf 106107234672697) (.fork (leaf 106107234672689) (leaf 106107234672673)))) (.fork (.fork (leaf 106111529656383) (.fork (leaf 106107234656313) (leaf 106107234656305))) (.fork (leaf 106107234656289) (.fork (leaf 106111529656381) (leaf 106107234623521))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 24, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106111529656377) (leaf 106107234557985)) (.fork (leaf 106111529656369) (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 48933972287557) (leaf 4243781)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523123271) (leaf 52232641437767)) (.fork (leaf 4260167) (.fork (leaf 110507965620295) (leaf 110506355007497)))) (.fork (.fork (leaf 110506891878409) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 4, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4260169) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4342091))) (.fork (leaf 61029271347279) (.fork (leaf 52232238784527) (leaf 827006209981051255051862458382))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209390692394298373619726) (leaf 4260175)) (.fork (leaf 831958574674898568059919368208) (.fork (leaf 4260177) (leaf 4292945)))) (.fork (.fork (leaf 4309329) (.fork (leaf 50033618231379) (leaf 63227757764691))) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 48934106603603) (leaf 4243795))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342099) (leaf 64327135158341)) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 51133264076821)))) (.fork (.fork (leaf 51132995510293) (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852))) (.fork (leaf 841863304062557165278745624596) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 65426781003799)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 66528440164439)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4391255) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 51133398278171) (.fork (leaf 67626341195803) (leaf 50033349713947))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 68725718605909))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725718556701) (leaf 52232909938767)) (.fork (leaf 69825364451415) (.fork (leaf 69825364418639) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (.fork (leaf 866625127531766708720460480542) (leaf 866625127531766708720460546078))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4342111))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4366867) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4391267) (.fork (leaf 64328477483107) (leaf 57731139264549))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031205))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262))) (.fork (leaf 4211047) (.fork (leaf 66527500755017) (leaf 66527500754985))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 59930565173291) (leaf 67627415068771))) (.fork (leaf 61030076801067) (.fork (leaf 67627146567755) (leaf 67627146567723))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68726792478765) (leaf 68726792429613)) (.fork (leaf 901291679355675726399020826668) (.fork (leaf 901291679798411096616602468428) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4309357) (leaf 69826438324303))) (.fork (leaf 69826438324271) (.fork (leaf 61030076637231) (leaf 69826438291503))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 38, 22, 118] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 906244044492249402425136169038) (.fork (leaf 4211055) (leaf 4334095)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 67627952005219))) (.fork (leaf 65428660183123) (.fork (leaf 65428660183091) (leaf 67627683438675))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627683438643) (leaf 63228563054643)) (.fork (leaf 66528440393843) (.fork (leaf 68727597867123) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [57, 58, 59, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 66528440377399)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65428660084791) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 70926621139061)))) (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 137997098901611) (leaf 137997098901595)))) (.fork (.fork (leaf 137997098901563) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 68727732019293) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551))) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 69827243728991))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (.fork (leaf 4358527) (leaf 70927023841345))) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 74225961426947))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 108312969388163) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 84122371432583) (leaf 110510650499207))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657)))) (.fork (.fork (leaf 970605443289509498214958530568) (.fork (leaf 4424073) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 980510172677204124230803816460))) (.fork (leaf 114912723607693) (.fork (leaf 4440461) (leaf 4489613))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 66, 78, 86, 102, 6] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [70, 72, 102, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 79724190736521))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 99516071190661) (.fork (leaf 1000319631452557347465475424276) (leaf 1000319630567095617528907464724))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4571541) (.fork (leaf 87421443301511) (leaf 118208171548823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878))) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 119311441272983) (leaf 135804115935383))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407703) (leaf 4473239)) (.fork (leaf 4522391) (.fork (leaf 84122774184073) (leaf 119307280490633)))) (.fork (.fork (leaf 119309428007049) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 92, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 87421711769627) (leaf 120407060602907))) (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 86322065875085)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4522397) (leaf 122606352326811))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 94, 110] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 99517413499013) (.fork (leaf 125905692565637) (leaf 1039938548413022026771641434148))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424101) (leaf 4555173)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 4456871) (leaf 102816082665643)))) (.fork (.fork (leaf 102816082649131) (.fork (leaf 1054795642494563965795006758954) (leaf 1054795642494554958595752017962))) (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 1059748007188411278802929418284))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [87, 93, 21] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [86, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1059748007188411278803332071468) (leaf 1059748006745675908585750626348)) (.fork (leaf 1059748007188411278803332268076) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 131404458746027))) (.fork (leaf 131403384971407) (.fork (leaf 131404458745999) (leaf 1064700371882249584611597336622))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 94, 70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132504104607889))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [96, 72, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4407731)) (.fork (leaf 4522419) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (leaf 4440501) (.fork (leaf 106115288719541) (leaf 106115288719513))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288703129) (leaf 138001394393243)) (.fork (leaf 105015911211163) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 106115557187765) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 140200686117051)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 106115691421761))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691388993) (leaf 106115691323457)) (.fork (leaf 106115691192385) (.fork (leaf 106115557171265) (leaf 106115557105729)))) (.fork (.fork (leaf 106115556974657) (.fork (leaf 106115288670273) (leaf 106115288539201))) (.fork (leaf 106114751668289) (.fork (leaf 1109271653573455062324326301856) (leaf 4424129))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 88, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 80, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585))) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 112713432342661))) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166712108022117865006071876) (leaf 4440517))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 118210990497927)))) (.fork (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 1124119076801860423673539772486) (leaf 119311441666247))) (.fork (leaf 4407751) (.fork (leaf 4473287) (leaf 4506055))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587975) (leaf 119310502109321)) (.fork (leaf 128107668906121) (.fork (leaf 128107668906057) (leaf 128106594639945)))) (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800))) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364104) (leaf 132506789224649))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4407755) (leaf 130306960629963))) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130305886822541))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130306960629901) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 123709890896077)))) (.fork (.fork (leaf 132507057660109) (.fork (leaf 4440525) (leaf 4506061))) (.fork (leaf 4538829) (.fork (leaf 131405532717199) (leaf 122609439662223))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 118, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 123709085573325) (leaf 132505178595533))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 123709085556937))) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))) (.fork (leaf 135804250415303) (.fork (leaf 122609976533143) (leaf 1163737994057486516208356474966))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 1163737994057491022557568614486) (leaf 123710025179351)))) (.fork (.fork (leaf 4407767) (.fork (leaf 123709622509769) (leaf 123709622509721))) (.fork (leaf 119311441666201) (.fork (leaf 123709622395033) (leaf 123709622394969))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1168690358493065901385463300184) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 122610379350171) (leaf 121510733439131)))) (.fork (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245001371))) (.fork (leaf 138003407855771) (.fork (leaf 123709890977997) (leaf 139103322218715))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103053766861) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 123709890863197) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 1178595087880760525202285363292) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4587997))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025195735) (leaf 123710025195727)) (.fork (leaf 140202833862875) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (.fork (leaf 4587999) (leaf 123710025212121)))) (.fork (.fork (leaf 123709890961617) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188499817268455153417691201632))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))) (.fork (leaf 129207986053219) (.fork (leaf 125909316427875) (leaf 127008828055651))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 130307497681093) (leaf 131407277777123))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789388489) (leaf 1208304440340565946931072008296))) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506089) (leaf 4555241)) (.fork (leaf 4588009) (.fork (leaf 131407546245347) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 131407411962027) (leaf 129207851638955))) (.fork (leaf 139104396091627) (.fork (leaf 132507057873101) (leaf 132507057873069))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 132507057627245) (.fork (leaf 139104127393965) (leaf 1218209169728260570747894071404))) (.fork (leaf 4440557) (.fork (leaf 140203907735787) (leaf 132507192090831))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 118 [117, 114, 126, 102, 86, 54] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773255855))) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 132507192107241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716307) (leaf 134706483716275)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 135805995344083) (leaf 135805995344051))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 133605898215603))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664576181) (leaf 139104664461493)) (.fork (leaf 140204310323415) (.fork (leaf 1242968575382764907675556167798) (leaf 4407799)))) (.fork (.fork (leaf 4497955) (.fork (leaf 140204713140467) (leaf 140204713140459))) (.fork (leaf 140204713140443) (.fork (leaf 140204713140411) (leaf 140204713140347))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578398331) (leaf 139105067180253)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4555261) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 4456959) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1253401))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1433647) (.fork (leaf 1466419) (leaf 1482805))) (.fork (leaf 1499191) (.fork (leaf 1515577) (leaf 1548349))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 22 (by decide)),⟨(Wedge.Fifth.gone h fit 24 (by decide)),(Wedge.Fifth.gone h fit 25 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 26 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1564735) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1761367) (leaf 1777753))) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 42 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))) (.fork (leaf 2089087) (.fork (leaf 95119231787051) (leaf 111611906449451))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),⟨(uniqueC h sub rfl (by decide) 20 21 (by decide)),(uniqueC h sub rfl (by decide) 20 36 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138000185909291) (leaf 110512529023021)) (.fork (leaf 138000320127021) (.fork (leaf 138002199175241) (leaf 138002333392971)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 13422911560) (leaf 13690830859))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 20 60 (by decide)),(uniqueC h sub rfl (by decide) 21 35 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 21 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 35 60 (by decide)),(uniqueC h sub rfl (by decide) 36 60 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 11 0 (by decide)),⟨(jointC h 4 0 21 0 (by decide)),(jointC h 4 1 21 0 (by decide))⟩⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 17046683659))) (.fork (leaf 17046790270) (.fork (leaf 10200743955) (leaf 10201751576))))) :=
  ⟨⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 42 0 (by decide)),⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 59 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩⟩,⟨(jointC h 4 1 62 0 (by decide)),⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 13825064979) (.fork (leaf 14362501206) (leaf 16643981331))))) :=
  ⟨⟨⟨(jointC h 8 0 21 0 (by decide)),(jointC h 8 1 21 0 (by decide))⟩,⟨(jointC h 8 0 22 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 0 37 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩,⟨(jointC h 8 0 38 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644202616) (leaf 16912449555)) (.fork (leaf 16912638076) (.fork (leaf 17046683667) (leaf 17046855806)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 10201096216))))) :=
  ⟨⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 0 61 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 8 0 62 0 (by decide)),(jointC h 8 1 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 21 0 (by decide))⟩⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 113259898847256) (.fork (leaf 117657945423896) (leaf 136349643374616)))) (.fork (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) :=
  ⟨⟨⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩,⟨(jointC h 11 0 38 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 61 0 (by decide)),⟨(jointC h 11 0 62 0 (by decide)),(jointC h 16 0 21 0 (by decide))⟩⟩,⟨(jointC h 16 1 21 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080930868) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912449571))))) :=
  ⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 0 42 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩⟩,⟨(jointC h 16 0 59 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912769148) (leaf 17046683683)) (.fork (leaf 17046986878) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 117659287601196))))) :=
  ⟨⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 16 0 62 0 (by decide))⟩,⟨(jointC h 16 1 62 0 (by decide)),⟨(jointC h 21 0 22 0 (by decide)),(jointC h 21 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 21 0 32 0 (by decide)),⟨(jointC h 21 0 32 1 (by decide)),(jointC h 21 0 35 0 (by decide))⟩⟩,⟨(jointC h 21 0 37 0 (by decide)),⟨(jointC h 21 0 38 0 (by decide)),(jointC h 21 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (.fork (leaf 98967723868206) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 117659421818926) (leaf 136351119769646))))) :=
  ⟨⟨⟨(jointC h 21 0 59 0 (by decide)),(jointC h 21 0 61 0 (by decide))⟩,⟨(jointC h 21 0 62 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 12080144436) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (leaf 139650057355316) (.fork (leaf 13422362691) (leaf 13423370312))))) :=
  ⟨⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩,⟨(jointC h 25 0 62 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 17046683715))))) :=
  ⟨⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 42 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩,⟨(jointC h 32 0 61 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 32 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17047249022) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 117661166649416) (leaf 136352864600136)))) (.fork (.fork (leaf 138551887888456) (.fork (leaf 139651399532616) (leaf 113263388508236))) (.fork (leaf 117661435084876) (.fork (leaf 136353133035596) (leaf 138552156323916))))) :=
  ⟨⟨⟨(jointC h 32 1 62 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 61 0 (by decide)),⟨(jointC h 35 0 62 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩,⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139651667968076) (leaf 117661569302606)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 139651802185806)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 139652339056726))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596))))) :=
  ⟨⟨⟨(jointC h 37 0 62 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 38 0 59 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 42 0 59 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 42 0 62 0 (by decide))⟩⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(jointC h 59 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187)))) (.fork (.fork (leaf 2547723) (.fork (leaf 2695179) (leaf 2744331))) (.fork (leaf 2809867) (.fork (leaf 3088395) (leaf 3121163))))) :=
  ⟨⟨⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 26 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩⟩,⟨(endpointC h 4 0 42 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121291) (leaf 3137547)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (leaf 3514507) (.fork (leaf 3678347) (leaf 3743883))) (.fork (leaf 3793035) (.fork (leaf 3940363) (leaf 3940491))))) :=
  ⟨⟨⟨(endpointC h 4 1 61 0 (by decide)),(endpointC h 4 0 62 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 21 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩,⟨(endpointC h 4 1 38 1 (by decide)),⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4169867) (.fork (leaf 4186251) (leaf 2301971)))) (.fork (.fork (leaf 2302099) (.fork (leaf 2433043) (leaf 2433171))) (.fork (leaf 2465811) (.fork (leaf 2465939) (leaf 2482195))))) :=
  ⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 61 1 (by decide)),⟨(endpointC h 4 1 62 1 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 11 0 (by decide)),⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩,⟨(endpointC h 8 0 21 0 (by decide)),⟨(endpointC h 8 1 21 0 (by decide)),(endpointC h 8 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2547731) (leaf 2695315)) (.fork (leaf 2744339) (.fork (leaf 2809875) (leaf 3088403)))) (.fork (.fork (leaf 3088531) (.fork (leaf 3121171) (leaf 3121299))) (.fork (leaf 3137555) (.fork (leaf 3285011) (leaf 3285139))))) :=
  ⟨⟨⟨(endpointC h 8 0 26 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩,⟨(endpointC h 8 0 38 0 (by decide)),⟨(endpointC h 8 0 42 0 (by decide)),(endpointC h 8 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 0 (by decide)),⟨(endpointC h 8 0 61 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩,⟨(endpointC h 8 0 62 0 (by decide)),⟨(endpointC h 8 0 7 1 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350675) (leaf 3514515)) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3858579)))) (.fork (.fork (leaf 3940371) (.fork (leaf 3940499) (leaf 4071443))) (.fork (leaf 4071571) (.fork (leaf 4169875) (leaf 19932577816))))) :=
  ⟨⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 21 1 (by decide))⟩,⟨(endpointC h 8 1 22 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 47 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 0 55 1 (by decide))⟩⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335231000) (leaf 20872101912)) (.fork (leaf 25301286936) (.fork (leaf 25569722392) (leaf 25703940120)))) (.fork (.fork (leaf 26911899672) (.fork (leaf 28790947864) (leaf 30133125144))) (.fork (leaf 30938431512) (.fork (leaf 32280608792) (leaf 33354350616))))) :=
  ⟨⟨⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 26 0 (by decide))⟩,⟨(endpointC h 11 0 59 0 (by decide)),⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 7 1 (by decide)),⟨(endpointC h 11 0 21 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩,⟨(endpointC h 11 0 37 1 (by decide)),⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2465827) (leaf 2482211)))) (.fork (.fork (leaf 2482339) (.fork (leaf 2547747) (leaf 2744355))) (.fork (leaf 2809891) (.fork (leaf 3088419) (leaf 3088547))))) :=
  ⟨⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 22 0 (by decide)),⟨(endpointC h 16 0 26 0 (by decide)),(endpointC h 16 0 38 0 (by decide))⟩⟩,⟨(endpointC h 16 0 42 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121187) (leaf 3121315)) (.fork (leaf 3137571) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (leaf 3350691) (.fork (leaf 3514531) (leaf 3530915))) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3793059))))) :=
  ⟨⟨⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 61 0 (by decide))⟩,⟨(endpointC h 16 0 62 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 11 1 (by decide)),⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4071459))) (.fork (leaf 4071587) (.fork (leaf 4169891) (leaf 4186275)))) (.fork (.fork (leaf 18858999852) (.fork (leaf 19932741676) (leaf 20872265772))) (.fork (leaf 22885531692) (.fork (leaf 23019749420) (leaf 25301450796))))) :=
  ⟨⟨⟨(endpointC h 16 0 47 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 16 1 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 21 0 11 0 (by decide)),⟨(endpointC h 21 0 19 0 (by decide)),(endpointC h 21 0 26 0 (by decide))⟩⟩,⟨(endpointC h 21 0 41 0 (by decide)),⟨(endpointC h 21 0 42 0 (by decide)),(endpointC h 21 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569886252) (leaf 25704103980)) (.fork (leaf 26912063532) (.fork (leaf 27448934444) (leaf 30133289004)))) (.fork (.fork (leaf 30670159916) (.fork (leaf 32280772652) (leaf 33354514476))) (.fork (leaf 34294038572) (.fork (leaf 18859016238) (leaf 19932758062))))) :=
  ⟨⟨⟨(endpointC h 21 0 61 0 (by decide)),(endpointC h 21 0 62 0 (by decide))⟩,⟨(endpointC h 21 0 7 1 (by decide)),⟨(endpointC h 21 0 11 1 (by decide)),(endpointC h 21 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 21 0 35 1 (by decide)),⟨(endpointC h 21 0 47 1 (by decide)),(endpointC h 21 0 55 1 (by decide))⟩⟩,⟨(endpointC h 21 0 62 1 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20872282158) (leaf 23019765806)) (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 25704120366)))) (.fork (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 29327999022))) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862))))) :=
  ⟨⟨⟨(endpointC h 22 0 26 0 (by decide)),(endpointC h 22 0 42 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34159837230) (leaf 19932807220)) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (leaf 30938660916) (.fork (leaf 32280838196) (leaf 33354580020))) (.fork (leaf 2302019) (.fork (leaf 2302147) (leaf 2433091))))) :=
  ⟨⟨⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩,⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 1 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433219) (leaf 2465859)) (.fork (leaf 2482243) (.fork (leaf 2547779) (leaf 2547907)))) (.fork (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2744387))) (.fork (leaf 2793539) (.fork (leaf 2809923) (leaf 3088451))))) :=
  ⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 21 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 26 0 (by decide)),(endpointC h 32 1 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩,⟨(endpointC h 32 0 41 0 (by decide)),⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088579) (leaf 3121219)) (.fork (leaf 3121347) (.fork (leaf 3137603) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3514563))) (.fork (leaf 3530947) (.fork (leaf 3678403) (leaf 3743939))))) :=
  ⟨⟨⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩,⟨(endpointC h 32 1 61 0 (by decide)),⟨(endpointC h 32 0 62 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 21 1 (by decide))⟩⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776707) (leaf 3793091)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (.fork (leaf 4169795) (leaf 4169923))) (.fork (leaf 4186179) (.fork (leaf 4186307) (leaf 19932971080))))) :=
  ⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩,⟨(endpointC h 32 0 62 1 (by decide)),⟨(endpointC h 32 1 62 1 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335624264) (leaf 25301680200)) (.fork (leaf 25570115656) (.fork (leaf 25704333384) (leaf 26912292936)))) (.fork (.fork (leaf 27449163848) (.fork (leaf 32281002056) (leaf 33354743880))) (.fork (leaf 18859262028) (.fork (leaf 19933003852) (leaf 20335657036))))) :=
  ⟨⟨⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩,⟨(endpointC h 35 0 61 0 (by decide)),⟨(endpointC h 35 0 62 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 11 1 (by decide)),⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩,⟨(endpointC h 37 0 11 0 (by decide)),⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20872527948) (leaf 22080487500)) (.fork (leaf 23020011596) (.fork (leaf 25301712972) (leaf 25570148428)))) (.fork (.fork (leaf 25704366156) (.fork (leaf 26912325708) (leaf 27449196620))) (.fork (leaf 29328244812) (.fork (leaf 30133551180) (leaf 30670422092))))) :=
  ⟨⟨⟨(endpointC h 37 0 26 0 (by decide)),(endpointC h 37 0 35 0 (by decide))⟩,⟨(endpointC h 37 0 42 0 (by decide)),⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 62 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩⟩,⟨(endpointC h 37 0 25 1 (by decide)),⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32281034828) (leaf 33354776652)) (.fork (leaf 34294300748) (.fork (leaf 18859278414) (leaf 19933020238)))) (.fork (.fork (leaf 20335673422) (.fork (leaf 20872544334) (leaf 22080503886))) (.fork (leaf 23020027982) (.fork (leaf 25301729358) (leaf 25570164814))))) :=
  ⟨⟨⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 62 1 (by decide)),⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 22 0 (by decide)),⟨(endpointC h 38 0 26 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩,⟨(endpointC h 38 0 42 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 30670438478) (.fork (leaf 32281051214) (leaf 33354793038)))) (.fork (.fork (leaf 34160099406) (.fork (leaf 18859343958) (leaf 19933085782))) (.fork (leaf 20201521238) (.fork (leaf 20738392150) (leaf 25301794902))))) :=
  ⟨⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩,⟨(endpointC h 38 0 35 1 (by decide)),⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 61 1 (by decide)),⟨(endpointC h 42 0 11 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩,⟨(endpointC h 42 0 21 0 (by decide)),⟨(endpointC h 42 0 25 0 (by decide)),(endpointC h 42 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570230358) (leaf 25704448086)) (.fork (leaf 26912407638) (.fork (leaf 27449278550) (leaf 32281116758)))) (.fork (.fork (leaf 33354858582) (.fork (leaf 34160164950) (leaf 34294382678))) (.fork (leaf 18859622520) (.fork (leaf 19933364344) (leaf 20201799800))))) :=
  ⟨⟨⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 62 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 42 0 62 1 (by decide))⟩⟩,⟨(endpointC h 59 0 11 0 (by decide)),⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20336017528) (leaf 20738670712)) (.fork (leaf 20872888440) (.fork (leaf 21543977080) (leaf 22080847992)))) (.fork (.fork (leaf 22483501176) (.fork (leaf 23020372088) (leaf 23959896184))) (.fork (leaf 24094113912) (.fork (leaf 25570508920) (leaf 25704726648))))) :=
  ⟨⟨⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩,⟨(endpointC h 59 0 26 0 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 38 0 (by decide)),⟨(endpointC h 59 0 42 0 (by decide)),(endpointC h 59 0 49 0 (by decide))⟩⟩,⟨(endpointC h 59 0 50 0 (by decide)),⟨(endpointC h 59 0 61 0 (by decide)),(endpointC h 59 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912686200) (leaf 27449557112)) (.fork (leaf 28791734392) (.fork (leaf 28925952120) (leaf 30133911672)))) (.fork (.fork (leaf 30670782584) (.fork (leaf 30939218040) (leaf 32281395320))) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 34294661240))))) :=
  ⟨⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 11 1 (by decide))⟩,⟨(endpointC h 59 0 21 1 (by decide)),⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 35 1 (by decide)),⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩,⟨(endpointC h 59 0 55 1 (by decide)),⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 59 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 20336050300) (.fork (leaf 20872921212) (leaf 22080880764)))) (.fork (.fork (leaf 23020404860) (.fork (leaf 25302106236) (leaf 25570541692))) (.fork (leaf 25704759420) (.fork (leaf 26912718972) (leaf 27449589884))))) :=
  ⟨⟨⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 42 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 61 0 (by decide))⟩⟩,⟨(endpointC h 61 0 62 0 (by decide)),⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27852243068) (leaf 28925984892)) (.fork (leaf 30670815356) (.fork (leaf 31073468540) (leaf 32281428092)))) (.fork (.fork (leaf 33355169916) (.fork (leaf 34294694012) (leaf 18859671678))) (.fork (leaf 19933413502) (.fork (leaf 20201848958) (leaf 20738719870))))) :=
  ⟨⟨⟨(endpointC h 61 0 14 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 55 1 (by decide)),⟨(endpointC h 61 0 62 1 (by decide)),(endpointC h 62 0 11 0 (by decide))⟩⟩,⟨(endpointC h 62 0 19 0 (by decide)),⟨(endpointC h 62 0 21 0 (by decide)),(endpointC h 62 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 25302122622))) (.fork (leaf 25570558078) (.fork (leaf 26912735358) (leaf 27449606270)))) (.fork (.fork (leaf 28791783550) (.fork (leaf 30670831742) (leaf 30939267198))) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 31 0 (by decide)),⟨(endpointC h 62 0 35 0 (by decide)),(endpointC h 62 0 59 0 (by decide))⟩⟩,⟨(endpointC h 62 0 61 0 (by decide)),⟨(endpointC h 62 0 7 1 (by decide)),(endpointC h 62 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 21 1 (by decide)),⟨(endpointC h 62 0 35 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩⟩,⟨(endpointC h 62 0 47 1 (by decide)),⟨(endpointC h 62 0 55 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360486915)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4309255) (leaf 4342023)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40134926082057) (.fork (leaf 653673446876986924340606976004) (leaf 57729259741193))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4243725) (leaf 43433863536647))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 64327134912533) (.fork (leaf 47830836387863) (leaf 30238247673863)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 65426780774423)))) (.fork (.fork (leaf 18143619768341) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (.fork (leaf 85216110829595) (leaf 85218258542619))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 15944730714125) (leaf 703197093815532109814848192524)))) (.fork (.fork (leaf 4292893) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 723006552590849306451524206596) (leaf 4227365))) (.fork (leaf 4309285) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 22542605918217)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 57727112241161) (leaf 57727112224777))) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 732891937394506634678946267144) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58827831877675) (leaf 95115071037453)) (.fork (leaf 742816011366238556284191539212) (.fork (leaf 742816011366238556284191588364) (leaf 742816011366238556284191588388)))) (.fork (.fork (leaf 742816009595297080363077369868) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4309295) (leaf 35737416622125))) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 757673105447744465411428859922)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4325683) (.fork (leaf 4358451) (leaf 64325524299827)))) (.fork (.fork (leaf 64324987412517) (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028))) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 65425170161715) (leaf 30239992635415)))) (.fork (.fork (leaf 65424633258023) (.fork (leaf 65425170161687) (leaf 65424633159703))) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4325687) (leaf 4358455))) (.fork (leaf 4374839) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 33539064487963) (.fork (leaf 32439015923739) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 35738221977645)) (.fork (leaf 68723839311925) (.fork (leaf 68723839311917) (leaf 35738356244535)))) (.fork (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 106107234672701)) (.fork (leaf 106107234672697) (.fork (leaf 106107234672689) (leaf 106107234672673)))) (.fork (.fork (leaf 106111529656383) (.fork (leaf 106107234656313) (leaf 106107234656305))) (.fork (leaf 106107234656289) (.fork (leaf 106111529656381) (leaf 106107234623521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106111529656377) (leaf 106107234557985)) (.fork (leaf 106111529656369) (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 48933972287557) (leaf 4243781)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366)))))) (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 52232641437767)) (.fork (leaf 4260167) (.fork (leaf 110507965620295) (leaf 110506355007497)))) (.fork (.fork (leaf 110506891878409) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4260169) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4342091))) (.fork (leaf 61029271347279) (.fork (leaf 52232238784527) (leaf 827006209981051255051862458382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 827006209390692394298373619726) (leaf 4260175)) (.fork (leaf 831958574674898568059919368208) (.fork (leaf 4260177) (leaf 4292945)))) (.fork (.fork (leaf 4309329) (.fork (leaf 50033618231379) (leaf 63227757764691))) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 48934106603603) (leaf 4243795))))) (.fork (.fork (.fork (leaf 4342099) (leaf 64327135158341)) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 51133264076821)))) (.fork (.fork (leaf 51132995510293) (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852))) (.fork (leaf 841863304062557165278745624596) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)))))) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 65426781003799)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654))))) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 66528440164439)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4391255) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 51133398278171) (.fork (leaf 67626341195803) (leaf 50033349713947))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 68725718605909))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 52232909938767)) (.fork (leaf 69825364451415) (.fork (leaf 69825364418639) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (.fork (leaf 866625127531766708720460480542) (leaf 866625127531766708720460546078))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4342111)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4391267) (.fork (leaf 64328477483107) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031205))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262))) (.fork (leaf 4211047) (.fork (leaf 66527500755017) (leaf 66527500754985)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 59930565173291) (leaf 67627415068771))) (.fork (leaf 61030076801067) (.fork (leaf 67627146567755) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 68726792429613)) (.fork (leaf 901291679355675726399020826668) (.fork (leaf 901291679798411096616602468428) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4309357) (leaf 69826438324303))) (.fork (leaf 69826438324271) (.fork (leaf 61030076637231) (leaf 69826438291503)))))) (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 906244044492249402425136169038) (.fork (leaf 4211055) (leaf 4334095)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 67627952005219))) (.fork (leaf 65428660183123) (.fork (leaf 65428660183091) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 63228563054643)) (.fork (leaf 66528440393843) (.fork (leaf 68727597867123) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 66528440377399)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 65428660084791) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 70926621139061)))) (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))))) (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 137997098901611) (leaf 137997098901595)))) (.fork (.fork (leaf 137997098901563) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 68727732019293) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551))) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (.fork (leaf 4358527) (leaf 70927023841345))) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 74225961426947)))))) (.fork (.fork (.fork (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 84122371432583) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657)))) (.fork (.fork (leaf 970605443289509498214958530568) (.fork (leaf 4424073) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 980510172677204124230803816460))) (.fork (leaf 114912723607693) (.fork (leaf 4440461) (leaf 4489613))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 79724190736521))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 99516071190661) (.fork (leaf 1000319631452557347465475424276) (leaf 1000319630567095617528907464724)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4571541) (.fork (leaf 87421443301511) (leaf 118208171548823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878))) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 119311441272983) (leaf 135804115935383))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4473239)) (.fork (leaf 4522391) (.fork (leaf 84122774184073) (leaf 119307280490633)))) (.fork (.fork (leaf 119309428007049) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 87421711769627) (leaf 120407060602907))) (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 86322065875085)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4522397) (leaf 122606352326811)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 99517413499013) (.fork (leaf 125905692565637) (leaf 1039938548413022026771641434148)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4555173)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 4456871) (leaf 102816082665643)))) (.fork (.fork (leaf 102816082649131) (.fork (leaf 1054795642494563965795006758954) (leaf 1054795642494554958595752017962))) (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 1059748007188411278802929418284))))) (.fork (.fork (.fork (leaf 1059748007188411278803332071468) (leaf 1059748006745675908585750626348)) (.fork (leaf 1059748007188411278803332268076) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 131404458746027))) (.fork (leaf 131403384971407) (.fork (leaf 131404458745999) (leaf 1064700371882249584611597336622)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4407731)) (.fork (leaf 4522419) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (leaf 4440501) (.fork (leaf 106115288719541) (leaf 106115288719513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 138001394393243)) (.fork (leaf 105015911211163) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 106115557187765) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 140200686117051)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 106115691421761)))))) (.fork (.fork (.fork (.fork (leaf 106115691388993) (leaf 106115691323457)) (.fork (leaf 106115691192385) (.fork (leaf 106115557171265) (leaf 106115557105729)))) (.fork (.fork (leaf 106115556974657) (.fork (leaf 106115288670273) (leaf 106115288539201))) (.fork (leaf 106114751668289) (.fork (leaf 1109271653573455062324326301856) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585))) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 112713432342661))) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166712108022117865006071876) (leaf 4440517))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 118210990497927)))) (.fork (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 1124119076801860423673539772486) (leaf 119311441666247))) (.fork (leaf 4407751) (.fork (leaf 4473287) (leaf 4506055))))) (.fork (.fork (.fork (leaf 4587975) (leaf 119310502109321)) (.fork (leaf 128107668906121) (.fork (leaf 128107668906057) (leaf 128106594639945)))) (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800))) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364104) (leaf 132506789224649)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4407755) (leaf 130306960629963))) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130305886822541))))) (.fork (.fork (.fork (leaf 130306960629901) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 123709890896077)))) (.fork (.fork (leaf 132507057660109) (.fork (leaf 4440525) (leaf 4506061))) (.fork (leaf 4538829) (.fork (leaf 131405532717199) (leaf 122609439662223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 123709085573325) (leaf 132505178595533))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 123709085556937))) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741)))))) (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))) (.fork (leaf 135804250415303) (.fork (leaf 122609976533143) (leaf 1163737994057486516208356474966))))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 1163737994057491022557568614486) (leaf 123710025179351)))) (.fork (.fork (leaf 4407767) (.fork (leaf 123709622509769) (leaf 123709622509721))) (.fork (leaf 119311441666201) (.fork (leaf 123709622395033) (leaf 123709622394969)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1168690358493065901385463300184) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 122610379350171) (leaf 121510733439131)))) (.fork (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245001371))) (.fork (leaf 138003407855771) (.fork (leaf 123709890977997) (leaf 139103322218715))))) (.fork (.fork (.fork (leaf 139103053766861) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 123709890863197) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 1178595087880760525202285363292) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4587997)))))) (.fork (.fork (.fork (.fork (leaf 123710025195735) (leaf 123710025195727)) (.fork (leaf 140202833862875) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (.fork (leaf 4587999) (leaf 123710025212121)))) (.fork (.fork (leaf 123709890961617) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188499817268455153417691201632))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))) (.fork (leaf 129207986053219) (.fork (leaf 125909316427875) (leaf 127008828055651))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 130307497681093) (leaf 131407277777123)))))) (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789388489) (leaf 1208304440340565946931072008296))) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4506089) (leaf 4555241)) (.fork (leaf 4588009) (.fork (leaf 131407546245347) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 131407411962027) (leaf 129207851638955))) (.fork (leaf 139104396091627) (.fork (leaf 132507057873101) (leaf 132507057873069))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 132507057627245) (.fork (leaf 139104127393965) (leaf 1218209169728260570747894071404))) (.fork (leaf 4440557) (.fork (leaf 140203907735787) (leaf 132507192090831))))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773255855))) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 132507192107241)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716307) (leaf 134706483716275)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 135805995344083) (leaf 135805995344051))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 133605898215603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 139104664461493)) (.fork (leaf 140204310323415) (.fork (leaf 1242968575382764907675556167798) (leaf 4407799)))) (.fork (.fork (leaf 4497955) (.fork (leaf 140204713140467) (leaf 140204713140459))) (.fork (leaf 140204713140443) (.fork (leaf 140204713140411) (leaf 140204713140347))))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475)))))) (.fork (.fork (.fork (.fork (leaf 140204578398331) (leaf 139105067180253)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4555261) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 4456959) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1253401)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1433647) (.fork (leaf 1466419) (leaf 1482805))) (.fork (leaf 1499191) (.fork (leaf 1515577) (leaf 1548349))))) (.fork (.fork (.fork (leaf 1564735) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1761367) (leaf 1777753))) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))) (.fork (leaf 2089087) (.fork (leaf 95119231787051) (leaf 111611906449451))))) (.fork (.fork (.fork (leaf 138000185909291) (leaf 110512529023021)) (.fork (leaf 138000320127021) (.fork (leaf 138002199175241) (leaf 138002333392971)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 13422911560) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 17046683659))) (.fork (leaf 17046790270) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 13825064979) (.fork (leaf 14362501206) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 16912449555)) (.fork (leaf 16912638076) (.fork (leaf 17046683667) (leaf 17046855806)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 113259898847256) (.fork (leaf 117657945423896) (leaf 136349643374616)))) (.fork (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912449571))))) (.fork (.fork (.fork (leaf 16912769148) (leaf 17046683683)) (.fork (leaf 17046986878) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 117659287601196)))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (.fork (leaf 98967723868206) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 117659421818926) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 12080144436) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (leaf 139650057355316) (.fork (leaf 13422362691) (leaf 13423370312))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 17046683715))))) (.fork (.fork (.fork (leaf 17047249022) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 117661166649416) (leaf 136352864600136)))) (.fork (.fork (leaf 138551887888456) (.fork (leaf 139651399532616) (leaf 113263388508236))) (.fork (leaf 117661435084876) (.fork (leaf 136353133035596) (leaf 138552156323916)))))) (.fork (.fork (.fork (.fork (leaf 139651667968076) (leaf 117661569302606)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 139651802185806)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 139652339056726))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596))))) (.fork (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187)))) (.fork (.fork (leaf 2547723) (.fork (leaf 2695179) (leaf 2744331))) (.fork (leaf 2809867) (.fork (leaf 3088395) (leaf 3121163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3121291) (leaf 3137547)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (leaf 3514507) (.fork (leaf 3678347) (leaf 3743883))) (.fork (leaf 3793035) (.fork (leaf 3940363) (leaf 3940491))))) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4169867) (.fork (leaf 4186251) (leaf 2301971)))) (.fork (.fork (leaf 2302099) (.fork (leaf 2433043) (leaf 2433171))) (.fork (leaf 2465811) (.fork (leaf 2465939) (leaf 2482195)))))) (.fork (.fork (.fork (.fork (leaf 2547731) (leaf 2695315)) (.fork (leaf 2744339) (.fork (leaf 2809875) (leaf 3088403)))) (.fork (.fork (leaf 3088531) (.fork (leaf 3121171) (leaf 3121299))) (.fork (leaf 3137555) (.fork (leaf 3285011) (leaf 3285139))))) (.fork (.fork (.fork (leaf 3350675) (leaf 3514515)) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3858579)))) (.fork (.fork (leaf 3940371) (.fork (leaf 3940499) (leaf 4071443))) (.fork (leaf 4071571) (.fork (leaf 4169875) (leaf 19932577816))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20335231000) (leaf 20872101912)) (.fork (leaf 25301286936) (.fork (leaf 25569722392) (leaf 25703940120)))) (.fork (.fork (leaf 26911899672) (.fork (leaf 28790947864) (leaf 30133125144))) (.fork (leaf 30938431512) (.fork (leaf 32280608792) (leaf 33354350616))))) (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2465827) (leaf 2482211)))) (.fork (.fork (leaf 2482339) (.fork (leaf 2547747) (leaf 2744355))) (.fork (leaf 2809891) (.fork (leaf 3088419) (leaf 3088547)))))) (.fork (.fork (.fork (.fork (leaf 3121187) (leaf 3121315)) (.fork (leaf 3137571) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (leaf 3350691) (.fork (leaf 3514531) (leaf 3530915))) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3793059))))) (.fork (.fork (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4071459))) (.fork (leaf 4071587) (.fork (leaf 4169891) (leaf 4186275)))) (.fork (.fork (leaf 18858999852) (.fork (leaf 19932741676) (leaf 20872265772))) (.fork (leaf 22885531692) (.fork (leaf 23019749420) (leaf 25301450796))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25569886252) (leaf 25704103980)) (.fork (leaf 26912063532) (.fork (leaf 27448934444) (leaf 30133289004)))) (.fork (.fork (leaf 30670159916) (.fork (leaf 32280772652) (leaf 33354514476))) (.fork (leaf 34294038572) (.fork (leaf 18859016238) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 20872282158) (leaf 23019765806)) (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 25704120366)))) (.fork (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 29327999022))) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862)))))) (.fork (.fork (.fork (.fork (leaf 34159837230) (leaf 19932807220)) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (leaf 30938660916) (.fork (leaf 32280838196) (leaf 33354580020))) (.fork (leaf 2302019) (.fork (leaf 2302147) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2465859)) (.fork (leaf 2482243) (.fork (leaf 2547779) (leaf 2547907)))) (.fork (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2744387))) (.fork (leaf 2793539) (.fork (leaf 2809923) (leaf 3088451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3088579) (leaf 3121219)) (.fork (leaf 3121347) (.fork (leaf 3137603) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3514563))) (.fork (leaf 3530947) (.fork (leaf 3678403) (leaf 3743939))))) (.fork (.fork (.fork (leaf 3776707) (leaf 3793091)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (.fork (leaf 4169795) (leaf 4169923))) (.fork (leaf 4186179) (.fork (leaf 4186307) (leaf 19932971080)))))) (.fork (.fork (.fork (.fork (leaf 20335624264) (leaf 25301680200)) (.fork (leaf 25570115656) (.fork (leaf 25704333384) (leaf 26912292936)))) (.fork (.fork (leaf 27449163848) (.fork (leaf 32281002056) (leaf 33354743880))) (.fork (leaf 18859262028) (.fork (leaf 19933003852) (leaf 20335657036))))) (.fork (.fork (.fork (leaf 20872527948) (leaf 22080487500)) (.fork (leaf 23020011596) (.fork (leaf 25301712972) (leaf 25570148428)))) (.fork (.fork (leaf 25704366156) (.fork (leaf 26912325708) (leaf 27449196620))) (.fork (leaf 29328244812) (.fork (leaf 30133551180) (leaf 30670422092)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 32281034828) (leaf 33354776652)) (.fork (leaf 34294300748) (.fork (leaf 18859278414) (leaf 19933020238)))) (.fork (.fork (leaf 20335673422) (.fork (leaf 20872544334) (leaf 22080503886))) (.fork (leaf 23020027982) (.fork (leaf 25301729358) (leaf 25570164814))))) (.fork (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 30670438478) (.fork (leaf 32281051214) (leaf 33354793038)))) (.fork (.fork (leaf 34160099406) (.fork (leaf 18859343958) (leaf 19933085782))) (.fork (leaf 20201521238) (.fork (leaf 20738392150) (leaf 25301794902)))))) (.fork (.fork (.fork (.fork (leaf 25570230358) (leaf 25704448086)) (.fork (leaf 26912407638) (.fork (leaf 27449278550) (leaf 32281116758)))) (.fork (.fork (leaf 33354858582) (.fork (leaf 34160164950) (leaf 34294382678))) (.fork (leaf 18859622520) (.fork (leaf 19933364344) (leaf 20201799800))))) (.fork (.fork (.fork (leaf 20336017528) (leaf 20738670712)) (.fork (leaf 20872888440) (.fork (leaf 21543977080) (leaf 22080847992)))) (.fork (.fork (leaf 22483501176) (.fork (leaf 23020372088) (leaf 23959896184))) (.fork (leaf 24094113912) (.fork (leaf 25570508920) (leaf 25704726648))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912686200) (leaf 27449557112)) (.fork (leaf 28791734392) (.fork (leaf 28925952120) (leaf 30133911672)))) (.fork (.fork (leaf 30670782584) (.fork (leaf 30939218040) (leaf 32281395320))) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 34294661240))))) (.fork (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 20336050300) (.fork (leaf 20872921212) (leaf 22080880764)))) (.fork (.fork (leaf 23020404860) (.fork (leaf 25302106236) (leaf 25570541692))) (.fork (leaf 25704759420) (.fork (leaf 26912718972) (leaf 27449589884)))))) (.fork (.fork (.fork (.fork (leaf 27852243068) (leaf 28925984892)) (.fork (leaf 30670815356) (.fork (leaf 31073468540) (leaf 32281428092)))) (.fork (.fork (leaf 33355169916) (.fork (leaf 34294694012) (leaf 18859671678))) (.fork (leaf 19933413502) (.fork (leaf 20201848958) (leaf 20738719870))))) (.fork (.fork (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 25302122622))) (.fork (leaf 25570558078) (.fork (leaf 26912735358) (leaf 27449606270)))) (.fork (.fork (leaf 28791783550) (.fork (leaf 30670831742) (leaf 30939267198))) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [4021087984585618641893055467520,2795589178279578608743152335584827031729545696354209435652,4040896236944540014442923462666,4476666848432160529054062219371,42512821916204311943080085215842414,147385979004,319035490701483669138864181300555681921,329669314647975301553575518833496035471,32453915510862602248068972507795637,249914985269416724659593102111327424754,24907928122761270771390344061849940,186104251976636276724574870493026586966,186104251976621770942652866670885540185,186107578707761550929876219129938710878,186104251976621770942905088043106734431,43242988661935772078342186262139233,1633491618855266675556297331061085337686370,32886730854116157514563312765433374896712696566117,41657524977320113908159717963498964063937754141033,265862476172014914599720371986606068074,22717160465125501428487556505538926,249914984625695158228618696735200088432,265862476033365626952860601650311074161,43162096766047774152942870219264370,186107578707761550929876219137455067508,145238757749,329669314667782341296265542130132849014,1393966071032167256493725532365818793759096,36997412993723310739679069849522554,2515766200164474882333276344702,319035490701483668991164112528150106496,139865002369,2482854357596726866464963353227261907308930,2482854357028740152465352216615341684691331,2482854356379633716879521322909747768463748,265863855316467392913848121517423464842,79660492936459243168279190776369438369388167270802,45110475893359959425771834543509907,25151445801897602761269621222478230,138793161111,140940972440,200063580217714666819527171200755896731,484807885930895959371387292,320364637528022135548155769993375355294,139867361695,101210296736,265862476152207873676006382408867254689,140939858342,265862476033365630199739766799394673064,763347066254282353421851846729209476131570066833641898,43650142401897039155247632450916779,146314006956,43812540278438790198256112732475821,206045106109547404687704788407438479790,1633483645677465335101701452041166331974063,3030615042274273091762011050416,3387150241382492752300443734449,143085310386,101209379251,319035490701483669729178021450933604788,138791326135,3347527697054309484932488565176,299845186378374751520002489,307103760377703245891211706,206045106198705684769727405580077437371,265862476152228425857607645678338052541,763347066254478399935320489579232241472735602020782526,2357312291659528112222404448706,145240330693,18418567331989838239479334831395276,2183421825604430469342321177874640557281743,249914984625687902164637519580771422675,147384406484,200727544564406592507241439458740343256,4318229862674610502618921439705,25150831705056463090072494893896155,265862476172035466486209758873743004125,763346332961004508107419925497365200614879691760570847,763346334567017546442542152883858875442943944816431588,320364475268745306334792378415365067238,5060933436117250518262030111208,51227305351356479409826245152150093067293464952333329739387374,38944762012251705215302598703190511,265862476152228425414939831104837259760,42350800381901707335984980167823857,231611899231391100276171397112822395291466630396644635630807517476897165939186,2047303554053694736206482910197346624377331,337644682622688420911639707092166513141,329669314529129430709121967186045833718,329669314647975301553125222643238703607,22717160465124173262914249418281464,42918232394773811676058716882440698,265862476112593790500142607371321479675,265862394982955375893460911582316335612,2613538739826554216375616409903186559635965,284473939723086812436538625628543783422,249914984625692740376979467482219418111]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 51473444433277203646211228784590249042745818921283187730777536016816318900942170759667792620745847716667706744377442339943806129018537608511056664540665366686939157451097869310419334463592865695586731059625087685723286283784332253976701216124139842346401134409384406493130573271365200034631898058113062538410742363678346226435560618724216760973580400288904975224429708665147315068074472339172198431682618073153676077087076541249474923816881208876060370927695775782769554005686404330924154512932728472362668542596567104716665341854226867573051938111789329641575644488942482977224989558189662038929931981642260384267975626659109441828996806973837070119103240451556529630266586291605587358098287464949203699919110178935559366640055602917086745544137335230351145389929214057399383386229086714730344974985949417208285384114850789875515780390299914650582814100761958140521287326730634407503854649567061390260533691446713677613938071595881774154198194530789264181903724390036442413425461753943039572942416766072125429028689684159774633701336232326998137638709544307333052909909966618778049350148218958530948407484199275212449780750289238851616700167700717799923446906124957730894700347449062371036298930832231233667614383688740312177346505327067449472915484785727618593666376940902672990849875330772536224540920110621374542528124372533760008834353670800466020238997363535776950243134493074068351936374321165255717721960452892783742687331179488965148943873246626797655229483160513628244548209882993302267822460023859609719920426042029375795061042906245424738542082633170441152111382463756622308283744866493318480034822816935509834651273813974075546156922161745604799466851311007263743604396788775813207215345833995659901314156202753695519781012377251228620945517740605884494406937374356405500767083523429374066697098894912911679053301726117875882710352762818738990128593665585649815217193967831741884874719834098347282093754463645393435656313463016859828453776871705618443346439376574223870375162156764427079010337379756316072173238893963446654697986774401155983656605074455825792801674899202039407950313653345575099222321893929427159514637128373386401393751348728146931825222772421227274577394609493169131680254960588879792191510407563142176334776457280923465752125586136230738284222997934529758048960754893380077507381130498359648990323671450318717787277087941505201785832199069694994332692366789498837601006885992202821016283163245461107908618253972307507780985533131308995910436384709891596515974611957582841525009714561517726473495066168797079447012721312021656165151659890863643373695629647530229402982076023295746898602082837511207487152436144957751578910973037620108042786563167286804953985127580219983558970229732568696499581205427411157546172496394230316287824731190368109568356101095203177751339656949716453614937509421453065588100701919536612510308756364844077659193036697072794572382268841599691923197339583636332452660909456488386492481145850938344914748976285330093576495174099758830387161262063214715425172043344640306198199547334152740717073309128664243486775286910108721229685729065091958880703824839386137798661279762070599666819996541193987585408436256694928016417518100095562414420604604815811535979494086861348795201805724103358679414065871854234)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24831634143438603243582836500224330655864716796877635000743110468957151189653334266390,319035490404374431752070216153469817375,265863855316467392913848121516618158624,265862475864986437616253342092771201570,13651335239689967711051351079860040976549275602004611237379045928895138284556218889235857593078313,329669314529129430119150420398557368876,494487705428296436656476725,138793685565,249914985269416724659593033935431438914,13551210846386346401021533786415025811035597866795894673024098502802929030324440672751951240761930,38483200980067156392031198374890362468435790420780843767737904588116274707590950708997960006248544548187103826507,4697656369637104051761620591578349939741133203312462632780586294335035800933894409875191765184605823913431628,4697647409290769795865938039084348120989737056862795834739974595961619228264326890119421479252560996353970765,38483200975586846454985398484267743191224059741268760886790398306347724175763981205456919241366148975309506482766,4697656369090191217647096095391827668595248984985466788596616119593911090622770387094278187282067146169389647,315254382392007446159240384383121352222507497400473689184586942925600556581712018516087579534164440462044635739984465,10029417158916787571281164329257021894716413613627085460060,3050424501049698372594479272541,40242836246227191659959081829175903,13484461251513817960946689137241321170681939020520827724961116815402869192059159828379123474502246,145237709415,133428187753,460629222451125304910582381,147386045038,122688148079,146312434288,30507200271690417942902501638148725,149533659766,56226991077920275010177,11182284813075556605964545660575170697285347266140484145795,56226414581983599497868,253233592881157643555579135399588795025,284473939604236106184404764054225556118,34888270203713845317000629931152024,196739374185465904240951760203689398941,196739374185455023465907422772567741086,196739374185465904240987789000708428448,249914984615784381850354494976449843875,146311647908,196739374185455022727911539234283033254,148457951911,30507200271690417996945696361288361,329669314529127012709926804134576001706,265862475865002155865607695309296112299,40242836246230734011422724123497134,18056808500282016106073530489307570791526186119718984838607265434417001250482262717946688981963440,1211771905919469780508298183482558587213155336051365532873808122568657949932341630893091263669546569437873,249914984625687903788257317608933135027,225985959915699185482869276271007863479,148459786936,319035490681676628510171989515533554361,18457306069517186746522597059214361813014193217660857232972335735883667449066132821075994373264059,26612502229794678671862617197515453,3228670945582637651057015198399,3070233959825051595825392325312,24502240267035117713557344344019650,148461097667,2989194518925966947684246950778023778194118,265862476112593792714022118791179670215,149534315208,196739374185455023761055319146969141961,265863855316467392914352535669999932106,24016036887874255726649669692134091,2700651024622608480868969384942470551835340,1611688953327396108664205239699588241265357,45516262685145530513867681840501456,2891948832027248034652402881233,329669314667782341296571855074783400658,149531955924,32453905637567794908869738300445397,265862475864986437616289366491743654615,147384472280,150605435611,265862476112593790500142602972738097884,265862476152207871757418897952702206686,11419359164860259581951909072629302826118419171,284473939554725758167943342199974269668,329669314667782341296265610300122206949,249914984595977341221806451364852404966,42837340469862738669863241236419307,43486615319706200879726026239841009,18290432082335865646335488638690492341924660209417878666863254407313763480645758839987041034834679,18423931272080922526485177495326089349087329242065169464984944507802652213507048874363476165268217,138791064315,138791195389,138792375038,138792637183,41944676733798531495709248820712193,41944914447302065171209562179834626,41945152189828673927506035142103811,139863692036,139864740613,139864937222,139865527047,139865985800,139866051337,139866837770,42269195287456958222492404841288459,42269433000960491897992718200410892,42269670743487100654289191162680077,145236661006,145238496015,145239282448,145240068881,145239020306,145236923155,145237578516,145237840661,145238627094,145238889239,145239806744,18056808500282016106073533139578197579389989402285119770150296731458208198138501279828279556576025,43893531317140859200334999466349338,146310337307,146311385884,146310599453,146312172318,146312958751,146313483040,18190307690027072986223219345943167798688855152366275636728955534905889983343552752323124112397089,18190307690027072986223221996213794586552658434932410568271986831947096930999791314204714687009570,44218049870799285927118155486925603,140938351396,140937827109,140938744614,140938810151,42593713841115384949275560861864744,42594189297145527381072347183256361,142012093226,142012289835,142011962157,142012224302,142013141807,142013403952,142014321457,42918707850803954107855503203832626,143086883636,143086949173,143087211318,143087276855,143087604536,43242750948432238402841872903017273,144159052602,144159576891,144160035644,147386569533,147385914174,147387093823,18323806879772129866372908202578764805851524185013566434850645635394778716204842786699559242830656,44542568424457712653901311507501889,148459721538,148458804035,148459918148,148460835653,149531693894,18590805259262243626672285915849958820176862250308148031094025836372556181927422855452429503697735,18590805259262243626672288566120585608040665532874282962637057133413763129583661417334020078310216,150605566793,18724304449007300506821974772485555827339531282955438829215715936861444914788712889828864634131274,41945350216704183943947613135672139,42918905877679464124297081197400908,43243424431337890851080237217977165,42513475589652959781402306807206734,42513198258443458378993460449383247,10385257331520041161886863639712592,168822341306323534442644873271630107473,164834657259547664938235198895631110994,164842770223450787612399675505003074387,41946301012693421259463800241984340,164842932482730034972550205919299048277,44785739406633699313910045381366614,167500740130489753981093447098648433495,44786095939414070378605580794205016,45110614493072497105388736814781273,20771099043283620086169228716381018,20771099043283620086169229522375515,20771118853951321331077884498940764,170156843362579415745898321648043168605,170161305522405198498319906632558711646,170157735818314955804325291916330931039,170156843362579415745898348038470374240,59180650076475635110753,254147717016847275271279574402281541174647992162767761159212491012789208640637029405168482,2248360270018182584582919164771,14485705174601744569494524941201723275988778215131758578054497857540238794574435991446977514050404,13551210846386346401021531467279950543664288148873500728542661362091044248246055804907249906226021,22718210241905592385379408646771558,127415899689469539210789157226795339580435032228970446444551259251338452591918352893318149778119856999,36672854840491327065958419338990440,13484461251513817960946689137241340919147058470289938911887051905116546905828632694603677392442217,30507200270481491925094298313003882,3070244848864453459865458381675,3327718239459457803828832244588,4040897443361007893925282976621,4040897439819106924385876054894,4040897443361007893925283369839,4734189810298395324043813131120,4654922961124831598195174478705,4654951976229946064833425904498,4654951976229964090227051664243,4654951976229964090230274462580,3763492480381300689683561190261,4318229862674610502622679536502,4318162162238362223233834029943,4318229862674610502622680060792,4040897443360881786538109965177,4040897443361007893924746105722,4040858754192879256252285457275,3466384448821147227396076671868,3783299521305050712456902415229,5051104882929962842485103203198,4575714142308998702820923478911,4575714142308998702819847902080,4258801487528998338447463879553,280485769175771769356346497237945357186,2990996125904086208419263091587,2990996125904086208418188563332,279156378920707606418404036146239771525,4892646137688395506226247963526,22717160450618391376939224295740295,3070233958939589854893708088200,3070233959825033570431766565769,3070233959825051595828613550986,3070166259093691435659924542347,3387146613719590219267166638988,3387146614605033934805225116557,3387146614605051960198850876302,3387117599499919468166973690767,3387146614605051960202072101776,2773092081736095763897082188689,2773092081736095763897082581906,264533085590115235525574396691014423443,2773092081736095763896545317780,3050424501049698372590720652181,3050356800613450093205633242006,2614616409171798506208734876567,3070233959825051595828614075288,3050424500459348512439416787865,3466384448821147227393929188250,3387146614605051960202073674651,3624840776211147409582807520157,3605031317730906067128516219806,3605016810178294777413279028127,3307908780684068547398021354400,3307889435804919377075756274593,304412197529351250052039954364388152226,304412197529348832200400725106038739875,4258801487528998338447463093156,4258801485462944976797293810597,3208861485626584720714412200870,300424026853304950734035560866265568167,3882421773158037992859834127272,4971874301531059630702224675753,4575714140242945341170752361386,4575694797429831507103957062571,4714380351523042100809141457836,2654235326722504952678078092205,283144549279841255679351079270186554286,4872836678913042282991576290223,4833217761362263787724288037808,219339008541363719832000028015075627953,22717160450618391629160596516934578,4674761433972263605541853205427,301753417108369113671978021957971153844,301753417108369114557421737496029631413,5031297842006212819711761978294,4258801487528998338446389351351,2990938095398691344568707126200,2990996125904086208419262305209,283144549279838837827711850011837141946,32453915531416555043027916178330555,25151356602514042871755056643511228,25151445760794124894372229282468797,24501794601365354023634349066752958,34725991123470780792301148217676735,329669314529122175530890774536009552832,22717160465125501428487556505998273,41216391921714895130815393932153794,24016036887874255870778056203441091,33103031856013376667035917302731716,24016036887874255690620872673104837,22717160465124173298943046436787142,265865153450103148359149781719745827783,265863855356081473728528659517924709320,265862232723699100337762574941049852873,27747237664542397488160250478138314,186104251986515618374639465939916264395,32453885830527166342785339377587148,99641439108593858181950352691270949505376135584016666511021005,227307561735371812938698388196188394446,32129357338286624995003155664180175,44708762010129341844762164497751008353996573012875447388975949052119759312200236064929595370368780413694887957380304183235541,32291636424574613711617968346076118,110464706572401196736075277412281132209519370865226640317210923675708910215059943893964094135656256471,2528950978319404950360574803428241474992495569458236876714885830425696674081883544131914387514026330514562363121477509461170895459292,186107578301717215092612227212362650589,1221353543926292782081726249414979082965652575416226783,284475319233955035121999835361145394144,199398154735203475227950520508493468642,27586176753566502289896292148351973,1365027924599411942807367939304759144180458467222623207,346269247844384348061864395164870611944,249914984625687902164655582358061945833,249914984625687902164655577962431288299,22717497184816186673604562641916910,249914984625687902164637563563921871856,18290432082335865646335488638690500572460700847720234750567683452730312323523596619488643720418290,25151356598886822672937838188794868,249914984625692740377231704237939528693,2482843722555667435134981601133584575632374,25151356629110853625134667516384247,27747534802792970719015794819929081,33103031893493618976058963810030587,34888270207340622775844516380742653,225985959985051634747715404950281524223]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 28318076970238518532146620457500382492841606064083665226848060334377956239887719166180933009150691617454886689745525906244691550308459285467005638088582170319619818907861480432934117673649434976728084165342081936991890260553961443471134448978429026092570301912108608064700366572736646226175053899599929914231921813309082692131327271840312560391348556355710101089338193684942578519694652544812840096937794517182057829729436355543111860247766143367668744690218672668010018522821057327852822734529395673806731774985059905961696449212378413057913100630130005605604921427815354061147207698298696496672092742614753037767530386483482062842930764257778957685730894130655284334120901927916643887068834636509782339834690486487130543387778569313535039058045215917923992272473598564760681863475497793605926750258911056924339091350453888733173574873666189697492741401741575931572767710008880408932333286957638996400660542499285953413276570009197965538170949538250120332411083012618569610629442939109135891519131387152273550633837644747174829256554352379858273575087709941754239152255428974682876766957230689768444545008841442888436120998476637000634598472823097112794806744950362791685013225541085836450445795534254355915807660744274077928242334509007284142136351472845924771991616722232575829084406941956908350220731410060373635052507978162953070052676303889039587189764869711332947125751265292738892108052840157727701670470923455200875888164163800161758950809613884324375939476272307875364080631303431314031896361913888948219649190631289242325653288374725756445058825706391458484794418876477238952346862731407710487847259030570603542518002564760229642547501975897539303232975073825509068478691409386285264704180150090586296038082096141758246052878927896535689458233485877401040184400827027471409495048359203304061943186082069919245425512799992786139508320715801982553907468717001731506516376863689433929518386631946644715865478399501268428580553089619024531761938149987931495364236525090417246581005380902322891412643328508408951520128787461413255075584614775325395155303556663124592094308932113045781123483393775564452037772547396171422784557676927614736359405290426710692009722043418516513919969499012180633646077156994910822343365517114106832166458588164888537032574889827661050082950119638458417639125944867190236670630441882191759737394837715431523721742510357111644308501949066687128513842811762952086953120901065739820726935585690290433681525712214982909139347895445506958715123013385026331590382852847020995747402474374291973032581415260916543240405900202932776487290110230660948811767663904881885471348983686384165132519982025822141329910151374813763171239682296056659507472342880456664923445996295281250102499078494685284548054083710902717496634796995546495970682568577550582765014759551380288773864263613666346378797387462041690190565157774212747427881316545203562610105398825951964815058525251136740044938916907817013071916275544290386580458993156626842368311621962077731622782101808830636006704382243066986193167983973581904176102513763800648574434171760369370764455985775935830996532151234102538643279489827210149923195412802007260896331705761395520350724577988289371693997761972389260389382468157565753542189359444564338867854802381083408287872014723623459056664122841744184516395800117684012302564376420883994554491134079346884123927323271876001409620789255056551910039174856859513189484171704923976456613374325128964275878860656605355010936825485839239336092213161680234349527167480130569591708626095556433747198165826971369560163664934027893954595463141597344501343637707142757726238897356934613069592263419774912096031865300213154748203964300076041141260170965768230480199955392124741441742327276649146355516375197947041922140098342948941125027191942771678580071126776651008363711083782081918672680648612633851173073566233097485538023286488089744915533921040015757226497436777455547789142393872577947514029573439100315226483526153269701886461494534171059218645058110331372535220201820403931775196916027269789344609770107664613232088997755951774474025295122136307877026120415318657202198753830934662308816600759048927609857386161695683130611704066491552018698807092513717397607730459553900914462281677495321576069858534384244561097634983535837542)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [346274035325044440280446625911520171009,102823138306,1350341463655755662325290627798517894878212,350240833855658953094910741431879299845851526065132549,16876708003264511321536722106848264,41216391921714895419078755432961033,38483127576910260108136324329901359266642698864124446751959822039629948945341209252212960804814854535181167498250,329669314647975300667699521503689708555,13630809339458528983141885960885262,2047303554053635294534777208304060339491855,249914984625692740376979467474434692112,41378651200962255659681161739211796,55639722121949175288854,11062220533387461840918957862669698410008024093,25151356602513600131865297724052511,2024941090464647268606805794228027796793275238236338130167300669369233851706569397939225498659,471342678669130975854173126450820858784991299512947127220377484185426857137190,16815698448429446380224534760488753492738020397,15659525655501925509137795014300721,16815698448429446380224534760488786478623724599,914752118261376951810047260848472094676030,35569628373830396744768,291386395800548196677456962,16815709340128836188242438539630306167149925446,2941483366530176263968804377672,18057513317216626197406292157131578458965165057840148128329121558335143064984852533944519527765065,24016036887874255870778056202523722,308311653630198815061906507,38133366589275865827159812097119308,15553698692562199610692035794286540476127323270137993950750886139079400951161022670276710051091533,299849172892720500253856847,947457776992273698936703288209753755620432,22717170371062339221214503979193425,1886422644073902214740551487416190081841775387467054465124043118813135923322662501918754477139,573443287266939672346187763702077615451111629218041353934615687614213303709078389793977956367190502937687,37484250253795317373366051679605849,33103031893493619390405524838421594,4697647409290769795868425383774648665602632500852003459676005065751305387731437187993389765966234479764182110,32291804823107943934244923040175199,7224068506856297568,34238985495089327314007140776121441,2901971894088160322928842379449422042993765,19311102254584505178803559641224295,573443287266939672345823513284784628601773579080286275453436945395690434835077207208453966580932948792425,32535520577498810541148374779827307,30507200415553623602797892219966572,36835133924361464179372770690438253,11182446442734372146473777401552246012957926108352424973422,2700651024622628278235387434921247276274799,1383075042015561131592570458058532675392625,175755920610967310222256269048404811150533945988214,24016036887874255834744861137048699,167497332467755364138630339294851765373,41216391921714747845126165756548222,142242000547817781380734565951855662208,271180037271510610083430685961946895489,42919242638477612669863699335615618,1666422758629777717423559353067977240448216800951133350055339950282862742948222137650947560580,2814859608156400076282218479946889380861062,1611696933888469919870675388316972138894471,19148843016445345784024781799429258,1861978212357888381705330139155277543909157766743063230116409433420883347725502461444553708684,7672371099083567741851553449635536957056750737,149091008780065036875210723805539438836380535886997,249914984625695158228834904699270042774,249914984625695158228618696741105702039,264537061606031335744268153004509729946,24989077518643758166356126262236315,249914985784407034999734634040780395678,41216391921714895509150751201825951,2073829953896674934677248490749852872658510479684320600182568040153739002900889478887627035809,13551210846386346401021531467279950543061612819495070117636558051824860426664520843382558009332908,250573433167239139264613915062540801197,315253781110046607233121400653369645515988422442937527795989977729576467685521695771262075842045511115125912437789873,307093723763662277548086450,354244615838900884223001227105633670324,44218188543055342641822948623291573,39025891684520515013292452289844407,346269247864191388985578384743951602873,871577492225659059372849992892,1372183341814456750093430631529903983891646,24502240267034084713908012895900864,40242836246230734011422724123432129,34076755928820761651832582408606920,22717170368644487329783666496935114,173312599015423074005854962707262525715994589910627116841059013738182166905062641359245927864190737404199240452759146987705078991,4460508412449091100293974130459481088507090129,304685908126103184938046674,20121873694116767672762243749450964,1125538959511328207067961755052677900444691254637368534,39674790119581311752153971198858455,42595516395466813569618258127754456,19311102275136391848334428920026329,206039913505679739674562059976401786076,18056808502271491228810656633105047042753405639702135738526812927993749822543305498361852678640863,573443287266939672346187763702077615451100109882523957802764488560110443957952266488928413610212952904928,38483200975586846454965011213450000494910256746483570784443293057800160222347098706386213413441816388731297862881,22717170368644487545956448610817250,44715231907040337171686,55635704398676391728362,2052663662457508831772698555000228262548718,90618811164142594123140239003945604213225138951408,249914984595977341221752364186441913585,24502240263407307255064125371782386,29202639150946493653151624183026166805799664064536009193738573012237406672516333180148,1372183341652504502948060159136631748957432,24989077542822864908519854834488569,16815698448433340652427142258928121605387293946,10055589420908261550680237389067703068106458740817757941164536021806980788748498156784900234611428683611116797,25151445801897602743217835827500286,249914984625695158228618694541545575679,164838389539899928650383821837029545218,1959755939221943713846215518699208307376477829062107155903238921523105738637011473051681297667,199400832379793295355993326545542649092,21743495796511498496151558281073925,329669314529122173022097551713954698503,22717170344465528053488332883367177,1898644859931909131258383435350063443149732189890758082830448001006245997557033216661030180107,13250837669459968420684731650426078533670100944416516106226421816817006867475821480395024286356749,25151445801897602761269624443704590,18423931274070397649222300988920338678114285801306984048865283473309060072391827652985562790892816,265862476033328148629048984453708780818,18056808502271612667854836021558279346984602515592241528065422628639658924117815665929416794969364,4697647409290769795863948746138705355918326861738900599451044260659979742511791849999119581241483946711586070,276205051635937542540080353197347368788331669221286125822754087109824150834348542992622777236257709463655486951005661141913834777,18290432082335865646335488638690500570853762803461244475025721360389149721001393625705850885117211,25151445760794124894372229282567452,4040896234435188279295571399966,573443287266939672346673430925134931142373883886912025310026660783234252331339780705891743241592451372322,338973910638282798364162168546458572067,3763624253738522689211404784932,218009618266481635195227166917913646373,319035490681676628510117937523912086822,4318229862674610502588584596776,348278099692785807195385091746758464811,380176407275923842260080016913644009504578146004178223,249914984625692740377231669061352166708,30992779767755925355850484384503094,319035490404372015228848794768568751415,30830530399283615123786943664919864,30992789678531418158304720286848313,30992789678531418158289324976575802,30992779767755925229732102632084796,25151356629110853625134667515794749,319035490404372015081094682800634729790,3211666669366701461346791100682493295813825858,30830530399284353119650688324736323,21410109356661403869458653424321074478851331400,4549820300882783025811615125787954563738867020,249914984625687902164601508378623776077,30830530399283615249887734573733198,2482857681396932593296603055000183994848591,329669314647975300667645469512068240720,84329412660926163709920738320237876938936762272334703943188316383527353721386328865699632017137659015199216637266,329669314647975300668005766278350902611,319035490562834385624435375843436402004,1007351462552895854012103554240956049134933,10294117756460713343496183876982152760506218951640668449649745764299284173261860644575614893635044769616368987,41378651200962255317374604710221149,30992789678529794556580458625996126,353595011656118440685056017081438377312,2613538739826831527033527029336060072039778,26612502210451127562158214848222564,329669314529118549048597859022709200229,1393956766030548562753812837987842129663335,2613538739664294948008883855871606810219880,36835133924361464071286379633546601,329669314529129430118718006656287380842,319035490701483669138738078311966053739,30992789678529794718725444279932268,319035490404374433523083748017005663597,25151356598886822673028008880936302,319035490701483668991037994142371157359,329669314647975301553089130066223830385,24989166718027760831789250001376627,329669314529127012267511177946068424052,30992789678530975436446945351800183,249914984625687904230690914217901069689,24502240317810002155390567042979194,319035490404374433523065733618496181627,18423931274070397649222300988852938812450745479482185433361460704338193837911853092897049287333246,258732558926418998664631679,36672854840491326993900825301063040,249914984625687904230690887827205690753,24988770503469386293985801596605827,284475318926945905379225527187504764293,32453905607342287965035601620112775,319035490681676628510171963126449182089,38483127576910260108136324329901359266643471873236399447987567409604930789278359515755802865783590213138810148234,249914985269416724216655034175983752589,24907452666731128339593557740459406,39665940691315771930624098034642157550904332012798641313236274041866981285223166419976785081696499020479106484860451063076245,5546276057922817645541352936854,337644682622688422830533511101596702103,2047303559327061804782838057940074217772441,319035490701483669729015869874115712410,2486083434921872941568616043931,2177966009133472012568690941952080027850140,329669314667782341296247527723570304413,2177945404801146180400909287307710673982878,265865153628366514163547994210773144993,265865153628345960063431576791345010082,265865153628366514163547994210236143013,38483164279608990613820825440315690482907178531104474887709709046233424955685129918157827185910418882090615969190,16876708003264511321536723452794281,265863855375867962913309200399693518250,573443287266939672345398524817314044164537052691075728903302166133496222853822391773280561464329242154411,18290432084325340769072612132284741670951616768659693250743593372820171339530537618609127660459437,38944762012252738395109109116442031,5422347146567456176,3387146614605033941402294883762,2613538738690739287034784303171655326242228,319035490701483669138720059515410060725,319035490701483669138720050719317038518,51427706713274267800726022219641850431952791118801475602159042,11182105223754361406396682600711476199920410011361402820036,4516266421989107334582192281031,319035490404372015081022607610384225737,13484461251513817960946689137241321172489768849221408003633363930035744233363084280774211681129930,249914984625687902164601490783215588811,138853896472375913243142744434746027210923201467852,22717170368644487167647482841929169,170160738060645488230043681693063648722,24989077512599129068274180000224724,319035490404372015081094592636654720469,2853011780385303424781479387309118018885078,1197407569992621785689112292567490223501408153194993112,25151356598886822673008211764942297,2896559281827520084878133753036496224458202,249914984615784381850354494976449353179,2613538739664294940754886144268470842299868,329669314667796849734248540360750405085,249914984595977341221752381781044893150,249914984595977341221752381781044401631,319035490701483668991164022366317581792,32453885830529675334184139907143137,22717170371062339221214503979587042,26287082449741694780468896410506723,38483127576909986267894838790719582445836814693652220099939849987195400755365191539341548795191370734111893755366,348265037206910264174255390358392608232,45434875596309772439126405235709417,38483127576909986334644433663369454149642024849189269821030202020139684725479971198359223179514186272653116446186,27747505066844585657968791237891563,33716436967277532048349652489843805661458137126806501596541510408999260559970382469169545026419671442639470943073524536317421,249914984625687903935543013434178901486,249914984625687903935524950656888378864,249914984625687903787969060852287149554,22717170371062338806867940534883827,249914984625695158228834867315873715701,3050435390384248141810139534838,24989127060424436323730850799293943,4697656369090191217654060502669487335276700761991009264421234070472132216465162992160986751551213151814424056,5278682721249705440292372747769,42920034939440992859838513854649851,42920074558357953270465827325449725,3774540646489700454881276798432494819502846387959027299866612064163326,284473939723092858836524129850534270463]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4066535144198628909933990485670631925786401948571888665557558088110964839147056970585948079628713095134090566800784580187477085609023719418687773544159670968119797836215191903701160604690557812011679959451991606804446085606920258664310446537224340819434767733803546655571219145122778928618658489191362647756271460924467495546488226189482937697290775140791208951086439309218205220834649078072312509953475129788029261632550925140524620550048964384453225738440476187643730282968895506391919932022728298298501307254797744559831582456118849012468292334366111935395733331226930483813292202915095122135612826587544475432815997863186645652318225141201418761326264296830024281995405511014423696236309447333897544386138633072716379570291228017783725834901532072627039409193183696530834805316079666064643668709452096343109722367110955391389719208647907184041764876716920591794092734961392998387176968043699994847235349731422323165639006170515055203234356762750576364931413592849356167468796751092353838581524041640348590397291813456496841130412960514271036727298740379032544045060656758879807766662703164014870044249747961358171188082988625054705333938147239417027871069566708148978770046321158934052703057610124547007292434665797994141009330291426300924092013472650833660726358636665713293146871202897848582263568526429195121879444231101193768809849754272011037880987122152954070062648493669910070527488916194582333129550710407785950626617461389840477490773667219628320510161757442103491277572718734769039061664302673866970897432728857349396143249081832516674898840966236608244777925179799720865520727288245810817235455911439799684832903434220483364279425712168903350035063211285445253375442594444346963390448878720019528282654483208894893320925904631045272080456004833252235755562823296292717588899645292764881523538643477584881552278555237235432746007371995772113043043934507355373400541600289143820294674614511184118051736314519872346267357938861226929101146140602656707989676137915837659766782840842874784085221533196575348110324540357049455002503665120549837565425578762668898217241248130784809924421295130858594131010674814450147823549500178185096882774316602094171267109339049085484640664689423188115381082820145606610574501507739488290456226774505063061236340128185069029956740224644157579965005149816263103689721677219377748337382933125412533643480180608370911339468006642983410186606602638541835684763014991560085340603854247995590462107452182312946368951211449274257410968953840902628832224656620673616087383468655867473745382104064049599542831946949994053859827630646161403344572800703545519574937397607794288746595004588487843668896473676910470345693687374240236588253907222001616974971756726149277003386072052839527452289412579773572751659144584721410071978128459015031373004770480762526774761488566302379639102198538861409300158766815697722279596217818417959860726969400776859941822653578280635847541243172636570331164538181763782443076595316548593362091857240145890472448117777695587276287543707502030524175515219980901779533271781104746477605083401129427070060728795010775106819253853831070767752112384135217292477087672736329007454544643974842573922674873216405121407566181909663270162192871494769274313839507093219213647628906898672587387154793770568312858291408496219741241362922959738432846508490331824710988610407067679680918486126744928956852582306094331939907387277593137498689610507296993863620880461117590708215902944430838707299863690986802011617248163086869407854311764219350484375010683633405444447717511513316451875524114396858215454163088504487230627593916302800146053984687336022104791664599930713931636747129741728709282830494352889308690485337578483524607162885649475899097826475924156818795431155613929604900174085723191757666335927302493135143464948345218665735631729936189329218839433034227204417151850925371167862558509156559661817866865941766175124114482)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [41378651200962255659681165497800192,343611360027678467343618696126251767298,329669314667782341886543375465671300614,65541695830359047186256052684945838018943903593056607410425349960979413660137480620112705471708671385345569854985,249914984595977343287841787620322186762,329669314647975300667699495114605336076,1484780446829679601756445540321133046689602387547559438,186107578707761549158988788058116888079,41216391921714895509161746318104080,75534425694088974854976009696280207530863030258053995974923798,227307561735379066641226090343280842263,38944762012252443229196128323900952,319035490701483668991164094934085015065,2486083438168499898541497849379,4697647409290769795868425869441871722918323763106672477472938710556312189434336348888789202400575311034455588,30830530399283615249887734573471269,319035490404374432932787937660447495718,319035490562834385624363287459046364712,329669314647975300667645414528165353001,249914984625687903935542982650268784173,11062487347334487942603347811156493484757685806,329669314647975300667645451911560697393,30992789678531418158304713575732786,2613538739826712694463818701054898636592691,11240942318883865087808718783999434051238172216,249914984625687904230979148992098375226,1393964741804171464322084065687488697931323,249914984615789220062408188304436205122,22717497184816186835749546953446979,329669314667782341296247565106965648964,22717170368644487167638685943502405,33103031866892675971851859368384071,33103031876568657501454156169385544,9220415156319699807291500817525933952020227031990799570507,1372185341660628062476650007973855837492815,33103031893494947573991031412364881,65541145390691209569105495266314422979312575185148887484346821486585325499683105440737011805344124745017666836051,3070244843846939071816460441265,31023891237408114657138619720673215780776920476147389994912147146367629439896216147636,5458375943586420405,6791441433288087222,231768171378406876374314384196800563293104964826722421763664811009540646009923397101295292,2337505251030745734092671030973,359067793765890657222760126,2357312286936585098231711635135,1654200542771770800905948665439447087776075783629769301467311019195375031674605271640261007040,23690844888787910139488159622338243,304412197618497440433306697062836147908,304412197618497440138158791883483322053,21743495796512383939867094728939206,283144549685900096117675172342810351303,219339008541363719832000028019639031496,283144549685900095822527267163457525449,2990941723799463673539741554378,4258822046794509613990517610187,30507200268063640285858442892842700,3783298311493228867758369248973,3050424501787514074752730404558,3070244848864453459868679608015,8609095002748158350020817580578683129457546961,3050435390384248141813898155730,26287082449741694780468879767475923,32454242386275208689749951162652372,32454242386275208689749951699654357,22717160465125501464516353524504278,32454083905771664273469045863880407,22717170344465823363538493326464728,5120204632899912386988392814297,5278660957928441062175480714970,5120262671966055852052971722459,5239046876671308893378708739804,1393956762541558138892681223561248317904605,5189555874714732338171133433566,5467009204911340248280034842335,33103031893494947573977835125315296,3387150244481545789673023674081,11196324431125622924521182830088797048871327458,1366738823943741556228116276555574526023395,33103031893494947519934639596869348,70000401277702596721946748498788771417372025051030438712721608886696017395840155640873072988174948069,250569294733582621066003219586406782694,70000401277702596722006034048478385149215561997914065589602831197367519913206048086175048924991592169,249914984625687904230690887829621610218,319035490681676629395561635465757988587,24989077518644348462157684579407596,30507200271690417942865117437499117,33103121008252814646752820758976238,329669314647975300667681480716095854319,20446867691710175046520196179039984,20121338891929652748654646628914929,20121338889511505961515810343229170,111664076936203241040031828792402253555,329669314647975301553089167449619175157,70000401277702596721850405861488530781803839439828580188212960850552658566680664604780849265564456694,4697647409290769808092631688320261529032800772546565390377735118138690208508842264673362785956528384624826103,936568737681099577862738404155463601231608,149091008780065037605456717042326952270141921433339,10293795231850707883781710426669396020002012036436051401115356060051240335829280011777363027329343424905615100,21156323121999886963605342127351382533690685115470805514559937646005573626831941263696235343168117559370364322475817715635966,169715026445990281060386553163042418704350061890814888214445096436867923483400959186699948321211797039443970337755132382231061958626277594880,30173973597059358188611355136437926259120867484062078954364479217106858815118937429761,28109887899069521050759426860437937420813310217569180713034428531759273012088403400450,30902474431644006590206153351496745849111770048706631274833908870758947922070890616579,24831634143438603243582834892673249265854248676668695270921995090324872030804614059780,27745637481777196849962027752908527625817858935246904552799713704933228458612426807045,24826798475877689233681513030194950,27422946905149826026989548906583815,2654235326575021078678824130312,8544970859094555263909515086921980280783831351424902021208799736437608710256239635040704131503881,30507200268063640538101803468363530,149835219618495411374780322929588170902841202221520035300481948417133909477105596713150483561521354507,1350325512351730377104769811773660542015244,4697647409290769804017564664086247168719596005125903007328360940689093448930251278315263371059025449811711757,153389502046267805751885629096446501461476688201740371364112444178709603730017805920166834534053582606,4842033775795382315750011967119402008498756608991892572160670226840570815370663091525309872270845817101996174856031835919,56245038603079082110803134756218856797307037154313600128620304,24016036961624486269438030772442897,204716770519978008416957636468594579251,249914984615789220062390173905926756148,27747505066844438047974205570651958,2613538737392645261733671389052576612751159,319035490404370806155329021205692815160,265862232476071193796244296718256445242,196739374185509425570602017444075935581,2858440342732628243109852648782449954887518,24826887625700455607336920120661855,231611899231391100276171465962337563580866662081676472632111790346067730339686,5239266913862054833789530642279,4734152332860045432391905285992,249914984595977343287787700441911695209,170160738040838447601477592896631084906,22717170333585490824861846442579819,24826798475878131955539282059433836,2228561686556358406466906232688,319035490404372015081274842191508805489,249914984625695158228618694536175851383,303082807343625028236126541080311371640,233349987663865694049933177,249914984595977343287823773221812705146,249914984625695158228312445363469064062,249914984595977341221788436966342924159,319035490562834384591183489746873620352,6147539274270289076303084725022447258566776553619806250722828157720450,4697651889600706862038676437508939320168852246713903547111771033488074834256533253847978754055103892819548038,265865153390661472520638568408759670663,1393964737909532839924257533670864813692812,421299992171542176174531537471414346112429689809432756958130476963,6277823161832750842986310568186898348964108099847860918198,210378477620762464870602685,127330109584904620078833381853689213074899909407729894886491136474379162054094624036001735,127330109584904620079224320830033710763395316186487339991598712512052542083677466490345442,1393956765138023514661403426117170436118499,27389054975895275803613383764904386712956027310521482247616692104160450550,198948116244005897492763604706519492403336937445022989667156992782510602827098648165750783]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 413450038676556413918186754330432291910621510294418710877195437135342274176972287616769176595200406409649273291693717571007809675571500636930021748994099934636615488235247328322386475042915647192534669646898305665795731620748529910130859794598699199497826194194396356263060019351302455882662801772680056596507583467144436777964350968678373542834137169815314747335215485414043847978871869929412454170194371403542954374266570465150648320701490052120821909837923924070124180125142143428917657668296516696360087258417946312142877358216293713755193866538736666020410881693915249026876998651148587052262961215398879172566559711414095058388533668175482305394759465952027377059674558907228591824209648529482257337957917403858537307972931357219153554815046295954521759452963880290810163716809388864884876455740222576743485768486958618170173496310661366851736032789700291286989764184442568075785736589027232460599549125374498270536141153912567142734528157834642003470774631207345142632600713038428267548021842079209258440664253184691786469331379197042365858453181627244774139547301411351650507100540305607677943512503194700314753461419196829905165276763952491307356159818405175053718097997186213212842550978889366531488685962933868791674092905595963201173295399108634563240654869749703771013843747717642571856512737524975690144770432676665461447930661978796122749580117784074396814727148197640112524506168397276778835661431411637983323188162163381520349478569516124196138491021149525689222217187917740077621517200072808475213690210338711529285449334098053822318784270301400688270639665710399433840679824255332967912484049293230703063989509207032683122520877147218171987451592180337521737712250189940828791382436067443550608819647860062895239929116603865453289474102583541349330519395810818207080680515944105436281103864901628527932365429910434554294374385365612398040922952241231332741199555308824061645285539951148435592152110542161973986397978511241447288458769393261664569253691992957003096869486558264381998696643591245357658708163759397555554249925435099002301545789058857290867655153163551994461662122240943550642816212859943456519810266705586927096390512026732378345086948411991213622298855726843028493699257780643925310356355586546716713480872510492356908249314805958365522784714720005378467628301435385580513085206950600717986675668996420791795782223074863396555501891270548385048142892368234754971334990863049993247544793316669926117997138413942120399190236486048489588414814192630189234545500606201672943239805486956427329089435507873709046585966826354677690810054859229575218081846596442221386877518905013294221061845582751066705682780052429950398961544131673826960542588798661261359201427289153335313107239783399653986292529816601882977491797015166461107704784168457804431080807735742199460224715199814462864549663012150129163170897238883216503010491664970532545217551568018183944977988245156850087318115447284449250288138092556787898087740359917043763127045707737117391187854413513721370084556057519144965508791853611512065901249802369534983385522579373990357972915382383144681915871668126203579674216467534828981516024598792394529389680358559370626564088307176249029662342293613462289960653664820298915038999373011468870474521113998983606672049959605889765188105450789464315595119044599848914674250903606823207822685939486025493835554150001440102141049959659570141524284739453291865864190966701279377229838774528317752441126361019454601718617934853725904606977372388711517199561001911428309043723585350870042040487418)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25151445760794124876340239392348180,30507200270481491618842926581979158,137393643676784763721817863394925528185974651918359,265865153390682024259572017104729675862,3070233960267755421604531345495,329669314529122173022133543128115189848,32453885800301659398955601280637017,421297581372109035452750818854424090787868489334276822305210767454,27747594227541633876099684167784543,206035613357534316240340324753200584802,348268039597815355338288729511734614115,36835223056044292726752563427383396,2177964679743216948405753035524183924676709,30507200268063639979613668232632424,4697651889600706862038676073317826575115644402842001585412658255582338886561772910694032432822047345435842714,421298987663577119953930006240301619485903216461435078718122236072,70000434664725731078318669670188472386635027281880130211072387279863563595321903496425630447803308263,303081509101033622452874475175386781929,169715026445990281060386553163192762145785606662265045477255620860158970766356653102262601368026060522710154641896425339131250816690835429730,41216391921714895419089750548453793,41216391921713271979514879836821922,18056808500282016106073531262316682744222213865088959820451202584680544092543231453624646624614819,22718210291474945911071304816269733,2582558974853520185801545882915241452440442472221937010875088014673187657254627368849962312051697316235383543300541127081,24016036964042337908667289121855914,315253781110048850805852768910551935112336989094907467792456841879954473239604455933156917689035878693867096466004395,319035490681676628510117919927699511725,1484780446829679601757256995183365101936276541247855025,1312287666388173724640473214044360005786039,186107578301714797240432559398437689784,348931598722219786935161185063677270458,3114405128404368110328124311275138914223735757562986994109,329669314667782341887047811617607129534,27422996422751397442200544871553471,40242836246231619887547615263857089,2613538738690739279781081811531288454109634,1666101565543359799050339008962269406140867,348265037206904216298512341443082000837,319035490701483669138719960555337030086,2613538737392575932254439693493984985881031,225985959915699185630443360807448385993,38483127576909986234511886744194254313646941625816812894446688307147217983416662606069518550261927742198576683499,25151356629111296328960446655404524,25151386339672239178087044234385901,11419032459888238973065877773869210896688355836,20121853883445081660884707739834878,340167535071534218478160199543229927394589605763138571822909306668392943852031]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 51556344501931732834242699728722384008828474014991385852991260119198055035595134345419895240337285184649650088648537314388982854489570106602508617859684939813572194126280275920557948242382281530012544955568142552779183489128565918311795473973472733165911649755457176875700310036401276885023737180121848552534717889334152971833608978134223681571301321597325437214253721777265661002306525439996330673208870556094982445522834708828071377126798440782160586282907633942166025406437655633588743926524573515573358332730128008084425613067232901518082004274132527963713797872168163550549298627697325413414634355421396707066724639132995170433329475859365068631044307070771758129623991365519240282967903554693556314841749784047811561674192613283441641456330807284638175128129194319585154044017747192571790002255997513500511005024745741395021296533451471721950206589466836882099937221374165152021328363015259638540922658614743404007650139338063178644999238675684665476383882544570323203695164396472684444284162709896638104855593705517715034900857173792269376616686409436940817247989344564035080328124587911363242417150117793816142461901516306623663002850916097130789982609763410618457208669408570072783540116126623823365803452768570778780034621046383070068875955904154251572430656301201221957871600695320077088644244345496591842668527813006770833688812048816084177763165446784906511738714485529309772427273873857943755834526637523982936177305629638900323215076259513121408903431444365422045337504008747461702412872024235145487446122918440756153566367114746001995753766655219118047180271483531788820567305128015472939154545490230178264398573188694524157811254981368952803017435174822991625950694588335272527220637368079500153274918514063503612508416562713472213566750301737940219748892313012037688798904803529121092855737571949787801215120699207401292146205443606244754973937924488799939669162925458166633095975922823244730301835137042076065829112689536664207331762583971403025456789091486425032999896845835713182840147286361959935417397740666700352484526288229455599059965653495394021808497395981970063165026153229654619725984934917746890266698006382254988734269883323229647458038102535843906718297798507524668393698923999846676189972450573115281957359327454694533645281695690421362871532552661120456481797999278062107974998025823529859847201948731825859760572901720912649215892936547391704246207981739758522281734356225490740396522137936989899880344631925651096716918856440294788801086410079229150891452834547003416819497685694899901304037137662452899892819192942076200508433383037876828504105479798758932433321283004021927362981868296429433995935455988650366954131314701884013209819946195071130004312282027187402158862225529571138200978060183204345175081255307223571762874454275580060409599149879816068842029798344751891194789387556940950309353801140332685914493239787941622518480037287117038513359193221740493993388092103780548307390089065398441918311969220544191883630704488664233957192230036440260)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [30507200270481491925092099288766982,319035490701483669729178021463818508916,319035490681676628362598036925857143484,319035490681695972651577497678982945469,573443287266939673341987829568896506930097066133528762382773009800763530783270983506289805199334610934475,249914984625692740376979467476850612940,24989127060425174265551393219451598,356243407532905944832218536410596055760,33103031893494947555978831926139601,142237781400592817451453629440527669970,370974035341885103848902482160359399138206370945602157895341444733057519472598785126958996532393393981352528326097987134437202645,34888270207340622757777332991269591,168832402253072904805204450328117484250,168828507178714165331621670819485948636,168832401401367738744595938026693499614,18323806881264281752700247703897339444305849518110777506618872000210410324810273238396552780192480,131516994798437686508160614969220549092425650454751002345795134687256407457928614132479789829273950950,3030625928657181679599436798695,329669314667782341296265579513528195816,24989166674506431271601809581021929,32129525736819955217630110358280938,329669314529122173022133580511510534891,4040897444689551778397968145134,329669314529127012709926773347981990640,37484991065431369030385,203097549935486369484918596014082732337706421746748785487303791920124739704343286687792130164068086557670870088951052008270437114,30992789678531418158304714381040379,16226957768730665740421124818311934,1393956765705851745727219790804140143614719,339710811823014592576068367,170161792894512194073850083318678821649,2504635087292190342452736448408576963517210,3451281306940023733720345876705076875214202491028703410461933296163616,421298987663577119588420612745358571913306270676645495385505930018,28272896466452674647451138277899598874509569053723547623152461722725128996,21410109354665290196385644562788493758166407974,41468604950067456088871,5568291554007325356590739234188207612843155366059837564585249714252487171030303951628665140471277557339475969321424395050,22123733193708083909095818141340807042410355500,181237622382752303759157644861475349256246252739374,2613538739745424584005638087542856827476783,2047303553810266206885390698086045566376754,2700651024622568841395251049110788097121078,11770763109538004475428670007440092314862506571931815779128,343615741612568160409747186292697930554,2814902813908429049165974065099229397883708,2700734102589339135555670796904127312370494,3026389329664206050110263401067237979561461371716661383164478132400953151576854093279320254242813981328463554639405620032,24792181388609175962503277781542813528567491557102890050883404860628608217717588732144189528915207789566785216382025464912707,30992779767755925229732102632577860,319035490404372014933574755810274188102,149555026402185488368925382456721808199,249914984625690322525538420797535427401,22123733193708083948725622517677690322920348491,11770763109538093678408134901956680582491259438317898832717,1197407569992621795658484658882890735245172730359192399,38782482925963864054533617403927377,315253781110046607233121376208439331337395744915079066049198954881719525868318322704362478745679513076502969163291474,26612502229795121375705987180403540,21410109347354536070978325847127778061958191959,2783027041501647588781717527385,1484780446829679601757256995183364806788371361895029598,573443287266939672345398524816409418534783552225724923554297276377253691608411247553621029681397120899935,1005820050748408631878374614772009533527290992633584480,1484780446829679601757256995183364806788371361895029602,42919242638477612525739710871673699,93547390278526605701942403742290073570357656558440,249914984615784379488919034367623601001,93547390294870793949479441731888302373175064927091,2700651025596312709157697193990332924566440,11630811636812560885136169039848902976511149416360096207906934173111853870896387593781289463982801104562435450839028879003225587802282969,231612009659340879662639403167663627667105300879262151090418305090845050936285,9391000169906849103537776790037695996617403723321957920589188587624869844458873838763652998833102104263929281397665595718629606961466401599516679167]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11306139392271343002866777449146648198086691632360625752174802198813416672138178484784809125879047352715980612098143999879634744629128575995904188961625632269803405473062306976837463134832111213585536024149292370513717141897635034276402630212169079759943753857444717057425916611250801712509266579352989428354403128804902747151166499657947493817249758923448049508131848657130276341282960305864312647955062373129278947443285020854499188543849732591204172498406269512360186327328773418843385072815282518602505067213412838334729836042214942919133103676754578709611196301606954645171123802476878021792274756248602785694205340285579936960471483729075937744115480378100585477166609839726565153408660398650317347656674210417248232565839191331497648711954604890667185232586415762660383449283687981547449540151870773461252171938825249868570793838861421179618682748752561369507998584274271796667262375572733637638205741393187572174946106136269749216186910173059412449823624455862536735604755926780413013847171849362628809101020333978748870054045068461399566850939864911592084753511598001771096965839999269107798197534322440703005833524701218497952367480677395270619303950059294617658191575128285528163630774315288146614500574489461850073677011092379941174387784919435493598642455159080712599730745306302839991475517153455630262711777907558665069556009062488093197876148680043277895960224649224434908922160173334514221179158282447710114259215785476090576098344414829493751342356816874718170227379994367533530574861290014923563632531204023535842193952054732258224155069817983970710479684025464387040551647848479599139018888040722573637051717484916976774433986855049010204173397495802737086509275154682636195453366542165799572595190041767433919766245883058684495302383345935298163243152562148274063167707158576815781792933264335104667632444882657709819481370952697420231737074025081366252500205346087753459243681599712009080094094127729383109571031549910760295538115299414082834865666651032566787839282575300362594223913264526565188139058091303297305486631686364643248539670741708635013046137802435439243758938339058672817832871949127170018570305776733324662949000943736804412827808088137271317217338229829433600581250204035089728374058580714683770105007758872854431226864472538195689095927848612155911658001140117160451917605936950362344527098517395549725882891950018216878816028597185287219075310007413793201888968861033787449989020624149951391760726378424969250741204858706194391117290034879323927217203283026678433097242299097111166766771049259065084044660178196106310712521727757453272831579327814545051683692028666630589722011349491852474642271611197247216818530189332564168521495686940708008454918626551297067521100651566667840871949616348151168122620656606520074093451698095922808426744381833504137077768564440534552328494003976069645432117269865624217887326764788074260356560059948048479745632689653216016204190955991271099243918492365471206527586939965606952061074194237009271704140871945199148526470234052196852894566731110372560614464916672485335658774164124919961377972204)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [41524357303599976497597615148957275618375276689352174940636963431879285770,337644682622688424011053025839210470420,17127557218026371704379616072120854021246799457363921064939236653981487080002702429495473790395894256097166993070318355772648997492202670,1633469684808157361949505861260407424294069,34888270207342689117425546511817910,2582558974853501806453730313899535002315945942344327749533059192716561443872718024986574638761157742446678916402161753279,541404747607975161201562491379022442872830799835996540228992081089,8438462911337139104350621743029444,140308948730072037002277814862814036142053781154725237881869594873202149635549209480097002685031730758529317584144919624539368526941318651114,1647139110906779449662231083090919881045377283274511182980664840074984423495085101015869468809962189676102183735799581222159935184134,1393946128717146126189298849859162123640076,9220331347969808665880938136466068565113133586733982817554,137392216129595721284181546252435550618222141807892,630234084208261217852481515141169851300419390217046093071393128643297787567814838813646542144720066132292647396670352854826997018791648493433768020224875821,102681909316315936959922920500564367241991992778035,120219928964286771978367138493159763477863183293751,305742967216069981009046641445880339797,1484780446829679601757256995183364806788371361895030103,24016036961629357074582212615380312,2582558974853501806453730313928063950015523312666609047717910335320435659877433297321912113449647780252336966550555827555,304679708957119553554816356,21410109347354536061097774089895320538705173862,319035490701483668991110051738556570986,30507200270481492141302264798879084,21410109354665290047818331705689817092440399214,12456890096379552432722763608403793535372746518044846234994,113280025618960607486754689541027785982082300353907,573444380992454982622936527665890515183546669058282947385514038385786052289532096501893839939258655710580,252669346916207447677862174857574103308412626362863727214814387557742948600895173051030935,21156323121999886798468958731698699878527166977358528055520536926295936391616350915119670831309886829326002122212631447182769,6471005961257903504885140188888244834839316478357075344770587595939251,816266688042947115357960181873596937081089866044527090672331660727,1111044642584366263090275788623250256801550254702346378979251704996941042995162545562264457804764099648962,173312681677688533486149879510020413779135930175624412335600851994360070286833440718288495415855738717524786164292092163392642512,319035490562834384738505135189000166865,17082129798435065552375427724255670559501752501327158064742664840463635372923697859466698114728690033367517791870229758028148414827994618,2047303554053635275189897590708799024700923,2122805354303767918124485549794426140676372108474831527195815667648910644697509222735016992255]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3563397977974135656088051835566143032957130834874606626784998449490145045024267207586653509861020985041719645470979072074656346085776522085177164975202244867042329014684783896436686365226899285729053581346645574446137419608703592066131595899324882190893721231725612945522067884409451500362486853242842099171105007848021255745855357541607884417820498798124070201866124185343316381733547297480445476834490387776927314114453379165686390731258626458531633635328104430445142899919486036899583556504084713818160695118260075483224282408293143003247452536963453303427012871130535178367485579330667735716243626614896035434932833114543136951852249162926632023258773637338090035717110391121966113554185054789833675292605630336667041663535530688585858887026624925821594403405494615082408209964313722349848988475779038645406616415343702167096088636163946195741857070658895377261737158694969873245227553501479164799762482115471813574568895477574171519338055411382655513227747735090774263490295637680080403147056654908326732625054092751738856333684900953775863167013291992152575893380946970758842815526329770893664195288260922156830032001277931682870776765031686678924861516177442466187089303267719881231546259295339697022288842814475078660381630433895877186042156161124992625381403801621332619266562228246860213589803324273138660449363078528909747783422305032415663172472521058611555612706839271206620346283619444946263541837006013334661579010248999063751704031365479339667719684853890627050027672087263398051983246984096530508925413134583084129050640974382456949831642015538124386708279790901474088162803380360713330467875548495172932709109058804844880661405337256215718283751238870783299355102515581877324308754393380091830359513642049519407235481740115056082237489248599115423616139614828505517739619493053120404328114740757228378583269184342435379923335972941291760613468163734934932075420085434853428832197519704038856516645261859040586500140112450890096304861464202614968931109957227673704175136998439168571119986408536725671908362001767493465861439843275965202199162558778929104202567463709873351119500135662201659781217427691074162224589832284623480693907431706097184222860701955098515446891334753962197136406249235557599435556011460938926176079224158855517168750541400428290759605615962239849051979566818457797936441621070226308813877871838559475803330617220292732623242991715582682252310483647171434787730586477876324049224844670945384588756099013879984042484995646875514909839314925892870430620256587543834899451534824580139124882284753714421267817252253925338308636067613040807771308355169534036744519019932941570673818787557695163828429856606902429337189423189334542088765979860470255103316292036921892470802799881941242245846322663168980781270080463287919013406847796111524165449320988754173035857360045960338935545892157339571178053264007705316655910185578373584980189976390293030683303635997380153835129936)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1168690358751347282832233963109,21410109336719981967671081901564902648315518567,315253781110046607233121376211921868898379310628153801791675840972002623639366534786733276352643974574744720495451752,37322139552742917549580387076152945,375980947594694902639861364,2052716168505033313294209350565311702736506,249914984595977342845408116244563598982,11419359164859772804112958951801825687864614536,11061866597186348804903249578104034056120409737,119852055196291169413986457765953988949612462972555,12163321473408214241435393970950727790233341159134997782159,18423931274070397649222300988920338678717206362894469746120327911892401761483217964455722469564049,315254382392007446159373891721507759323549494514426277934963918082048786085637554623292977960616026254315320290844306,249914984625687902164655582360477867667,4697647409290769795867430615885023327989398920792042600321973989999911058706438401617069573276980112829980308,11419353720341901900725604656254818910617411221,34888270207340622757810321024589462,18423931273075751176402727704205133838574874096987891012082491363525160437123610235953974071533208,2706095543466948670022284798423234041781917,187009080116350180652982264941940700183051056196682500045327929939703715517469769204178626,3396987261920872585078033718980,250569781907624051077404154154091355847,42919559551131064414573976260714184,2613538739826712684790936008189644123414217,21410109354666588320103371698221703328027844299,1393964075891831944042163947390046699200204,249914984625687902164637537175642808013,30507200268063640285865039963528910,4040908328268771496990140014287,38782482925963864054634773283184336,2047303559327061805991763877603084588523217,329669314667782341738987463671104937683,1372183342301303929406657378052232181751509,24989127060425174139433011466870487,2765985240045132896560959587817046922895064,21156343299522049837334588502036545100111287057058573023644446434010729168206000556652652376584246000289718540585241911238362,13551210846386346401021533786415025811035524295035119355685163447721241572479888961129757113065180,367552312547666952112007041578740227805,28272936917894421420493948532127146067210066249595611197695414916227571425,42269690500955571663360742675095277,231612120087274197574506909005412016993326492030873807801289668679821929750258,25151445801897602743224432897269492,22534662528838888832996866654830550818795912305037566228875739196490868887488605683390907370936145124948599481733678928040914463326740232,2786652447637359558745369990259042115455677606505162537004080540378650268485263123,55636695267561569361685,3733778287938067680007212080922,24502210573399579331113700734213916,24501764877506079422625064637538078,164840823181459523290534249397860671263,421299992171542176905371678918988672499165081032674865070089052039,2582558974853501806453730313948437792316429157094233489377215871455961516493685663104953198601577170028242384008968773600,249914984615784379488919034367623602145,1043087263073065828113844050407921930611739756244091514725838052496588350161993280181276811236,254543569650618676449660708518741502441286340841294328133824411588748055731077782435804279140717972427727446834087506727271505905,1897364678503555893464807105206858851691758455696185210569602759461056045563289587,170161792617184606921102466876963495924,449677236320525039801368647284821824317716988140109331477626532580486956368358798266623003420502136591126948177484086562014505280852799200518173258146666644714358415359]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 10764468208971058142397714344454193859252252296844689844914741062725941609527067639958518700200312677584938217928688844863753747998031362051539354544395625043809480757722045115280149640878478545033465569893451715147162317914312116110334663373587419348131866773282388742997748460185050327335218684528693806219309622717694153341722885237408309720328878732804171029591607957709231449533310226712193816115665280025359204050514182727349770894903394416432761962720489811578473164261347918237414091500004850749540760757877196926371708925213278060431262886741021257548477093383828496192817497821347184417004643260573261169812308831519666234128897395037043494888454233086366702312042998420971147392350039982935247167294859153720384701791184220232947797282736459143215096022595793307690792105278736263360474414764193131348178751125170217348451871774725115778569893287674464366657693848846049864964521000116051341438804655431205278052840399567892851775746056240242803589603966879878382443557338367693837231623333932961638413732386237171101655455564159597493653887681133810128267825448496854241600966830410715246703668272084873149971217887535244256011710998584503548255786523827965778264338550681479684574315238338470147072782323908532950784287338662950329536569325049844226295607370222469768402892825737227524218174770878498419390184987554563531313400103753035325835974426096691764591158729609032916270416361219602818256348302918916594715998172192113323516003073448184991810762227554833681939269027594183832218776911579574676306775489196469050167713115995424125740422567629462815099734443778623057989707026539511213513391409844725060706716480818307680163501664553009388799833070662800454555818877846968234070787785152283841334971933009726818396806961388950715414937083417103523358388848954647177832138964838547177964881159152018261402331727067758943003786019056044942418878559317160034412177474800642924579877270028131717413785390681145238081353898697507189989867322358899210089110744082434161749216049773339224679047426346723256827621691207461820095948371960536169709987535908820058515591425558960131710397428927035228557502768507723733064057762685867004979479867918903450892517618883943278520093759794358749941813472204901483433525558935239579768332041318002061846022557956779756894124347233389640011981061950765592282822343120035376931039290037934464855878081023390673453647094872597683499979683181055227848202419413113267726153138236317035593919458022784723550071953280557233028114519918463540288209924495088941592390934419542315045420322731708580281301359817212324781754763454621283501254078218562353639872377406912982388661200263867312896357087219538868394163422524102225658094122929653179392380463509663661820432310872117367641920446854506731267035044748902517228434799710835852879203121886485553243048275262742111008199597413804192940811014675575724768774199119457651198112498085567025339193646895062707209311342479486081723618470345837677494616604974010650256571421278504685588972704153154131445451386583532152406492912520907282196203764)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [335792636713133739873335706464687937884135167865441743696215154980887663242891144092143382585364731548430389163757196007900192864,40323965899154221920425076372152534,13630809339458529109255876914553049,581529036347038422503891247,484810984821808139386069296,250573108014764669828422560478555906354,3026389329664206050110263401067237979561461371716661383167771351153510080727652711691174598474395411219535906956646654261,239228019924553676006618118476408817220076602857436078728635845434359792801210240615326006,4697647409290769804017564299828400184771355165765867621466619644481323739069550787058080071457873599181988151,319035490681676626886732383849368527162,1959755939221943713846215626558743642259978461367537917108641938664729306570998520634480795969,147921375234310275940954368100898265040668375982832706649634780586328223034358336735566991333230387522,299846811313327224967078213,33103121026386701940972257842307399,2990996126347006224572701942093,83492643150,30830530399281401352353120112779601,178639515694525161982266772749835807543062874748391703506588918099177574616114934250051717934502231779782605444719770642724579278379731657045,164834413870684410684268088925835534681,1350324848062409468033477879998450888614234,343615741612568149783125404800753410397,1393956765705792322189991210515708987777374,24989166674506431271601809581187423,1568460177171815787977549467101376294105667460831453536,80356661854012323722166707313450254021765564016462808264221043,24989077542823602724222016844243316,1350320194060533480874716630277623693648246,6848247753448507630765492119472470280082367437836254605234226351645053,73504686317899175469825050695097400853222651173052678802041053868583583184538295826023526197884350045667518325122,459602863023831538589231806894046552661796988298932788463564013003547952030083,41982057718388155565736335744054349566631217597856986828646687001295691424740498781774830524937069518377543551846617310568842,267787759967636201095299427116138935015152182516463883859639852984149794202001,124973020369624443687148068021263827734839710458261,151991143157753269569140726630010158901152432533677789693530903497714075672987,43833805914762177356189,209004190202940380823196353708180110006325925910828431311544361376,209003788051641425025703764106371691581550237823576638971256611236,1393956765705792306467905023469344393011623,5350289552529531304,37635699905995768013225,29202639150946493653151624183026166808723157982814772057530133540541939570322786754987,16054320654106162903828200069484930309133990534027221966039441827641368364224926409916289852645804,247185191707110262281104221277699491938667408607981633321169155730765447382952526339383725,7063966806840012286771105485233333423582390656615651495130644424696245,24988770509514605687869306175791547,2582562669242631361608201525939220023838953049984141279118464370355765977125393048179171065986906094524582221871220629953,95991095520702838247734414007788178035690008370802707883708504275249673407689618704572867,25151356629111296328960445850100164,2750661649166863763774439928379870476590069760985034201330649978728619833746456730213594092894914986323418917530526818682480537739775]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4280886536216309520948416174467022806530275216345961558645642985511021221412030697046246604081338704790122471729920660608297923864732619844632881472812479278362729519722207847496810404513342577095803203298290224246946615198667827795134005793222327023020428110328901091551233006215855836798661143522249925133889903693203536537753196451315294705026008168193915322633723318820738122849385607346495248172081053096363731764200389105865149927088360070531868354122794175070396705735379813109501525054568669652786440737092234091459935721260058791969520631654900827572515815984267374402536502864309933233671210643158935841269970091649774949325638647320587671874165714244959677900379984897279976412209234683683822422247402714455806416487067017842498218768258895957291491811636315708774090922260393536301637999173806135075850064792637865986887727557353476254964334252701465253987428258107360439633596343105022470929357144311495632308804474562915176057745262246565207234308716164246626468115567419260227143921837086370028296324005261624519112269492632163578521899531315907091727365312106149234826625833807970436188965537687992398948305720514135799119494508125144818689203339209099410418462514565108258909153163232600779308596637713327024134923759989653578219629949525992467252288790473654959265946297183995188142275317126626672174947047445199377879705546533634685787633015756751716282027733599864439600342528280206722505610683208273043603847018504941373721499565294589475674985904188481280443426896312195749885744287129889180114217412112565113145599030744161991550581330034161683769196429516642718932343960788009691359549583114078277130347498088401656675819449957223967198855899850078337759477261324344184090154346362314349668021108311548949798748162672014122878828231135322985110462278308099850728135602723722234590216101156227766219671685962592107185442178933996471628920577703177380901772502785578652193480292167567227938775639789434490338442854796395696127773630904859303053860749584665875430472906449454637186769640267077416720158107195843404751986706165727390499462079992241353917894273939785904208447999342806955445770626418639459337213263437852587880065459178425502460192690054791253552049955425566608247658837874219947088270715597987504829355448561889500630795229633300472356530192111557428133663006020075984595742852318965593401599473533051190084208805099117574181188420725139444698744866294224970482242619460246546757134700597389358840028193269113079930491406684932991449349603356584639122443284423325131746655755097450494793111186670921569933255954575896030524162568557023451788384305431122808065891011997247422120357738254579783596248302334049484750904907500778431422694351956248553574257657846874111907593363490252383474846222295621668378912418872051752496418187313832682535588271814362943184988520621230014823728669204056366224080696926374673259984264233876212551858912720283818268288890366662647674636794804622076777614829817819122994605249185397017082385144819796807893142780)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [59179893337573386658730,119644150905356908133247520117889442731,38483127576909986234511886744922910780038408034932907497773508722670687716827607661745302694768233771363234587565,1674895592798907661554846994074008955604034018417828998278266503543852832290258082275854670261427108707222778564934967813544867898290,304684876171174607630836660,307103760197579040463299515,329669314529129430119150407204417840060,370210768400553645697980061567666889665,25151445801897160039411855414993862,35569376273393449837513,373555047669622945851860222816623304046009183432728557936474956748,1393956765137845223484548152893492963976141,167500090439659413074824845244649186255,25152099430611567965185486810194897,22717170368645815765566354157216722,23192292244223195757911975666590705919085583832481577071384278470257446186645639504852,8624598587172925018123890644057487951827301019810450349502524931948892076621982665285043278385987233415439317,329669314529122175530854745738453722070,2047303559327061808411386692493797354415063,5062059176377820120,6899527824344982489,5602491131662279642,1257893369531417499053366289371,2236792832185581268640166956040505167327492872794134851517920389461846329710313050520230044636,1168735094615077829624494924766,527040316041055768454845990328423229481944515173093836798503899510082633659896171647204393583309417390709519094490079,30507200268063639943558482934146016,5239262077568480564914126169057,30507200268063640538060022025593826,319035490701483669138720033123104465891,30507200268063640484058607939986404,2990996126346934166977589486565,35369076889253153545754080959993381383953502417448367858821704900525962360633064882240285503363605579300915253908015392334822,35369076889253153545754080959993381383953502417450177552049140376727625421896492856327262022994624035855237092137534612415463,24792181388609175962503277781542813528567491557102890050883404860628608217717588732144189528915207788357121527004449787192296,24792181388609175962503277781542813528567491557102890050883404858820729325212265354376085220850185900196107259418005374870505,35369076889253153545754080959993381383952773872149620943290691059659645297706917364019966839437159558495550905762421657412586,35369076889253153545754080959993381383953502417450177551927804160675538053098200816530121803744980432018771309059689358140395,319035490404365969123614758008416904172,27586176747521873191834133874254829,1393964077190104229082156479276282286646254,2582558974853501806453730313899535002315945942344327709075037838513654982668125545296910855897073908361375832609017406447,265863855375888514652242649095663526896,4697647409290769816240775593673029071001210215361146655147298514129781854502534044270018423891908482851939313,1393946130583751796792359822475602574320626,1393956765705752692385614873632428477785075,250575704163212074376734539846481191924,573443287266939672347098463853152261717455922948247387734615787159309727766426126370817707206140049761269,573444380992454982623786682454771403232019135985230623098294996201328912063145436739948222132193887527926,1125538959511682100729559531060725472170180367499797495,9809162813379557760933311277007058603003220997884286084088,30587131580520514047534686786397177,95279608928768499514743651500415327979524230935966868535427793797559720033166482815585527773106286380616122473980939728020505277737795167226,380176407275923841592788612216203480451954149431550971,1436860731144786825977555520103561075094091675292148732,45284916423569958965930478779340746965113082390819671068338209790379626793291025257482606300553126722116917066325893950481405,50618045895439317836798,49437454274721906533375]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 22347629196634742104691138523686222837831127571486556468144115828670437693563040037125992333891464093328903158119409346232280236804750374701071028953840156879680468312522738805987749963998573722866172990534654645476823153532700166704713032085065481805272767811183653254322949752736366808090655749923519406314821022381757505597309137935295338551586470319989037103275285859937810871030758085645989648217448214375202144572770456578865219197335862662738485322802278748908985463821871003993251258729269154076017066477334115115488639143487575450654352759359049019661753295930974829190748281189017007121900101337818138809975705553227915117527401140693381908638865051047515884371982958662248503651245023824423049190653853898687732404087521292007652487060276034831112016831402001507760706037090766776187301350577986512648545857270681548282551062825387764116243746517324624203265799024301123899351393806037606086042686374009433843765429428627016178845879392404742568738314894582655002257977177064790031176219017726821489941402924614510338792141567639417927311835510529050477066038806781612671254415640251230086026085301179300582852446979687237689718167769222661010114670013534306713026963025209900183781132021340148162930760296297453713056850615005817608576196482696401214630723367755581349834513098097558396106676590153924916362038023474197363533594476019014616650723427397708897855896503588334167312869429077235695134375715903433752315844882605270269794001514482624385086234626116667884109345165659370339747713268856857747772677942640973358488442363113613796145457110148435207361878368156881616121313081959650928244265840749916252233975764399396544554754751368135063942321553325913577101430547011178789641803603897515787210320590688562221076514532022061054049627611853824747143797685382403063603607688463009856211216182141321624867243426234006847922709631790131001920348059896821546600862667335575025872807380927712440288055342598564845636356237003932725039340730029182262329305610063753954221352070481271889286336107577524827267893105918818285651702066526139559025018253459244467708996890645809454636151771380403465255260440835331902778347148899821437090530300183799431216589052245592738747424380523750831293522154370058406869055716603617611013770120491702749685650002737794666595122435842056920186402331513015944168394250030032553897175829666476853540221850075004707235794116729522034578968261672993872131373946953404928972991904810273275432214527878994243352748519422528035933218377089500492161841403871293455509400025457327981585276303415148550752714233221108424636886256145519022635079644369799736433841478892348683107525623514888636476302263874151236434172532442145959508337950965725188267642888367649857244905623989511455193669470957428629084486579461208132232426680645954588314063596392814110209257203053546226896366863858762291111473065085403274938381962532324483845424731533206365007588312201639517787227743230814110633894492026053421397953462731481316173087444964155292717694409193498250180161816305214096166940485027716184924466502315823300)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [639558359078122089521193984,32454083908189515948727101232260097,137394892518515881436713809943936214862324409967618,1197407569992621796988929599237979603446725781605590019,225985959915699185630443360814964581381,1137532036595070416543007508836570857786498855696999431,30830530399282434370021247847932936,315253781110046609693845244156586075909653181069535291346534098262758853261952357904495379338751510224181786499458059,24097998596086336277165312290071567,1851276983629407728684591921689012855743504,2069001871613459167548862754852994719327250,329669314529093158359488726065778828307,30992789678528761538912330890847253,2783189040365074744137563284504,34888101785839177720065506010407961,329669314529125799799592387015102440477,35374939041075038335547145779291166,329669314647975301553143210652663817248,330333928527006168330021939486481130530,249914984625687903935543013436594824227,1393961418734182002029892184168136811422757,3026389329664206050110263401067237979561461371716661383164478132400953151576854093279319605185908087065050969281583490090,30173973597059358188611355136437926262044361402340841818156039745411391712925391004715,460610477334201814514508846,25151445760794124894372230087287857,5120266296382025137159217652787,30507200271690417996972081419134006,196739374155765014704803681229605184567,315253781110046606686074994020779512371626250616932805817775787300239655641589829879757719466459413497204051941008442,346284257699108444012651162648282473532,330333928368538963116096150702056481856,348268120747190697303721903636255614017,24502408681282565147809609071141954,3783298311493643231909436433475,319035490404372014933574786611632153669,265862476112593790500286729158350218310,19554471383336483733848282498606151,24502240283960079206180949076452425,1023761444536105039069858449225432672931068746129318990,249914984615789220062390173905925743695,5003424392574495439066943615637600587538280416077552433351747050849251875441640080143719728376751580059784218495095514241,231611899231391100276637350582474632137849834475770527298597609562168040203429,9817666803076834773416512076227753,329669314529122172579159477174830376106,573443287266939673341987829575231205797035317200187878703405354842041256642307670233590252142083130369223,5003424392574495439066943615637600587538280416076668834563246664294346632159598383750750123934178870156980251360837608649,38483127576909986234511886744922910772799524872531891702077542513997788576111728285802549140569990675274733298890,38483127576909986568268015717097570189709078884558757834615860981103071733965016008960301858647924422348906800331,70000401277702596843504373726671882939828461955939480715419672896130935695477297452523834258562852185,265862476172014914599720371987679815002,30507200270481492141234095077959003,1257893374549112092664405271902,22717170354138705876154205601965408,4035080688291904717944606827630920462125216079527650339231001501837264421116148072754189004004540381917419907475684042083,30173973597059358188611356743989007649131335604271018684185594595739137973967657641369,41070684620069047711694192241983376991897902467387317977614552653103673729218837694234006607279427392280846408279501308011986,336451048407605638854198822845233564732226557100883224039120427140810033300181527814906827067651388090124536262928925899203126772,206704770872680398588469298077204850167,2756288219525740589097393359746743942584732018581867899665377161930766838481737198863586316294053526181626748301083118798237002212863]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 151566202724721140636228718926870539976860898994180195865202572120808641061676941404233446116557709031626348468083871365992171994325585592191064381069232234466824484614074736645467057085266823990083847464445665534653734432833918766698452194504170276880829066727614155271044168210685671527864991099752897644887213890556058652157976050968484838724180815159813781193225459143449531653954587427883073475673429334855056494313638074775493060482089338134041791532521475559592258263087522113492544269428781352944725990152876139904619319658604894551752660675079459536684898936162665757127111423681760300022964111763020398585062177997529036547936776416847758793281179202347424150927433176040077964756255646727835410110009622207798215426329864119016646689990496088806546670979395706262675512596670374909859024495758116034227484054224131463700978130485841472274765078472617924507679359202124709143142522236158557110397975478192860476237973098912394990103298563732470907118315669696044584337688463331749204622848670857065238639779396705875563375181775487669006684815158207875494295724977012798173019537410138925057902529251762638084579445393082000607897905624065171671876753203690445114347210218131152966514874834111206525040963580956013754628079306370532568069724554251019281509063478199506108131232934360709953328947553744823232145723450551400311926327984688190045221174779622454313457106044695056739366942923491920497905268962266901341080179747496666596549209513621436733455233842719210469290417333714760429839240120020765771023104276956479022281189318084410265879952285941768881848323022500735521157991081073499114548214021529376810703638395217933225468772736989494025521778405707248303100702377308857678074366546234002880726814889586370607485192885116831784305847761777159928727316291004338232216810131214633883200321639390057397201817900778167832810472765450596656189160845793349084731147353886392875716296819881590357504900022407775812858851660582484085344908441111845263905617771186209356440401438796881660022583346777445248288534666582222421736349483664008954099418534678151038645686856171931704981280076757412751825339176191971494169432090271062557593107072908078293095818857372880506459716275046313636157437986606884897667531572679233455994536236141726414572781228226223976018174948465367090277795946768071633593028440782298888368441194838265207033267784404040739154172349845849574441416475742257028004832959481608558175610277909606483948399022556417322074832562508306063606130937525683851633975284207329136471720225089921440372916618355379112699306668730793464629415949770293038935194470762024178761748092368839636924265735745510108372349667202361877232548613320307267548621706258105920294891025021736016766215893324594037640644341900186705167073137386697642015283463462164811877865315392153475227826664314493932144510197488426180153286458653049719928712575490103310402623302254857702904282936056900534786510928995482028741122137611799427711828176861126005234549394660015329345572248547269406848488037395531482489938621362623965733514967915766434702962184071815808047026054)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [111011519253596949717168412920605881894836244445363428919876273622640945660076786605679353335063782945,9119523940463791269837965867550666572672185471693428804233617091823864638093329334774352854679720445262014129,303082807343625027203054713208815494834,250568888887314100217177095654399387316,1643327066067708482916371968787727666116579592425973432,35369076889253153545733922710067199065129975841685823166387395215787650085758814921118022462080361248311864273572320539420346,38483127576909986234511886744922910780037966147910603716169720043043216458764431736498516423757149552609541072571,1571438716438260393941538979906149362870224177913243325,60127387766419421403774720842106945248323918506554029176456659968580586055172904869612530737644882857383247849151,285803329829581245550592357409063282368,2177967337063076631512812200124205299672769,1654200542771770800905948948536990455448672399296279218221291170061632495763395325076198401730,1113223137263646395243892317816243478109397640587576758326010270477183938376150906278199544508035570443971,1197372493953162497846776390133162770485986347610285764,329669314529129426429441286899326527174,1621960559720689533298330237577954111201308463478839757824967928886590459573821367212851035265280480300415915831279439639518677360335790989747922,319035490562834385329197367881184061140,96427856828204257199076432473117697052093971073859803851794134,23690844888787910139488164185745111,24016680694080989285038015455176408,2902194540670018970601217025616661828445913,24130680472876952036074773383703947690463307485,329669314529122172874451541530777233118,187014787365822588440578145374467730728598086831496248098985837492339395092110830817355501,2177945402286018432688543975636191039465198,11182440457154461119139640309676874308204973321517552379631,56670333084576338892321405403632952196705239895225707708046956239452438123839947907873740967299224756981915035397,7185485702425256723400614356388691533953478833495653376202476468938509,42919242638477612705896894401095438,21410109347354536209678390002103266839872153360,36672904358092898409111821266036591,7358117003383416348920855419958663803576162056257427840450382020700955138959444363208712373288883065794439071,25150831705056463090072495699208098,4317514268707660344940683710936692064199424424476140425917048477503084547264399536798530000537223498961402238018089232291,196739374185465904093413836410226583461,266530984848191796704714616548244334503,2052716168505033310875619715401946123839402,366885183035735080069218022490735257516,39593719908333662588642293865260973,60277694491716946730359647600301373867134349911482676818048362607639227915551953118734805685441066081821315409914,319035490562834385329215309711926110203,5003424392574495439068584053681187846420851389864953017121028356779281575654342497985178228644459264295057127330942134268,289753476398730512355017159171755815722137415737125153045318683734628411428437867621611120400949731048601846859009131473692370943]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 40463312509987961609329435268998059479244533209623784754093611021620236575870659010739019229573506339969504325054058308102063066418667848292516952043079638859838969662866427874601037074313988065280704822629239319346512877291529581172937075730894286641186492017247431784339447802922687423318881662069398363306044304803496712475311816867688021330948167681438243366585537697629536971833445838340747909687600262419429775728612635934071915185121516936849967014100084310284144508541777374485980446162041758913933396466637018523754776160753039770899589397808419247262846848459324114805482451676268519871990168780798463589902872828915309459494133331986756375741979832801985741021133932072872912742703831761506031598876811773420139361784360355642077860585160026085303727077156255292488652412023273907380242438037004453762572439460747419496839440221742861530376065097379627020491216756978617579845233997927795128669905088489559364829598042775322483162810023010783150334549162818330153101563753120203882593537714226692412099510641929758585010789075719398786889486243254701372844082866566918907659176160764969259437583591850779667509718572685951481268856757477816532253855835884707304841578648573299091872502585226150503325533188677055753557360033048295314729415252760590751822600098999610994163018060025921259614060305522414999197698496029488280800354753018398321757895148020070251052162593194768582830648425988648852652396500355812640873572816289245859234746548502191521322855751018214121909514146949062561202932171503102504745863160959098290648114317092499104362156929327833543150313897008195634605969939339912616384211852215499945242651316016748272421781208039214630374901331238971349237286608226913709622005713705345151357863957511315909489798506791172450667297308766753400488308628045949578082335915901794362870130023774100852710872729990249068372294065951415172805022820081080698236161431490412206755436556410074357779890840409470335524657204700629821734995523268720164679131858519883504805412555220038094454964073582258149123260704848030070193666786713627123355564476014843803554469443208321620623601521036709108296487708748186224294449516932686906320588034426909833925303843674332442554517020796075623845244202721565976067552385469204313945035498081448174276856525888851702712333333403933337904114897794027662466602609150214650548980791633693469801862131603236536592393944038789985056935230272530221842432264215796387395122195796522774962134861196702540266196440957723959290156421914431384720462241964016961288933534417682302741051426642116986033912448027287425606140286253498614278288208533560632920848357502539038305477735836763338852269511479918819366208711498201114809314659504741573845843121992937317327122971036889890399234732357278633501624745898750281851322258497487733668864729313184766451931385270890921921860460772004364949508528572925646347483411074658130324804020372015638416100880911702749)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2901985853416421187805908665118559108933658,369546153927249896139770577201442859331,13070322341072595141830971855331156480542073362072683522372,898207642014577191030377858881672827409719674460331750185017819173500455121056141314575485924036931856709,250568402248135314090927099593929894216,266530984848191796704498338204154734923,2814896166713576636550086535066603968604492,2183421828038696003918648050915539781200208,2183501581475073845579316828707246455925073,319035490404367177754430598042698656082,266530984729330208644662908577972758868,573443287266939673341987829568896506930097066133528762382773009800763530783270983507027674962282993002837,197397416435037008300387537135266277723,610769579171691337776726515580761790470981496103108988594146321324990196412525014020490372197754433126185952990046600,186107578301714797240720796375417268617,24345966920382170975852971023518450929204115087114600120430157366522425118352032147853,329669314529118546244638725419421936017,22717170368645815495356973584656786,1617154738846232077641467146105391782406549,3774710133860839050168366641381460071155669482233006090967290459826582,898207642014577191030377858881672827409719672853050402978169256860421778278435885478944617515420253006235,319035490562834385329215382279693543836,636648940304990021720113601265545561912186671938260992581321838642603446645930591342075356993362409139157287779281314,27747505066844585657948987143203235,898207642014577191030377858881672827409719672853050402975611049159376671278920197263231348861051210934692,186107578301690618429450814590212647333,4045315360153006870056447653753406250430700060596187095846231749397274698213825912326036297524966294864515614370399627686,33139233517287018556489097522982169643776209458105841822701370571925576465810304668632569568280875734815912875948574194641327,2183421827876387165959744067433866844219825,249914984625687903935831213024004057522,2773090875319465704250602138036,2183421825604569136767693281599795658533301,25151356602514485575567637347543478,1484770216318142044903510951230084994109347639131122103,484816299195420845208021437,898207642014577191030377858881672827409719672853050402975611049159379330465187463641218888892187360209343,4045316591465700507383923037473409379918631469338039297883212198039608215933524190386772130177170181734659064700111792580,27422996422751840164058313900796357,60277694500676746151773278128625511432951889065234052647394906561163648108182873782991951548311182054521437268460,266530984729330208349100566666631916013,33139233517287018556489097522982206316391662315772834360588348918494202864820109469397628497847374747337267274001131767966207]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1418517176416133048404542187791616932164647124650442550054382611722203348357770694481802284902979164643769639074275578651706455501224011631210487926360292460213440719762150143535283751503195962847529252571387540533278674612982095373268554605308352327633376627545499497128898498420981334113042801339771211647724820486584454685532830726230453005844998321346404649326148937908070485203146452486902665827291383333783998394278939191346805834149968084141374380031446546421696483359304935025527152492390693284695622054467127075451693807936979116715543817305596419679777979353701592593294737835155945688961193661295457122047092745240391445617822566692825892357724342761805419405167409682392225988458120082360712639851372839086246585867365803672041784521995921869159344280741628142668096579528634646334952219906752932575189392489404477105691345988270373208981576835043535537869343496314841313591227430584868979962350509872300714672220228093761327136823284940443407016889594315963729496937219527491401599950036877684789358041261928099759996454875938362573526365461560998521814390674836724239025837030078361935465620348814369231105201333832524853796238842896221306214013346481327568342998515622897211837552318969662461957665153529321334009606068067252561640144497075205573875633211048121343402537398001833873734048852488206276585663396572892780244088096029174171153247296711550681695488400945805860435989789051122524560132320437067158429509971338627775959233039490877541517945378325516636634322920207852804227712266991964620013591843028419645306859492070818580330764747905730022022395770572605390758260982847758773735098463739814385439940701075089161896334312498486329703309759381617891189586099548875352228236810792496607550700907012759781651870750648933896883288877144078405891786143303986412918086325058635195129543684710344289455712159693420891283731134959375815031232361409225491656772602242397600468009571675126245640185334897505053483876975457736007627254446897488839920424533895252714488005285727212157261734032617484411078830333463512027095764076371523917938872094034493768751916327258830252474487975431858342560633171450238009178146642695797582365619531872180568224378992641122828315014441481997097838230601000206671574842817550580339172686958617318419616175177057102937263108965016655873628388761955782810678764283865619909833645778428671422777587640770376112247769561683163683433033626178992828882069095541927541728618445435230740330757846099582034219251693053661021354775758481231313975011746271631757924139881740234906541869071695840879408741308448674562375412877062099417183141303539669103619718526987120374403050761469292812923239171298866713757827461650065939636191594591586269970291656769461750450317047780836134690579809734527725032852985141436634452973675201887829436454790233968622294095157030685263373200755691862672426576690857993081691342462739126975759960409965148427806482452009185665621665)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [898207642148088606473405333289884201183198229450494835486932196634466172795480094756943424326985245108938,38620203875944978200125131056851659,41945191780934879439988770720230092,9318662443786816852320317512389188466986998636867277433584,27747505066844585657968778352503537,898207642014577191030377858881672827571500746424215275696315493180482007804734434046622905794580334095105,7358117003383416348920855419958671041906874687101822779477208782482370731420419120684271708802571718166162392,35369076889253153545754080959993381383953502417448366864835418063906494412679931908060844907433170725558695759900158594231258,610769579171691337776726515580761790448738556700304485852079827335980677032288616867318976336498227813954538843515867,41216391921714895220887386479569884,38483182627597918534401081888962001423316901491439851936865307868079032973030350492335662996019606530627928697822,249915472591946875247150124504850410463,3451291181373830828419766250935124125575215682533540494425747171584999,1393965406418228806920848739473544420273128,22717497184814858886349021979618281,2750661649414790021432835262031855565001120016636059922657985787280413020436935984194062184669944199531447067388155473209610748406763,168828589031400241615658558748333976556,187014787365826213349360332053626488745107584400822913718563205224196281627626899442346995,168826560047588797230282430897650969590,4697647409290769816240775593673029071001210215361146655147300341185234479719426784008345065426869944815463415,2528945550719322759761531459120370833231704847510862461838373002006487515361114114629482404540475567613967012828713282751183981128703]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 585665109287831091734164492148780799576837604981290187352526568474885140661838610785999375766907777665417361029858766227547493456569518407812985971397127874515627761391408709313230507447986012978339214811723022725042202762771090836163295507797977305437745110765564692566900454589366681927197779620432097885420639942206479129979836456039571859483348981144683356406604640541916312677364854428942469551834366545493934205294294195709759401927511489555683445574018109148258787555464525617016066726840779705691186628889146884218370998232182875084081895451538437905722672602138362479343998356064624293476660748685743672129066543573529545374335793528334040275714847385348652432320412282420275158888218688942128899811206147132514190292680082426687840032879567529051621531154786110067749953055369151990427587972146861600602452367817259202173517086552941877242404854269584729292645716664897664680504156079864172073567163451132161894140768147195726685778744577311221693570495144665220747045078136439460310413747578810501352021082036441411670887630352618802662156915089070590362307240390623317455267317903957515933010393583832097123490702953340871151871823881940680036297601873882892940206216065609615811251016209148287098854254897058613206341690816183074244198572571520729655602529401331553298585682358305604103449802212352060462973947681246501193012969404555680320115658426245582670152099241181564596135191984310355340438700202607083376405164573858606001611392072898940938813615463238700441179070969747925990031846782971423569837588429326658377924061966265747726860987642487533579952815859861922296978724244596511916671086094104505850437979183799016428532636317785430420272823491353866228980967850816028041732409772379252762775106361374471554307564155211562882252626210728635506503013599549073335410576613282220518276295265304070861956470971440240453577939335278099162371759075282927567914170094775731817909074273661465284450509338847782596960647315715114412737080990165455813581834120180583739890440000672486303463979229146686937682987650627119921883575461131185196736281616287098043754288225292882942563448788256075804851684023709000474723271472839646822452618775312659095787345069182639689950280854239500024994621948932555557865181292574565898825846718266958623532316311816184521317044422469793589642079057746804964545227380472374242186365511530550424189887631872891446983039827076053932499068223338555987573950844336438254735527072780154094759874429633060993813634133514543307447129177473058079424956537648164034470460327173603859628664835121408020412818496468064672270074383727367215434935730610871223218419773894551579183495960730058706002865473177045784541492440141460202205717009343114115571843989810533901105425470839935721704469512559167775640640276424945983383728782162907267848603956655649496244107812353507749791460288590534133760210945707505563646171920)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [308709173671792329072452570693404642728479595643415827861129408996834960223852693271901949065592267763515716472151305754360949760,2582560206617244086952703812343276180471711501984488405416997202935346941123824647606841671868073914490802622812477991939,265862475865004573717499145939866627076,24502240267035117713548547176475672,265862475864992484459050771678291831833,265862475865002155865751830288581274650,169715026445990281060386553163042418720028821898740713441328285526403812835593815959700218368620827188842115924266058843878010289821783174172,25151356602513600131871896405060637,2047303554053635309042329297112439878102046,38483127576909986568268015717097570189709962483347258221170766224385113430357985613402874568550728389483164707871,19445154211052645661403585816036378629014839982758697159321606308512723205515920247669530440153577028613097399557358415194359734879759394,121614543923,33055380998487283449397738548709279165965848057881518871037778458692320636493946523200550312494001737429766227054565876313142,2373578570766432942873579481901461243861695900742541861238182764585727234706213506214162424471138556722142709859124822315545850391731,186107578291811276926689955754820250825,22717497184816187051922329067334858,149015000604851418203265205904120780366896797038524382226688458412974976021708486648617168580834241739,34239015205650270163133738355109068,369432291255477851605729870669563736774230120043609066989236300539472682370579073926827273001883507831954112786836686,33103031893496128165613947846896926,364892720602487060701889076130604985770,5497860468081540247597311330519282388487436920304219239602445587026332326396453413726302109536879713587905247842721607085,573444107586114384746567635073691627676739737461668506095489292176418786830706045596295730898448442043822,56226864900163552521647,5144641182782373263764936063310922214093029200252578945072803310819903088097597293679228201783795953166329077129516527024,74556833394981852755964357271790386638636429807045478011896930665956090369238457587723312294409540869297669254577,42594228861654922140162273453518258,610769579171691337776926764365379375783795335676874147597781781833405106507098270152622709198521082801244165388742068,573444107586114384746567635073691627676739737461668503102333938922729610349559508193348106643098594028981,2373578570766432942873579481901461243861695894774602264039385529595075380104332314281766917710513545191938254634251636723623028436406,5513730391013506268629606831857542754812154974178001673184963866766790,61480148294097149343039061665857514432389803286961480998755815703087530717132238356649573945557251710769493552600,1686018384489347702041643610074329857876469689604031475747931345832273503236157483816627770907043381354393408082487973258271783495692000633662975]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1103719982223251974656177166238960582216736128005431232343048263077470784940050095715482126789060892127388611929079027469038482006889681181054577703534920934574065431154802792084706352753041410653852155689313042855019452100586709259419484288657927796541850226240065302604289544599474073889315701694972750728842683196180026575838131287040352570191203546309201290548846621918952026243932088940004234005222797800258114603271094072714941197252513836966302171539420279273436921079956330209758001276090116677462811269906846870523623908529396480838426056250628931825399959577063960374059159648151564758646325518457810754204324891301509816780242571615532820398669500448549389456153393504899502255530261899311357479510469668057459761767220926857558278527131973039583750398152039072636684538592427562207913222284502702050916528072644291589225051722752031248812422114900710972534161878124602089860627359054602292246879597956498865964960825185393263299561271469999873598434215362981070217440025313289895500431696175849804879822839820933032568492625244515266888931794160993652396154103907617869256365698891361863468830663439276128520478791956216678511307788484220207577398595236713219799784769115119855301857596291123508865426355309702945633264379487504920278227173032870058291571514298841701287274878162194410236347392486897476704957372990140158384957472494310221422056335711529357941498407190182565765975520556711243501964526438555759092312042577750664326764654952025527189010338417574485750285016321580355216960305887619679091877443872962963066615653082531485412497091268057958985034103923698183878534783682677754720885104361104218391970350657682770554791192017172350081578955863818138408375094261837580305567539104450436595819052315411848309922106909473593456092511136462858659821257496657582988614220673706554945421774023359726024940322877939633395501707897443704832389578371681879239240456848373348332626163644125388264176206869709396279078109147500279220243390987798484079854720623299522858803276705359110158155503293085741981928650833695472525271394155212585451004989993651346804877030447721734399738821807658474724085794170699286944447094073326366800949072356124009858014005076491170309597045556235910710552599844629890824290181159515301103773429095616101246384562985167226472677802312097845615178932179886085352609358624595876548162896506265588928896317531718888240370157553831985293849055889226392028501316804814438780869630642857694267603786793684574414431515527714660122912437041766340455534374265679817799689473647095735906043629878198920088901581818814229123121900355896995001556560579906449486852535917163348731724340542571801905767397754931840343638940653431038939065129088479410809594872723526855181969842324996772819776602898384610290674348494404975284755631247539970655839708075932887513149937697714773934359762728746909411864128422153605573558951118191368517871028986344313078559390862187159314313411824212900896331311961787866808)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [149015000596701781903140634592983445701188910133130207441554059063093177029403482819115386812836097589,72151925790221447530568861497850527919229320026145964857389818498500822062488389001007059052955821792117360012854,36835223056044292600528628558704246,4697647409290769852907423167678945473626185350893748307137180986066988722433508919355814338463122647073009271,6178951883965705849,6034836695889849978,898207642014577191030377858881672827409719674460331750185017819173500455121056141314575485924036931858043,6863499027326021244,7358117003383416348920855419958663802140423560012188901176205714713613691117563392139838233717704084915596925,1198445654524530915345621429886,38483127576909986234511886744922970080966844820597571827112800782846437799353199367919736832231977833992911171199,30507200270481491618816538302525056,3070244843846939071817265163905,493812910174927596442437457733570098929528815990745495097412576251884684235195169811882467360535786482784357411040898,3070169885723486248368960384643,4258801487971918354600901947012,22717170371063667386787811067309702,2945635053133446665658308770125386447171207,250568402248138942934421279736923795080,2613538738690739283408006592042623638187658,45110614493072054311453581733015179,32454083900935960995010528359755405,329669314529125799799592424398497787535,2177967337063244991358155011841591580569232,4697647409290769804017564299917347506445254501041490686288759224957225965236430168462955371675174011234528913,196739374155765016032969254536692903570,250575704163212074081496476912137121428,40242836246230291235576752327110293,197406584331815439165163977948061085334,265862476112614344452955567487149682329,173312599015423072653057709928161070581502846752219507750726134499270727221136755124693562583296316546163781633833835275286064795,1682343278554973810899153884948971041852191296661536440767828999276282008463060640,5467015252049790025788008574627,30507200270481492141264881402556068,2582558974853501806453730313960660505497702126173331085315924264947272127550142573521499312153616053438571374873017429669,32453915531416259787036344963313318,1436887038174335020766801125897083559792936564592488103,2786737492171320518096690357530511747972780233633859660008001405343163359923646120,24169095750458057468204886400240434493218620514116647843156729435014767548183629506237307785616751308506262588234702415931612699134373545,4600125158902888433224746148189969000910733990776564513402549184342622712030321690695208783053213641993862808039127002794,254556735421181621104608276998560788141,74556833394981852755948060983979710749946282241538202986608518918806762879233368464128477244011434175648202075827,319035490404372015081148708402098089657,5457335504257628349834906424787397556069436160486365532014066429732121280497135728300523629963581811535293184283976511162,5285857973290919576303068042271572548789729132466207785702955657968194985054906293706871789746369810296487413050620620476,22717160465125501212314774391664437,5120273553921853928800490598198,90620595256436883533449953965566973453761152921402,36672854840491327065958423902400315,1654200542771770800905949069866625694853607481297726454496735289695326868032144541290422873918,13484461251513817960946690131348962328925919304957085493202444137455686174670063438211204715654976,529502941391627724401234113232424004782304725736804282918791381670037097737857410083903937538944895393102132790013762,573443834179773786870077088510913237974069068315489644443934738955092985586581145674305327959301314162500,4697647409290769852907423167678958140373648630228305130994875999642693504144001107777577482023180489025761093,610769579171691337776726515580761790470970638607040042325142990772919429354479883192869743395061235541252363966852934,5003424392574495439066943615637600587538295237464974809824761267935341970979614398145296291448693634064213643133244780359,265862394982955378107340423003516710735,196739374353869270913323656240740642641,28272936917894421420455033126201275009592321952556281303993445781384998743,5003424392574495439065576517132051407697251090362969307520752213836830546962811970358835084119339607247900486453570940760,91720290137293387767843366785015247025817971863385,35569087902279809642331,591068576073494098170353323049825144409888394393508282874203104110204138557013906857577688262630821031194735504011104,2582558974853501806453730447476142559232931967534016658950031660016662927312781055103649481725242962265249726504005381985,315253781110046607233121392514177558381530905281979319962663527175868447478816231379532798283772506347124194445209442,38483127576909986234511888237317638130502253800423435049898955405980881011511399387021048738189680187857485016931,315253781110046607233121392515670681735705888939400098991446102700680808561611469388505380871454431485275684485574500,2582558974853501806453730447476150019627972325846961047533506306324271062510829563053550031563514632998041048529764462437,2582558974853501806453730414101345122968711930111802500047488860234762353405771586316009658493094275211473972668525555558,764297432525681600153805979645845454160893730117939331578629076802551268149119261697346649901166811619294634502898731479979160881606161103372670756546785127,95279608928768498771035501701496686831487484314911718597321438550481771239348753720082086761097760047103528086542971135482160642914062020456,315253781110046607233121392514177558477881684103268733769959038732602985176671297174470943678026892782087348074688361,764297432525681600153805979645846032605040248758017387861210474008484648271417681949891832662852202947335775822332900353582399954981479553776186183022391147,2582558974853501806453730414101349102101097412680362800093866081773153985701708751109715042542520103613893563092136210284,2582558974853501806453730447488374224778924874273140914386755107439883035464120459187443187255425652242466540872506912621,265862476172035466486101672482417684334,40242836246227191659959081292312432,22718210291474798481321865488084851,173312599015423072653057709928435311345008021367354080312279384152795772564527516155741316554019323433884202105813702026486460276,4697647409290769804017564299828417374316195709229555506891626295978468396016389320280101309101581378665951093,319035490562834385624363305055258947446,265862476112593792418874213611289980791,315253781110046607233121376208439331337395745798691341105941822368715709635353694512432131389159198257617480922017657,173312599015423073104032963392442416268756862638002880903569009566779847772007039786942538737176888250137274549624796172624441210,265862476152228425857535588083494825851,4317514269008328855182098352770443096644775581082357003943524350277662651260866030293714261417794000118935922917687537532,11630811636812560915400605991820396741211391743840416566165809777631727727010042511802670352602349143416705464219098609603271695190306685,1376997623187579777367508482604147636084280316687560575,30507200268063640285862840940277633,164836604440261963743032000982123556740,265865153430296107878031549120664579973,4697647409290769804017564299828417373432772176840363342099977545607009138102647371842291830040778278019641222,7258737035564708365724071947617313372289247499261411864458,2786689540162002371522645436123581659187378084598693107226530110469598320923881363,2991036027539989477854685736852,315253781110046607233121376212419192223717421804675880015156298197895869552775356152786281010332544132716092039737237,2177945404639055260999187096408658641694615,2218309067895667310735384405024399226216612061462779387234028333984575636995667176074270946678080629747848998004806123733590871224218,24096701078975210586237702688714651,4697647409290769804017564967761666732538574411440566447609501974208201352683029317080364360027556648547626908,4697647409290769804017564967813546111645377899654209982134996058797866824172012291354574148974977039732944797,4697647409290769804017564967761654065017994221505464301680038302489578131959981556625616489713131127283232670,4697647409290769852907423167760480294325205064470382837682594188642796091707388066445888412476626641398902687,4892628003063159413461057777568,573443287266947828448539990412227131635145880869519631971420874558667446327171252371359362931618876600225,4697651889600706870194778061242244576550165878761017557097948663971673826299930517696933213499989210119122850,4697651889600706862043650216485841511623450831634623987851472352403144737450725936418049057464567185132335011,4697647409290769852909412582137746592424269998943556383594039730601631481373071992788787229899207480820477860,1419778165224936507533556114960825021903090186595870023096283471843153806469661648087799463482802170068759385486584912700850682572709,1419778165224936507533105139707361014798166437754599374295692182217739822394454168564168262260619012503943132414141101606704544591782,4842033775194063652212081568898162935050045238704909743605635365614950375405833852362688389758930371946577602396429594535,4014906861119350744591200901989382738919365586146500061636379752234258432980548074624475122474537634150661721586007125928,11630811636812560885136169039738815047318661515694731718147611881706171644690622192571207119957692327855539360302443858994000794623258537,178639515705617872101271545000364627980344632579151395850690622330050846249308043293901419204178922491977506571434246121039861581372419321770,591068576073494098170420113390391524766201445632505412828345917179339242316329842153981205877783831987916734340378539,4697647409290769852907423167760480294325205064470382837682594188642796091707388066445888412476626641398902700,1419778165224936507533105139707361014798166437754599374295692182217739822394454168564168262260619012503943132414141101606704544591789,5457335504257628349834906424787397556069436160486365532014066429732121280497135728300523629963581811535293184283976511406,167500090479324277924234959525869498287,135591641421668238086934572148893396912,72151925790221447530568861497911236327539128242611394702457943386615642956830798892248079630109736801400950730673,610803247969909129547792748435830891493629043412930487800858634339720193011915447256687126649400127602799811085053874,4697647409290769852907423167760480294325205064470382837682594188642796091707388066445888412476626641398902707,173312599015423074456775138598198067427183626175688761499774543758671423996153111688669253031040857076523336348030901053668044724,5003424392574495439067763834659394217009920104412721541363754489385845813591068843564662821831196349464669447694034513845,299843710674893033395236790,38483127576909986635017610589625921313611894816292952853607895730764168173302112467925926314933892421754357395383,72151925790221447530568861497850527911989553575032042072307856955693009007485320436164251427622669495033105854392,898207642014577191030377858881672827409719672853050411959096818258820210640079182520503773301125729595321,5003424392875163949309452149840277225409845249211320960550624639934319419201408956251354897991824637237830390083034918842,4842033775194063652212081568914459222860721134634823692823675498994081766611126741456654693093746519595138230644428091323,41070684620069047711714350491776031602473492808015292381165513923349111617625491050245847109018360382684445337838834164019134,289791500624486714044802158846227361727,38483127576909986401394028535776484823985430466535513098439217056314316098273228683293890483880290717843209695168,196739374155796446776023574201632042946,186770164217079033570787635986199326660,329669314529122173021881273362350059461,315253781110046607233121392514177558477881683882385877560149509465670467706316094052016668419586765308283055761371079,11182440458981516571764857202416612634846508282979515903945,319035490404367177754430670610466090954,4842033775194063652212081568894087370702656342142089834162890116911398484239304826822478060221767288240539033913218150347,315253931471831553583327375122651908751416896200273279637296843149979338863960538367163276791140548142178078761791437,148441937850553886914040881612506019603193576266515588234923869344083321803419651027887241742048950107063296021343442999659417345313312795727785663107281965422922327098867811957130377662935039]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 165727440917287411000855598379596414156187493376003992046853519196746502783806448940803110934731293001036367874955755669763172607137270530416902075072744384303200662807572336452208087900596274517242742946870478729552915687145973993967320342689256902373631525672735016953584318900708802071625954524386123676187302258894861751546799899725877838034812981924150787657775860120603398230321145018686526566701990108824771421422741479559433293027209291608286198047158161108979313977542511231156935210157750901568805374568272672652052229704406821291991766699474139754487082401307778584676865855123776105546398950505672730035192677625429989242404765190998487717351880884483173313099272419880342962717525864493074213674805928246707620873361110454374314264595807437986439654291068399133314328158258881816235601856091188496155216545787254726689476486444773907037465734101696646782913974398010334302090035569958596895623278314309446022946934805716005312589404353288515506601241220493234138901583314587464544019825207913250027079178588786611284265851036144247563868244410989196536003158779136486308603062304428228837308410662358392207909667974300272585682286682874552698998859943734325858068350476161936237571479202065213809630095456200682734625412261067413126452365871796836309155413817279602006384718551988299318388491419325385224813981012127388248686687648696881612544723072646716895930035459032788686244709306195510873458265863860180314039814398005712400496046245078977863165737300693397342959700777202068233721035671401766229890690425226315970273625151811928023811030583852013257660269228895292820959594434179331810516270962522299989792809499000148461896240885696504985619843983133738524200575618915173634163891118465681363694648133782559106680180578709953923695764072233722831157015192199740972469799059267126299980083273856171374972168138399511991808158672579904360476846054474007415230777937021460104990188790198567459239336541786336455423223794636760975928011962350325605611121633582672819124908601941675328502892925945796878357038469548062621032119505639754730662896564109243854328985294234257684541096985988233873879859499974088034143814499807274934880687313009505075481315591076887680230593798391581320272030800393945461806750159356988684227087304636014135484496311866682735082834989323711454038016650827760609895602599212475192551959003156122224018283870200791205644588562191409979396737420935311987841459717830386342309237562565337482799224190021413503807667013802648795747242872635153075744658275406472062804150431827613454139993240957633425074204223383888213895649652838376003117497443223733833942648535385713402326100705007593129972114891751760039489985666917475679574544461801369219390555342908275827417057057632798937310575341135881035069842098087129095281473918409598716060167784446900789550879044466835286195677306646786884875873376325818573795625447215945873205003895461560978564137092955062450684304251099208226552056182232693133713640068601428261780011993933120366598862205560631921283458753290319443806095197899344228395919999634759773078699363510668919679283348914953538726285082616680267310128971133936128353443202233066528732344154803165767747402044944667858120514112897683667361089511375814431090349705762650316090068763212514340297231846567541612469103622361831562371218531723196676452064496642862732631897524609304178362816102875417630303780961624542574924595425015188302716670385970894911465144094796880695486352884649857786652773038474128682124986367985122078262354167613528)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [38483127576909986234511886744194224659110858233698046835571562378681728254583819340905811293706292908168346447896,1959755939221943713846215518699208307376477827600114885831785753262139934997469926808596525081,1393956765705960674781779987250847185907739,4045315360153006870056447653753406250430700060596187095846231749397274700040836807016999094819305830534814161119565951004,24502240283960522180240297238442013,22534107855443944441745391043936150824098742502245869365399280907912841681788438696675194005952748394262346825963385088757066570332745761,32454242362096692441856261956841510,38483127576909986234511886745105035988684128248309301261065677261767519505307214953278724056517360184219819683879,665274188828085554127900266995626318171908393572351741897399782408299313658838612822446065567398996586538,2700651025433954389870162534790335255031851,348268120747190697303703873840288149551,265863855356081473728258421548707754033,24097958836937080258618350286811242,38483164279608990613828989002394927961182815469382301838617127655316982812021776047562302442387377053450553635268,665274188828085553132403861707079849438811356263415504499736228362131156493768258803829448904179802288583,1430874418966315922334559121982141036974400165837812171,44645795060774312765527264748071546612921806865948899758718719602046968038703071835265468496178329701188968231409,13493363596548337251639153897001019319008101074610589251356817719543345252423193140611946129615703637756825633251191972876961581918958079]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1027900472583118913211000033893681938432154580287970257526756920490787538820609622451917884134440674422506089682543761684067694363357992186478659636792579245575665159415961336247198382947554863585388651710584937251534723224015085966633371237234727598572847519985376203422745242246222035005224542911176870129529064103843368140525971695947124510198234763152752435655773715873652645197456398185276863403358433808749616260554129731048497005744737157574394055286168557315340110686597985986632700992031754398766841083167987367326105163482925917595999251983702954074821217447048616336612053290288482278427695173898267383236345053775266112910427635271204968676933880503680170460378478447175475902184719263215144440300287302174497806136527864447675022296986915188428091357218625613196472752382590741399148226174888992169088690660787398514610481386657576277069731522799735499887865490179460959773536039658683460413569420287187499302838402330358258872698965277905406247390622542064283129179486016229118759531549684846792554654980798601949806163956352424436553083307457682388435229918692004565081631583060510783009027578851869553375696318092884711644316531358657409319440490698076567525739248095875617688203520522740226969678613702723341543517897560345951382922143577360812632591236574271780437586451533937730162230821002049463098871194381873015379923957822091918185620070426233114875914363997440361571071180426157340803886078113153007179395550636568908033920402138013300361352183414774222691407642311414499482654233696989513544849152042213566715703132917382814334942374619120123041863533893944702015759233496754033445416223917262598925192313613495797914415717029806821726706033594224616482916772010456275866259698487308529293581145939222128060469826247754369402744400084552729805244086006800043321848715634704559549707605169248235721031028797251751594993570345894660517320221846968656658109846632237347420922127550993269367496798769372414243922772989360846621142999650689782592673527168506110913866365253852196120550649272953978385411187866677939820215256294286162572315428741083779569090727601360541908560076997669867667993747607386501449209119670016456181302696452219973066753479395886675736212238550722824986060491284666516398527928248262278674908484561948023964752568281192548153138025221279521939147176733568104716518366199063034678991787668434481302089497278391252608265986600968049194005385902975096057478998526147981526536428237230406454377298453431314946355418219370699913117981238301045062778908381627578427078754276692057331435192413712201319262082120065766819784518461643762068631075959605766587159937700443133158005390236665663933605169572199261470756683136472591067635458924048249871079708925406585330909401125705799993458943907301360526932797902707989152010059648955092386965967763801587425702277752033586082500693757399884595093308047880)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [29202639150946493653151625790577248195810132184744948923559688390869685831365053395512,315253781110046607233121392514178044234044826418565823681975120555897974073425034596118689820365229446238135193285177,2750795679999838174114332110502368652469945957952114728241357779276980729488170871536754379904396040353804072479946990497750260494930,8825956117617062116354267409163704725335846869450876111155612249768065001541973650162725232155536670862094984,21156323121999886798468959552318280366894991050733226691177249610837234098940669714782366590160547364347637261061908043248271,16588317413086390424433288869772451145848468849221505853886930500224475292580395980266107623191280,44217673462063020567675717430653681,2047303559327061805991763859584288032535413,186107578707802654407743112123831825270,16054907322954145594967955737855576534486039921780916361068019311033348953928665220012404497724281,34888131516952745144514721222177742,58660104773191749374289055485092143400702071839401478140834770,265863855316467392913848125915469984724,315253781110046608873626222362956604121742828609689997370517367240131672503479909154225656086496114355844312358564822,3843429330152641971056081576583815955180664885634768233626631115372231711951773338581667989770379423642671132197173441499,56230216117080035275740,3026389329664206050110263401067237979561461371716661383164478132400953151576854093279319605185904460287592125394059375581,38483127576909986234511886745105124932387851673942298207768320695042071488789875473820802553846325366416442766303,2482854357028740152473764021991543396217824,2582558974853501806453730313899533012233716946128301437954994060088257894657109918443068825846237806531898592216708396001,412553494449969594825588140942959544810270103099207137313941285738668101841897,32454242386275208690022663064138730,300424026853315832837299560991036650475,315253781110046607233121376208439088407436150650427421626369895720993247021404386766116284398227206243647143379317740,315253781110046607233121376208439088407436150650427421626369895720993247021404386766116284398227206081493365390685165,315253781110046607233121376208439088407436150650427421626369895720993247021404386766116284398226910933588186037859310,315253781110046607233121376208439088407436150650427421626369895720993247021404386766116215069957933493448904162784239,4697647409290769804017564299828396564832868436730316603576688404694098934850162060571509302672206812873339888,315253781110046607233121376208439088407436150650427421626369895720993247021404386766116284398226910933588185769423857,315253781110046607233121376208439088407436150650427421626369895720993247021404386766116274494705268286796703698367474,38483127576909986234511886744194224659110858233694753616500231411254058474292527600201804206162516608955258614771,38483127576909986234511886744194224659110858233694753616500231411254058474292527600181997165533950524556335756276,4697647409290769804017564299828396564832868436730316603576688404694098934850162060571509302510053034884707317,38483127576909986234511886744194224659110858233694753616500231411254058474292527600261230165817564685719872582646,315253781110046607233121376208439088481552135565461384601382521214758055973569102692387466091220733030717271532745719,315253781110046607233121376208439088407436150650427421625767293954396125668119713105980259103790614850079024887215096,2373676047848557127625140209741992000310682414945209484045756225094768818882057231023157126493636666992375626625709889219129837204473,4697647409290769804017564299828396564832868436730316603576688404694098934850162060571509302510053034079400954,2582558974853501806453730313899533012233716946128301559296146626190929182645039072099711730660303829435505780577731195899,38483127576909986234511886744194224659110858233694753616500231411254058474292527600261230165817564685719872582652,189559123694662078178291626077887577514036409308741394239447400736078600185914105928878044446721053296207682858400048113288066045,315253781110046607233121376208439088407436150650427421625767293954396125668076150981488348422281379958824818077447166,38483127576909986234511886744194224659110858233694753616500231411254058474292527600201804206162516608955258614783]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3339320780044334703567370186361618697897956607464617677354377072502236419386719385341842624651276364761220155103502536752565049764255563660625463794855648205883499972774949951638844404727125036358336520100909619176389654014902880700823469525862704050502634590838960294770030359390504559374979278555053715083907354368352905667175077651744865823925572440779582723311504839782261687534071658617184616534604344094988632426023368785417419028610447154458492710000390918981865476867409276950793307783715180653707784897441615060150659933733581925372674398566164036785675187031455324631710175010106162835112405861545505558219790620270172053201467210675013479115177874560318626676051567960317445083476837301585768573581403429553122842773156116094984092091371353754213411445271355706354608895314440983848400009461793252718531770605585507315954579622542422300657482001318395672474058287999865915348238510739799791756760751477407229738298538154545982700175486135669800591713769183481524516099952013791378886148565993724654848853005401267051305906921233820137059514092300622757580075243380102386128204138653368081236631919425275614847778166796799480516948340956051342810824389020119746214424631548903994187868993903365593581303455830745138118375629339599177837429166395683138834042124296089171510046462409023043279154490048613317732970275428067711009356144824668626245160568902300541692952457429808006323129834551106723405738872350738692931972849743851777529048747275746994679191018698795821721119544050655405727144309475419437885153813746047220148942747334638979774574148881133040987810303207909196908466795855474943505995860299214675322083207587087198822340677664808748699357716821022503283950295287068843795966192238394227523012928929618937071695470924322714820247432447217616180015471511618194651986794112647680745235723126892768136115279298674330706714668485895437513558567279334796707463119044064273331263258012143476088618729764856949091267457776586426872515302311097693423932164324408421578606237209911935011785609678698006074112996445894452505853832597359060969814154571059257615927968046988899814073359420896532351064410703782446685641927335685236877664045387554010443458655124308522805901369020786145142229500891667139470201270394912999640540806175511384755003793463795131562223305481891818414329888208812572322005309024904746600532600453763572835512917217916898073349482385676104821095456725170253046311375546825305273787641491508603914630136934573586784914767159026494322798082679639261011901784171410157390020368916410566249449160526925803557905395727249103645293864487924115062553849895994260608142163528964324933920770653792239501009219967291114745193490584386098114210973969403222840823085634699075514372031854460227602356686408736099818221583056862023873900538353814242811371605316890860201681597128005494432030000354244681039903531257625235226577270767030245187961174957065925839970965543647823962509073055210657521623386202435819153498243999815705167128412812984857723633488367064)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [369432291218775152601350512825590573676936202602131516499570084521600726510846446933510693992419387514414082451158242,853412747171021106819229013270303942009067836479522284998315711161206170381131215139005355929148191782134,2989183884534023868768483016992055674287351,469168619403398678107598715220870678247782302084683222579975433908174200288254714465164691075481348605855245518615905,612019680297737521705907502667791912932616794020557485763615862079462739093230465035180187580039552114490470394082668,131516994798437686508212497966830343479285517825838438354216162632612274883951008140203831443793130882,853412747171021106819229013270303941847286762908357412277611267140100833855316978355613798997818091877835,469168619403398678107632090018306942467819724298842121831766101166336022987774241972126937119842578915510400315405807,9990756966249537433874182351200298775017105731893022719211511941288887370305040950248142961206810358343432490663295620851846719273022252624807835135]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 685509982843349742845484235963045563578203806745129428173487208162424425056913456530142903031953588626649579326506347949601917598181426084049851820539260454988745893940175847882633957979772842861047201994383725454585428074038977315626214923123155755825072919965957260086582471067774918477245484495586054112133703716508973047749184474271109240616956301716708814056658493728907477488119455829287232177243936551634934537030994669935207152102153987946690174780233504357425450403114692786845892025728135619030274167031666788746062418921751667892722983628448944512557846759431754021569625503271472882140518432819707247895131008921352816648579984689098558684971527266879538677633235103665675075422978022284422506051022431104232259469585208102658831537146680307009631735638413120271712925233437461833028861582538362330450725814782698162840313244095296565996694809018025837891498368021328645882020198960683790460895028748379560166263025260151854116179857868362628429796470148894502046599108082647792189140665110143117702715888713059849875654953156937103208107670812493556573284136040280698782914211235468220567675584121920172370335670667116345940219313950590039056959737633459156961796494370179639668185417601356570402362116500682707095742221120588870655515987682712690358293114564755381655211496086159094094170668303689321621289270645207012829679009773240074541096806740974734255702558668530809214580067330498017157591839594173554950139564946418053506403052140310537003973235559734117029411338300449865829141393760046312513266863050527051885679526697380076589837605046023953363447526124522983127020737335522148601287959157317995159033172236614427137708133006517724361561293620668588703397869336566446328754773780591032343724277314974321765387471240752207004887818057358844853268833602894065879467471924006341968289616394170462026146435176484061744191520595959933190570759260510918761234859020780053191167752091057269622442983663417831219135088185050850048773452758321506797413017657092221421206330710619348177972551593822229375384057001772154750451786643960014902329347418740799081333846297214511299651448885108713952093491459423080478177679566934846803972852492692259578949095427395563701289993068401452400913259686537254005688533932846132203045144623902473564738262616573444482309401331991555278260446662635123315349034640464347329241466282187027858362019299460083554598943979981393554291509173117229010522224663252241010985307582523719796352113179825362044345770993431068771821349351625319636942862944451523306058531465189071805271440856960787391375184793696108326479575181135577096870588384797595937709587287929767919832848064228427869574407693284378314168697189946808663788238963036496382771107520960310526704998721563694632822510495792979052649654989729546087333528512116543177138594781035664669282)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4697647409290769840685207309672042527388671666304812911325402532519881943707016388241197373237388149304440475,35534340881450715695467420133579733229557363570395926193539328080254455696607859902618335172523106303025025907634144662795967,4842033775194063652212081568910383658695487082253244253014893130136677352990768395104779667918353853193174030061861451457,265863855375888514799546379110627948227,265862475864986438501787129623377098437,315253781110046609693845244156586925864344284504853514713572470921925564420659902860696377347622929854563710501238476,335777762953833496654472013718861449895354443105478890986155726548625356457876525347390817205798846005667152720338892913880708813,11182440458981516571764857202386898438714485014882857268943,4035080688291904717944059781309844378251854857925966436590284849912505655834958709872466717874290079522997941173895050963,60127387766419421403766570708665820649850225996272490867409539455707525395268117019148634124843331653006250227416,335792636713128814171512525182559779907163714031045415572383730193585010152175176189184293381871187745023701356713097398331750108,1756052341588495105219370949836877726822598167642346115538011774739363020574437878492870227678,1350341463574626006983213660260704442922719,246420513906124101665739573213634411275916466518597012121226953291813001970539908493813791946616664597292336246808495429668419296,2750661649166863763775191498731454555057574340496686118524284575726342416513978707816707888294022260827250930076618446158241850308321,14117814964212909890704627625735909,164840985450639874884504269601384445670,1655298956819151119749124970793101090406752535816976104,1419778165224936507534007016784245625828366721369488003099943766081170530946454117733564067606430389921597914888941775680174836266730,315253781110046607233121376208439088407436150650427421626369895720993247021404386766116333920664923695203222091314924,329669314529129430118718044039682733805,315253781110046610514064265950215547401108642335071869776756028984904105010201772532896727626736652009275617922103025,25151386339672239304205425986221815,22717497187234038727180384435713785,3733773452382399229272198526714,1350382671670805644936888176439630699968252,780530556344471548024779993091402366808262503381990082459300234071408943267828705076275344693381643186492533638248535238944379034370753800812285,20121764755394048681297772298385150,2582558974853501826611980240138910728113002629047078711059279131410229767052529280977439267846718689202797490540067796738,38483127576909986234511886744194224659110858233694755424501690631848952232875067626843730846837768798789221594883,9220421154324872849182576118046037529794738710496341178122,33551172975079969898616155613344246301642483111659208338770176290872923831497788548776270890411323447485139725972449758656267,38483127576909986234511886744680077173032878499891499701526677366017408340199666918646029465405261262987873859341,4496487189458531811587967268622,77715935095823977260756054841985542225608724601838500070913092658539054256423994153555675478528317952526274115343,4697647409290769804017564299917347506445254514206330662944343627578561763630276470868015445838044731111749393,1959755939221943713846215828794547156876707827033778575691427177506363553889969408659960641298,4697647409290769804017564299939579587578819210560807446662748529842459183937369819608750574993048204415710995,11196324479650071748974093498370396093602871060,315253781110046607233121376208439088407436150650427436437517898704947409990849496105921842117991751995417255263450901,315253781110046607233121376215901183446123994790026819683217168482010428572200001795897393969760619402654693768410902,285803329859308731454970132010616600343,265862394982975929846273871699486717720,265862476112614344157807662307259987737,4697647409290769804017564299917347506997569464893921310676394946492541718899037014821957132850257745621923610,60279896261587841362602228727242443716983498045745299694508371124497865142344953707846650598005427816669244405532,1077387221388801527875276783345178799371605732952803911948513419131396340512448863665047975137448483632925,360143294329048148640635467485128078815979334558245235999852297607437575302685676530148502949373081542512948833402089732527208222,95279608928768498771035496773389607368691510954471674713390331359774478484136693040683981918727062803437207364092321373670307182313008641823,22123733201684182327888306349448162250546493219,11240887867719331390566925671824404297684924197,3070233960267755428203212355366,34234252704541965284840356221662586393528105018234697907198736732442965801,1654200542771770800905948948536987643061895659524754753449633212067889873803214475464737830698,24421279056166142626007520176191275,8544970859094555263916752203183373586390925101394270724157526630959330883799402497166914630465324,201928777193819677844964471256956499388223132171562182393602972904329204479619720181987117,34239015205648204109710515800618798,22799151749705249625317774891726646,1747904197683157160874297167083240214178392294067682370535467212941945495375384531668136638264,1719258307904840699308101621020298294859017011623842063480994176914569904225714654040579615958517348272875947387367157910006715758396,16771510771966699408079797029424180265311024957,2047303559327061805991763859557899753469758,2047303559976158340475131857231378821461823,3070196483567347374698796463936,206039913258080851337283297170667386689,137394981743311305111950855961908261745265096832836,330343664192582437189826681107819312965,2047306222246104522060734563450076187637575,3733780709922228020913471469384,164841635131449407976021754273920563017,6081325476449137766839818548810878066797794054256891901783,200733873755765235413449603333679953752,1393961417435840383887728141185312791476058,329669314529129426577015239489002944348,164840823191363045671140878022837286749,2417977840036406456067966440089330254969201175732768978908296002434710034082693398237631507177276149725338175609972024976876421363551,2918212768253177384254141023109447886192905314963080460128,167502849738763345167534103625601890148,164841634408475500071885062327316526950,20122269863944886488450469265684329,2582558974853501819892746013605498096258609886862351409413923214136421529699289244980386645884792195068113482302311479146,167502848887026747331376051879168194411,2528848073637198575008166793668584491098753147496557916292136262062874470455577491393362845195087044307383586446760931791341625653101,131521800789640360713977493405286040363817321094386179707381536269190857558298045149400820223603914608,18821680062282779122575656743974928879732696758987552717453860053274231050667942852477,21852807458204577814449782359038160713232493300730119797363813578201541747160098849617206660957690191505324799941380698597920746430904207,167502849738725865072925140558627518352,2661936218954997688267930674487290704454708782035958105358278868165031615932728408026812140475080155230218118399342862260314925283233,1350324847737791926323705050947136338573219,173312599015423072653057709928161070581502846752256571172594374938579636932290758310048906011678533176074690138966870270597511088,6081520031912474693191606529263535114366543961057111685055,90618766584442898888220637100442268531141326452674,2613619158201428833737609574023864626395076,492563560582507900139722513143016672550048272013054520447004481457993596571479460405053236981732928761600549388302304,610769579171691337776726515580761790470981496103108988594146321324990196412525014020490451438007828900148324721604579,4697647409290769804017564299917347506887141523345272290077438852428484028412355415249226382759392764928047084,39665940686389769438921372212413738538232424974865421583346764574879775103984517292078270454683686075997006096541271795546102,21156323121999886798468960099130961562647972047508003986577233332725202415620334045458055790133291487460767988161792606058491,720756019404674906158651268397030857801095972354537984085466136156991395414058869641277787907213590350001849206316146629977327807244892058311089963269634047]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 18272305038081961654698501809178672565232048843758408547506666338135048938348903708489131652105261965061293801467328707465374849644815773005440723112833454233720385063506278966723514250488764763369626542004574345788581756486742594695879203819573363217367047512595668322175741493617781564327842765724458842899590686635321335056896264187231246132113495248035882323812246259176246556555464553147333309664150178933866406312263271311901354272719573285415214964310510481708813245453602235383174053418833670663510684271878668801189339267465046312855630125531370319472827754698745802933525133293717594679079439988113964868980826157378681391953799399886652534683466195574212758430780590622848962376771796291459348689149392715529076304110903090244335688744401841171202296163865303704033189765126867081434546096040523156880450923736876129253709179323560133316710505589729276836279943813545561634478214025399620844402287927923414905661242362053399394444759522530023107015384428089800047756942884467069131455119108773022255802862574644572020800227495928886536976261717251251135037364079067746867406330024535180932602703788315427748660843415036004005580375983579500874773000797456274857217144771444837215679750881922353726656501798503023577258532078825912440286117118162912160660412400418907174441709147661599993498875754814417573823596708562524526087433347099581782094762925408891577019800258162414802728942037613227308608437524062198785540097722978361555345462764774082966659573619884459183113275877093471851332220363405391609125581807432395058078840348863025791463947859845374527978448594814626577233091510119263123974466046098464199777079940092090964471286028278589178936728819220743923116549893923446184441204629467248145413228375924064059200039330712338705270203344877094984760378218894649102952942267480280097372293968245158831809902313007557758617016473903665562360657886769009625552947701601868132426543830126805246507289228703023962003136603501841096998240947757653061579312846901022235681481590707088563197054497812801347451260113911261268988310683728484967550775653722695880496709670565297778764174120500317659111686073661420501522131396268448145831003940258153898067129667108781263896640881416363977616460085257732397422329794433703046930933153181368198192982593111658483796377237310087540588970883367128443652652784742197992131546305408762043804562685071910400413623897960231209354528866443009724285177020942567338353775075051700237912811062561034402188641754664374135609294635615940686236060753396183007246392516598420996540037690226227069525056452955067800918399137978362767553706759990448650117613319308922217789360444667715012769688828427680549049910221411597701951504733486703431319262003727629221230957464590360194996377503683884544801561539877948779052094978046650366840914031875976759004659351154732965951901180237450559331968272718446903173705835712519468528086320138260785553236972230575295025413244270910842118242924767224206865592860542153429910876984575754509815890845224733520046891650869247658521258170104041862121801371578338954458898116744390648515633751627940442609326152544197784303887887394764726927360833298202065190483046004203589609306542006717237802773184739217253597304)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [4697647409290769804017564299917354746211705628129115695842082788730915787642698619802898784984382364757113095,1287211000938248194192015269913801671556442159471901050,20446392242938604974737231347923325,6179764393821856036697713777453523436314332531910802979237,56670333084576338892321405403632952196705239895237229052285974491843450969456976909626670392540941405493909371302,2582558974853501806453730313899535002315945948678253688286920612416666566609788958585543593426257144542009202957141260767,92085353412414586441376878132002128659173420087779,49820327214495149250480565431575726525810193211457140393359848,8807608128689141544258894225789593607876852979503383245095681240885572394644846356537845056795988710037502459,74560961972460915141279523963960764681967425252094856815909386755458697934091934090903989976118542500602675575295]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2217647956203866153668674498008520670008682790594555767996830570124674300696480837993317514583029354752473940504167931651748783100652168182428181004260049519076715093038056537223041490466101401674736430226827332928397734016974452821816624823503486252549148757792159370388943896519074956306248571743421316308088378710874524414624785242742937266555774380494835611517073496908568526035084326975869041118297434650650220212271262890679505743974605077100519452971438827496553599910962509252114840988013423385054179911993729295868608185165858382035242008178838406273793246474022348700324976901902725875926507980009823193033003410039750555143500515762171641266850374915381337436626983277415507672851577563960226826143878100733292407585414711704910873591814067598566383431595544797037909352738938663432532317837435863988912466931429802598904726303847907681025934058117527340895047474136010248402741392491216201479697124775994754704510870038306836631994875514178337949705472638677158485275172362808252754800309985697067743209312158089389456235403713564065614732488038977099899871706542021887274037534853497511935556990804424195159356599819383469191637918757450863750344936478699217355169075650591643982732481607823206786133940225125630488510589133444698142474360896295749147065538420472711109958940304061796578138516048159760679422767885771852072859445429242569126602156036816545706313016904318074974007419358879505644390160298587353042404856055594612915300124382757029042386249145299261327004726260203820251954613522155328254824395019657517942990815933511158332932557671062759981508734538698221802143064510644035417153044682087643337165791296539383463922095604295538931088112594538670901077552104787156515814576739419599932233535022611338409837224167846951680855287817799383737839164459986440644151919414531819976810935843325589318982294525363108324797144416501118161217323714889247430620778340080879802645000638401134345902075600360192638306834171749336300240653245041279870520974900259156748369330327751729226672884983298807887752647692311691694543378071883351426738509620111584513691818807419071016192547257799809127600923728791261690801818377378537914549308467600189925496703855389320340869371420839389612095814992071674099117804733628492536836402725642282567492273422496497112543331258618176541104416917269105564325454380522722135571482280218874631765076399346530028384674519076510123014131707828474531199377788336297517008059714439287102592764705132139193664988321861811780194158445605291490545641424097574211620659678915808880062154121362803502028446515143907675647940402589832409220439933791132177113679452635269841400691153105217658093013457861411358414872464161655901280037417639453813346427545776701890034580234313317064196601617636483841681630023057789648828282295902040033018827302733261382997793899517989245)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [573443287266939673341987829579755218043421097183729943340097639788550465064693548973812853106073667746360,11630822729522679869714891693759078579430114808593367229204753295609085480687469691593006428875873509869748242739027904658283638881892923,19554609996348828022038472472083006,573443287266939673341987829576135831494201849976934527026709312232522761126554777432087804151306171562559,3675935692758930265552288918200469263087586774487190273870027899272854250746034756,1512192233668237505574645373848169919798766494242775125146984101469652703576813234254348685545635185432706572062118477164335286075556792996313675,131516994798437686508212497966940677047853380421086070517302931771245584781122470284723173792709884510,315253781110046607233121376208439088407436150650427421626369895720993247021404386766116284398225582569838902891362911,9119523940463791269840452483762371853757874615904661323424436721254924198668271875379127659572439791660710512,164841635151291515718380830026188438132,2582558974853501806453730480850943974629418904664394484575002584628667430824354724075971308876923304059696652769384577655,90618811164142594609918086417875334550675903330946,6081520040681796820177905951265972808237761873875140983430,11630811636812560885136170392829631164582073417718973700307843950288620369538851467251002283067960252204890768132331972797215959905581706,742373051841039650900623275160706101472679112348908171,21156323121999886798468959278911878644509965183759057952447133546503891544161526874805945306321880758756102747623788575308432,3733810924949907868757052734114,9990375891567519611970490253767465050294035412138339384691219075666294742046429089413766984187720658217258144581025678790651816517851862638715321002,41945280953721185854252756962097835,39665940686389769438946009951690765055008060630489622249842663451522603133928087264503238670596106303738990985382813980179116,21156323121999886798468959278911911246535092374081408895350667178712402439011593849386280232636607935626540014811905114880686,254556735133948095196039042850416081662,4842033775194063652212081568898161442412432400953458469368805964708702553075868901356561010614205971775193640966973143812,742385477459920635353032078991766549752401832808528748,2582558974853501806453730313899535002315945942344327776493007667991284052762782626153804699467303018056308974695399668590,39665940686389769438921372212413738538729748211281542041080375456305055811042077206101286978330443416717332079866041281395598,249914984615784381850102275802445691847,39665940686389769438921372212413738538729748211281542041080375456304982218328483531347050180141431945591694536546028234062845,500299534782526815949668891639354400014726521066312129983207836954704198548479]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 255153981925978726305926292704747995080836068626688481160500125724629674668946187190353186735174121485427459526749556810092949843481263810371241434083887889006106515100051024861398016926805804748517136128838079216498269830647208525138716256344389263650406944865197645623320931913651173494324426370426669910865953683283323089694859191500132781859921281180007932604677612929222185869948330460191116253133875350949477696557966537389932711291990619539427422397045428236755642001372243884266351404709231419279665821979633178980722870556226121628254293763840902378711082177115708104466417548387035931677193620842162383262930145876585513095097991398282898721043104969986505234966720338395912212461249289703710188334122611638546929436276566470996008097946109894405971016926913652574042036927702526676646927864453829390089183574039580770587739042460088035281649739917960407392412657617577053736496497139452978883779739457678500867041158408709153412700355019590630285393635641860649134953314992675872310730323606082608992207807604758118426176847386792942112011684065946352438987359344969125057417548762721796779358986734643891141974973708387029987816025671493060661978869878580659003178768402946254409513277947731304532519975853144217169652736310771034948073135395432701527131113684758367169157982742135526481178883497671385422469701495499847243350642627936448266977420703794379994640091297301615079006066300801862000611499636052144466865282980608817097896206394848052859627370451488798457067263401858488852937185594366135716589677550797578757035467534869693267921046154373944471220287945479910775881234841550992917835354310181774308414291810177621896322224266973103762932231188528099114263867635778424636004656364242242969502689110252825405831705838321099082581946879042139347955790995535320966187792577254004395303580631016675163233808061184332780243394704190418457531084239260387189864951189631146078905506403699899959928374811242163506222213898156556051329175412050164559590676763357166253019178032519265494743695109319468141194690807232627238233408926513829307173283810528675724236351749966370091269611892176680544704962548613296329571982229531312908010995909923250163412682322963618206160970857262551526795396957956363628766600484897487900962945560188250452574033164947002225497764387143458368323091403272288223688444836423704628230533958482673543434619512495070693520808862133542725753315937229334946927073633705723613399834431027459942306679516644953738354761678886561918572968508453273200613747874515464877365313094036900756312611110821526111374959062786288294763163832776334014560803857074940844746804830591498738303009401001596759038310818023007661634461157093101996114728493741095527572573681010142316683690265434270897567250741216629836213302977283705825903076284278481273013544969449525341706862288484596064478069687762585583046419898631010177256424562701838097718483001768394661681653101615576905015609343800625859764)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2582558974853501806453730380726551665836803268320484484295735739466310680487194313128348292632946449911786956627747388513,72151925790221447530568861497911236322111374059612198041978044480847851200558079402576168120455149107142568557993,2582558974853501806453730480850947456377926281664382471111489130343417047128981555843237927190449560147618894572085689771,2582558974853501806453730480850943974629470791280838149220124590065404947285706788686568959914540781216169766218448879043,173312599015423072653057709928161070581502846752263981865311603853134110102843484661385465309503819340189875570752556855837441510,111396413597695228159980962169624591406991412293848721333617374226008968233271586684255949882306711649357241974990000354521275254273759188960746114308162853445837638258100220815928296676113919]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 6912208910323662126704046812972610836318227023059606444706335227309035959992884116425058185999568244963905054859596839426300605665422901821442128233542882595229219261647981640852128746620212450290582117090587710452370195325369635856944626079700346616724894550432860711228166376033966088660605178521571240064447109144277589957146896223762532059173978379623146814841771497611972171087665778029833716009124966886687000461739563713640425889911815467807788736166758242917926380804659572017445245501401735986810545178677325315658548315094626937798272773751923697714449066163293310224932800253832748364270368264130690776403830547331718304538904862591962832228069449825575484493375385338029629326863044203135038486897410585260392664979898304047812742513189774871421015884818932398479434310912655899133291938677973412170480576072795047506125141239470818922616079345753084919966964510943233975570978907216665088273630157011796042384687414033425922640983807698282100825090708341720897186977526503330717029422046903675638074757104225867590427771444664248156756515868615715165794185901682643767395493782515290573649587999378800871991368292654348670350163250849128349236447318064926400553926746095849516517560439069129039380885113440912128217981058883594592424241925891513755750898388778339099936649279212406079661893948536265766609797319643165991474886732196693229283063251005029499979646563810117222452678805202295849015642745896035995578184083502103468243254092194513052317045217855758228236351637717565565255987746369293216042580632914559982068761677331054323011690947563684518754160285985132023603845244001545093242639981994711568833282669749009299528121177976140043608774473693637057718323134156847921911775827785627155060790709290529362227588189451437819921004035800748205753160951307144752571297061680786898850027721334782521157111923481505668420882451874978262139676370183171974089881104556854241634102317437790365257083196886563597632983464221882012735601083359240094982704433414364095317136801746383373114441078800730437023258057322511456078528420244437397006471403691140755755373503852678787884064450800106932654254580043956485066914691710999854226736769589478696856549687152179591411857073473599180796223897479396293940658228522716587044659705999042813189050651908267215932905961154532372363712040546605293754587061571299529264282715773736536738454766640229880212169836859761876608155242208134970201323131757386418859886290879816257296300140422884521829906684787226375946786251541927096121461363521994749212250464020620404325479970726910155895020041278273448095834618279883342407643952983720032186439057283101960141145370974854302406943065855945864815479354020778394108693926432760126745149566019392949004730922767677543933940070199926826955211288210065823097011423981321330276)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1075147476646623723664415799046580809141882783234396539267500601681507078748557025287705009693311409176523,38483127576909986234511887739994401720713955050673365710336670454734719840199577769270405204074609679835682947061,72302232515518972857153788255862779452727034335092550320967981586731569955210125217968755313664769994486116892662,4852120688780340638891792101653050602739287415391379366423973962338906773423661077391068318596483316520830809814218162175]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 89756317978316526927321739428734347114926068497773961173428521065591397300028845691068652094901904858442510104211813259251894509434821034342592360187965447860569744021895665158319440114325780959175971584426173092718579863806727358681344581157836822307193647212539951567944712475270284433979858615857808825073648203010479939175246828684765741353926234073216151217704558134265035341592781914074250989375863171887018539798051999937036790266952893308477766426321035120029001222338716762055124625031575433078108890070189022206894091996405060103137028372470087377307220765100776592941983403426221156065861215831036405246923392970577589564137686757499761814957410395318602803242531101716215281207988362828020726224229831234350277952676485550051712475942495234025403029843865823236277832139396319039501580189409395289592253998607443843206483900192727019248204244759245677093910925872643294310243423130167344794360964727403035315426136793188583662314377709875281894002681560516111934424698841516397921033867110548515965821954466909565864000775595300593699228121595860039949150597945945430224410177166387639499901162750261596390905091059589070060321938896359191102382973989401971424101707885635707077973232058219925016865967663212801622354231335279919248750473212235835214979685719935750626998123158547926484730801756176466364320044948099769161037802257554543505534195370874065125777717470301236681386773756002877062945238660182635163037992162202936065507451763493032378603447635425696247116938993211781362790467361079203564325463295085774368107904739958790092597113617978445310021039867939188799642652788238911157464991590631424271422640457812938064591703253122578759126157723496248025776093297592620246439361481640950672241365007996291002147927542843284957197111778729502311543751812015794198442076817664280300369787275932194685283262329616022401970671127500602884564504593254333760099523271642064667755062105064060019098804735140118047219247413615088121202011724110374433384806839655468921313228977200655707248064047084891882843053091658842455482196940562417946204186461743859180682359411236864862267275179687699793433998098732228937836258843341599870854118436065846960322989733864299434889064751960098678246603361301781540848246802522729853711181635168621310262656945301516644322044536660712846124220274157081978919213873632965369547405730544089075108022262158958900496386391786535192857443907400045895340204141160129269166318527247559277897584506303331547955689523297430953572906339890157571070247567447994968389512461867258804268997203718246568536607554400747764999684305709523479782703717619352654938581547098385357648200979845963056488426112148761830868216461612478336234673028547992115522735751875008498867394425272135380857398550541691567836319218507908769042169641572)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1350382671670795741416574109570213889196275,2495986956859019018728628863222,167502849402006174387283647403601477884,167502849639728141139584225271737270525,167502849659497702558642773173411299582,164834576139867178506437772307720814849,2582558974853501806453730313948434309536004919226232617781168510991105350361766984623613777364972764782415326205941235973,319035490681676628362543967338023108871,1393964740505928886216256491615246655176968,164841635260229030249674657597903126794,11280364529152876603538307568721428219628953109842461475086,21156343299522049837307708557059837026708338305146747155047704938232666634516962125929452199693548335794467805621612582125845,265865153430296107435435792142007025946,315253781110046607233121376208439088407436150650427421626369895720993247021404386766116284398225582731986081662746909,573443287266939672347219895480303792187821350201660578573730908710993605821235548535895855727777545732384,164840823181438968747479504524253315361,591101042417909509739040548971693528450531157428232723408517099587313454851617918254395271741549293119220606837047587,38483127576909986167721547670937333692305336526582854978703046518311984555747686363694439357086419095315649413413,187014301461433812982160517429322234694748701170394468277344331928601646581758340993499430,4697647409290769840685207309672041622763068880978939452950316188784280113047638974041759451144450947504259396,26045802201079683912907498584437948582505752951076282471704377846411687209057869381957,315253781110046607233121376215901183446135755476404935296905792385391147016002982040855276911917487313252929952137542,32453915531416555043027917252084039,329669314529129426134077164949878620569,1393961418733914588847076525951551950766503,1393961418734241405017448208617696999653801,1629756111055756967872163311815665288462663962828434950275378362219248191004824425990059475372,492563560582507900139889395280330949033499339441223109704281721578827919140210280068869446184172334436735295145755057,4317514268707660344940683710936692063470797590005335619927014585089245518461245053160811020766403316902468940561503076787,8544970859094555263897754621763736667700663979153192212935686501168979853795652222070121000616374,573443287266939673341987829568896065043074760343056252963866421459282765513737887959087513860715520836023,573443287266939673341987829568896065043074760343056226020717960365104625054991691771691510462717542646200,73354379592601650143272722482528184778799587074874753811976394752610463148158563912454472479804465963155677364665,573443287266939673341987829568896065043074760343056226020717960386888678956437860245619427535446979232186,573443287266939673341987829568896065043074760343056252963866153834002177236069896078671097598941593715131,5295944886576528052737536110835510134491124394101206459593875999016475623508006486208344976882823915234660236127939707324,21156323121999886798468958731498451091919924461083889141142889413076921440631789218018892509284675921206429459444915524190653,6899417280185402046598691240898246413981110562178532725501478002403168567170737884719648333771152677180391870,4697647409290769804017564299828400184771355165767073021165232717686781169418646965614731354812464913050616256,898207642014577191030377858881672827409719672853050402975611049159376671278920197263231348843457145848259,573443287266939673341987829568896506930097066133528762386061968320474089241888514137918241297586387534276,38483127576909986234511886744194224659110858233694753616426671625292495809091326942958018951781324051742583800262,4697647409290769844759279262341011986048471543525238993483381467419808561275026368271613965430807663139209671,60279896261587841362602228727242443716983498045745299694508371124497642118554097877427049331089104948088189075914,610769579171691337776926764365379375783795335676874147597781781833408395465617980711081326729152711237342417165337035,4697647409290769844759279262341011986048579404705475857076509548875135916791746290688920204432614788033528269,4697647409290769804017564299828396564832868436730316824279991532208124051863983142515255324602529428107542990,463012055935212040730513233063431656434346047286202693103817047309147638404314421008536441731137066282548372011336143,2582558974853501806453730313899533012233768833649923155193462355431747427036393836006795283041807701795643454043587723728,573443287266939673341987829579754334336809267986483433847343609915586429249555094727657781251385113821649,463012055935212040730513233063431656434346047286202699686237133704679823864185309098827652855983654428221421457097170,38483127576909986234511886744194224659110858233694753616500231411254058474292527681410678038904451695165344694739,12388500744503645983634472505086507074640172287045640657002699156351144410096114115969156135988913441538897157425437214525333634542382787987664650710,4697647409290769804017564299924758200598329759852380833117994878531093307431118700335141824348417380814275032,4697647409290769804017564299828396564832976299555656216444121081262241321465706824884578102950350035477447146,38483127576909986234511886744194269135034363894427002173924207104846680086868679947774455646343379328404614660596,38483127576909986234511886744194224659110858233701337844686204790766038192948934204283994735959676152922526302715,338309296501715663567444781848163205629,6394106317573956376570701982488732723491114510805848257390077545352782974366496757174577101661440199915255412606108544050857662619135473749418164735]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 4678908764035890390873720400858957174446170761571297702999476017822309253818464339145281348314923367239555699715760072089810266336510532055927059709302578552676443188658746218652568099105787949021195610298032094631502447645427356448785415385903409306682880087865808201785754543865696767596033920574775917029642126678157330748184978914765353004001521758082934733375642882570161503004966061024503690705910368925107422640364803452864655097274188779537639363630804455359631382702921037910678258352219331332717690315012770959700366978203524411418048626152706638813192360245143270827841722008313538430142203432385176907298463526432546117877122955699454432581988681617610595325756878597669673469124656760472839617779731039405865916240980632845918425435693005460920667794320281094460953841691577767000420140146472916264630405528136794101726810285483958971348731239536186615216324473467508977741653660676343007291171094957305662093224363235570879162983998855800797125972031208637196706575077099551007730492448704846268244729556467080891120204778291319344755216543195940352017698205707307658181428417763205196008802597907553154938895493271428959379223074931335196452800205955140284649696876451310375108544871003510239057323337253387362602374467083108862309757699220195509573248517300300447305846328649891379131148943957054145650637491913658879672511713690102822905927573911563272406241894603280673536718204868348581728285735663787452676704339561447180508890604430911949933632529709071460733860625437708604650979040522268833492309529341597031782519757456416783409808721948251636989051046645772614909283179365636878955887909878693928008014550452099899880664436404670496012828214055996181096259017843529077484060340744388274862464565563998817229915822425360926707790336888331872745173741762282925286333390971105700085898249220710004416182305914109855182417478745257729800516773313980552676255795608949171210793590717927065727583317830176355602668718889847627205059998934549589923011206872019883821936955564750931903654079087411910771553370146556864313184804823666211222610991923225293860395437866884684106795300352649454830390519930502974393784545855466382522333944712017959672801503936980272707699996476166040050621208465566700436926610060105629002028681884831448206377780359795423673538825554950233650016125894549215844074622698991893045491212911171472383407715723520839602054683630699433355626735774822060199500073966788983608284951710939410656957241547134252341154456113151543299757856779106129455711220908677236588359954074468559625581631709118153068013943292429792077143439976073859714154764776538771799300196396332502961722490682740593493350769714504405751810919127957092451027475635063911826920727100978149190043881942829286356612904541781223656983095422699612963427634402300103155431691296159327893838914916933985268044083165988707819892991967435146071564606020337366779634376488160990818926071091790538597890592092254428596833859575851917226295921441431340375978195447108205320361183344305317366776872364987902596171522349675673265111262408681422668048614466133222155362955739430879821613)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [70000401277702596843504373727997355259139157847158339881018948515937453053990409623343324490316760017,70000401277702596843504373726671882939830069237286690122189687019914777811602216843611122122478437355,315254081778556851108487077907619189090298575503513232148036100418527537474061104209472777020916834976411662531281919]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1020900089886183773882386319952386400648946275772499935021969858504318109464692830195462058402037017090018959836142447138796925955642028083193093157273157424471243029307871931306043854247711969662427036337898934743792987602181207708191330330227576221480387842620476834988783786813695619758882842189881346548737007461878533086339672774784087895099936981974249502078922356861860155024414523847443615493810084612550471157934817124421193406533759330584948623944674006983831324296547405803841876529298999006409047272723527714019969740511048504399256868104392117067732892816056280670498921296044736185020273345725527849385928579800522220359041983684648611390437081495925477403313842885256239947166397465020519770061414508306979937643438353220917725381644722948674294312837578698671885601685326792784382933773444947001578192762440535895101680773438002113448289120738591934678748142321797918050996367477552282488341314302489972857754987640069469670390820794001851228455483027201753675485807129758590533699588086909060900043955136995288825858000317027083610930247595801814731666666365047557857949469951647947617967369620065267228465796663920791708811068813594914056416716989297372644699906042739425477567944904892473629599001601067418782051065313041271561065259571883108933159492315057520409708516753948898997530287358925609841275969751089336882361891907727591918451920265858664765560685071106929848119917582442607699804742361015830855423905573224814442899498418549506015313020802280482786467432069862614372733491601817165586692315892382510679638277417230623658740235472470644808857732471929929931456856022184021144357536451674580024618904916564322793202696717341760742414829110006234195537296386195234191079815731401519532142238646663945039016420247970551253312246187074616888997234527371332263907169128701172136451603348923319052821690066407012529236319084616503128736385772250277586016825935326749362460382941051573035702175277952133198999762164906344458586889083219857879677894736052840565783834645228786700910537431441151602667979496451354313126921552317581679745420543997862254299101324018259910518544732248681293199413141831432851998285018287157743969228104852810395462034482070286177473174082411601450245038181937192807864364242933864167460760198272322809711525054830050908840611685449930136788516097958061385976144656630472548410752875237541357340907995081447769909650226226018291407136679392802945713237487830190429539626147004281957752444927346313336841912508880023989668107803684712551773679814361031870684092679826555043753817989155123994653862516169873290965769818749753509549603377506297024944702171341878823424808826153300581219641064754795415057973403942758246214909473790282152939716670623738971857961847525491266059482672396120238488983064692756662465033378772247068589881409553902380478737941172)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [8544970859094555278748092495931626335428279047355893642019003039078483358844990905697514836575240]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 9 s26 17408 (Replay.Compact.unpack 9 17408 6049427942315487244492007330061496556757978957)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 119866438838301198389879955661203345912467310306569652549153615898483590496264 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))) 17416
  rw [show get s27 17416 = 119866438838301198389879955661203345912467310306569652549153615898483590496264 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 119866438838301198389879955661203345912467310306569652549153615898483590496264)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b27 : f 27 = true)
    (b32 : f 32 = true)
    (b38 : f 38 = false)
    (b42 : f 42 = true)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b96 : f 96 = true)
    (b106 : f 106 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b128 : f 128 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 257 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 119866438838301198389879955661203345912467310306569652549153615898483590496264 < 2^257 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 257, (119866438838301198389879955661203345912467310306569652549153615898483590496264 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=41 ∨ z.val=55 ∨ z.val=65 ∨ z.val=76 ∨ z.val=85 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=131 ∨ z.val=145 ∨ z.val=155 ∨ z.val=168 ∨ z.val=193 ∨ z.val=212 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=248 ∨ z.val=251 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b20,b27,b32,b38,b42,b48,b49,b56,b61,b65,b72,b77,b84,b96,b106,b112,b113,b120,b124,b125,b128] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have incl : ([0, 12, 48, 31, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,31] : List Nat) := (show ([0, 12, 48, 31, 60]:List Nat) ⊆ [0,12,48,60,31] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 31, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 31, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 31, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 31, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 31]:List Nat) ⊆ [0, 12, 48, 31, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b27 : total t p u 27 = true := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b32 : total t p u 32 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 0) (portPin (p:=p) (d:=u) (t:=t) hp 31 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b42 : total t p u 42 = true := by
    have eq : total t p u 42 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b106 : total t p u 106 = false := by
    have eq : total t p u 106 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b128 : total t p u 128 = false := by
    have eq : total t p u 128 = true ↔ (∃ i, q i = (fun h : Fin 6 => (63 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 63 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 63 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  exact block27 (total t p u) result b1 b8 b13 b20 b27 b32 b38 b42 b48 b49 b56 b61 b65 b72 b77 b84 b96 b106 b112 b113 b120 b124 b125 b128
