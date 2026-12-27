import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72018749874179)))) (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 8246941245443))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 12645390409731) (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535)))) (.fork (.fork (leaf 4210951) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134926082057))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 663578176264681548157429039108)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4342029) (leaf 4374797))))) (.fork (.fork (.fork (leaf 43433863536647) (leaf 668530539777937239348428750854)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 15944596496389)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (leaf 17044108140551)) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106112023) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4342039) (leaf 4374807)))) (.fork (.fork (leaf 18143619768341) (.fork (leaf 31337759301653) (leaf 693292364427837485998026162184))) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85216110829595) (leaf 85218258313243))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 15944730714125) (.fork (leaf 17044242358287) (leaf 34636696870935)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52228882915351) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 29139809902597))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29140078338053) (leaf 723006552590849304252500951044)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4358437) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 727958917284696619459513999394) (leaf 727958915513773156287776047110))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 3, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 4374823) (leaf 92911484330021)))) (.fork (.fork (leaf 92911484329993) (leaf 92915779313703)) (.fork (leaf 57727112224777) (.fork (leaf 92915779313701) (leaf 732891937394506634678946267144))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 52, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 58827831877675) (.fork (leaf 737863646672391243276268879882) (leaf 4358443)))) (.fork (.fork (leaf 742816011366238556284191539212) (.fork (leaf 742816011366238554634722770956) (leaf 742816011366238556284191588364))) (.fork (leaf 742816011366184511439194325004) (.fork (leaf 742816011366238556284191588388) (leaf 742816009595297080363077369868))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4358445) (leaf 4374829)))) (.fork (.fork (leaf 34637770743823) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295)))) (.fork (.fork (leaf 4374831) (.fork (leaf 35737416622125) (leaf 35737416605737))) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 4210995) (leaf 4243763))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 64324987297813)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685))))) (.fork (.fork (.fork (leaf 4358453) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 32439015923739) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738222026805) (leaf 35738222026797)) (.fork (leaf 68723839311931) (.fork (leaf 35738221977645) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 35738356244527) (leaf 69823350956091))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106107234672701) (leaf 106107234672697)))) (.fork (.fork (leaf 106107234672689) (.fork (leaf 106107234672673) (leaf 106111529656383))) (.fork (leaf 106107234656313) (.fork (leaf 106107234656305) (leaf 106107234656289))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 24, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106111529656381) (leaf 106107234623537)) (.fork (leaf 106107234623521) (.fork (leaf 106111529656377) (leaf 106107234557985)))) (.fork (.fork (leaf 106111529656369) (leaf 106111529656353)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 802244386511778662864833232900)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (leaf 44535523123271)) (.fork (leaf 57729259987013) (.fork (leaf 57729259986953) (leaf 57729796874309))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57729259970569) (leaf 110507965620293)) (.fork (leaf 57729796874249) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115309177476872504115208) (.fork (leaf 66527500640329) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58829979639883) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4391243) (leaf 52232238784527)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)) (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4292943) (leaf 4342095)) (.fork (leaf 50033618231379) (.fork (leaf 63227757764691) (leaf 63228026216531)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [39, 45, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4243795)) (.fork (leaf 4342099) (.fork (leaf 51132995624981) (leaf 64327135158341)))) (.fork (.fork (leaf 46734814781461) (leaf 51132995510293)) (.fork (leaf 64327135043605) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 66528305946709) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 52232641470487))) (.fork (leaf 47834326425623) (.fork (leaf 65426781003799) (leaf 65427317907479))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 66528440164439) (leaf 4211031)) (.fork (leaf 4342103) (.fork (leaf 4391255) (leaf 48934106603593))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 51133398278171))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 68725718605909)))) (.fork (.fork (leaf 68725718556701) (leaf 52232909938767)) (.fork (leaf 69825364451407) (.fork (leaf 69825364418639) (leaf 69825364353055))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4325727) (leaf 4391263)))) (.fork (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 876496006111077417330701516834))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 57731139264581)))) (.fork (.fork (leaf 55531981545509) (leaf 65427989127267)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4211047) (leaf 66527500755017))))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66527500509225)))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 58830516477995)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68726792478765) (leaf 68726792429613)) (.fork (leaf 901291679798411096616602468428) (.fork (leaf 4227437) (leaf 69826438324303)))) (.fork (.fork (leaf 69826438324271) (leaf 61030076637231)) (.fork (leaf 69826438291535) (.fork (leaf 69826438094895) (leaf 4334095))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 65428660183123) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 63228563054643) (.fork (leaf 66528440393843) (leaf 68727597867123))) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867109))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [57, 58, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528305913909) (leaf 68727329169461)))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975162455)) (.fork (leaf 926053502972486242928262037558) (.fork (leaf 4260215) (leaf 4325751)))) (.fork (.fork (leaf 70926621139061) (leaf 66528440393833)) (.fork (leaf 70926621139049) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 137997098901611))) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 137997233119347))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4391293))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69826975227967) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4358527) (.fork (leaf 70927023841345) (leaf 70927023808577)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889590849) (leaf 74225961426947)) (.fork (leaf 89619258433539) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 90718904295555) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943)))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424073) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 112709673787525)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 114912723607693) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [70, 72, 102, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4538767)))) (.fork (.fork (leaf 79724190736521) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 1000319631452539333066965942292) (leaf 4424085))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 1005271995260933923337441165334)) (.fork (leaf 4407703) (.fork (leaf 4522391) (leaf 87421711769627)))) (.fork (.fork (leaf 102815008776219) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 122606352326811) (leaf 87421577519247)))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 106113677910161)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 125905424130181) (.fork (leaf 1039938548413040041170150916132) (leaf 4424101))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 66, 114] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 86, 90, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440485) (leaf 4555173)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 101717107876007) (leaf 4456871))) (.fork (leaf 4555175) (.fork (leaf 4571559) (leaf 128104447402121))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92919940849705) (leaf 128105521160329)) (.fork (leaf 101716168089641) (.fork (leaf 128104447156265) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 1049843277800734667185996464264))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4571561) (leaf 131403384938639)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064685864255900868649226977326) (leaf 133603213631667)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1074605100974796305447552958514) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4571571) (leaf 1084509830362486425114991837238)))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4522423) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 103916399648923) (leaf 138001394393243))) (.fork (leaf 138001260109979) (.fork (leaf 139101174472891) (leaf 139101174472861))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 78, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1099366924185760434108920725564) (leaf 4424125)) (.fork (leaf 4489661) (.fork (leaf 4522429) (leaf 4555197)))) (.fork (.fork (leaf 106115691405495) (leaf 140200686117051)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 106115691421761)) (.fork (leaf 106115691388993) (.fork (leaf 106115691192385) (leaf 141300197744705)))) (.fork (.fork (leaf 106115557171265) (leaf 106115556974657)) (.fork (leaf 106115288539201) (.fork (leaf 141300197695553) (leaf 141300197498945)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86, 78, 126, 30] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 128, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 112713432342661))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125907571875973) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (.fork (leaf 4440517) (leaf 118210990497927)))) (.fork (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231))) (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4456903))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506055) (leaf 4587975)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 4424137) (leaf 4473289))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 130306960629957) (leaf 121509793800333)))) (.fork (.fork (leaf 130305886822541) (.fork (leaf 130306960629901) (leaf 1138976170883411369896294056012))) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 123709890896077) (leaf 132507057660109))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 118, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 132507191877839) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 114912858284177) (leaf 132506252353743))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 1153833264669796396540917596242)) (.fork (leaf 4522451) (.fork (leaf 4587987) (leaf 123709890961621)))) (.fork (.fork (leaf 136905641107669) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 123710025179351) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136904298930389)))) (.fork (.fork (leaf 136904298930377) (leaf 1168690358493065901385463300184)) (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4473305)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522457) (leaf 4587993)) (.fork (leaf 122610379350171) (.fork (leaf 122610245001371) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (leaf 123709890977997)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218701) (leaf 123709890863261))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890863197) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4522463)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 131407277777123)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 136905372803273))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 131407546245347) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 131407411962027) (.fork (leaf 139104396091627) (leaf 132507057873101))))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104396091597) (.fork (leaf 132507057627245) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (leaf 4506095)) (.fork (leaf 4588015) (.fork (leaf 132507192107241) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520560)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 135805995344051)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 139104664576213) (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440565) (leaf 4522485)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310421719))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995245751)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 1242968575382764907675556429942)) (.fork (leaf 4407799) (.fork (leaf 4522487) (leaf 1247920940039696207939779362936))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 140204713140467) (.fork (leaf 140204713140459) (leaf 140204713140443))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204713140411) (leaf 140204713140347)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307)))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791547) (leaf 140204578660475))))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 139105067180221)) (.fork (leaf 139104664527069) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 140204578824415) (.fork (leaf 140204310388959) (leaf 140203773386943)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 94] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 141304359002305) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141304224555201))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))) (.fork (leaf 1204243) (.fork (leaf 1220629) (leaf 1237015))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 8 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1433647)))) (.fork (.fork (leaf 1466419) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1597507) (leaf 1613893))))) (.fork (.fork (.fork (leaf 1630279) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1744981)))) (.fork (.fork (leaf 1761367) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1826911)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 22 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 24 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 41 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 42 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 44 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2105473) (leaf 110512260587561)) (.fork (leaf 111611772231721) (.fork (leaf 138000051691561) (leaf 111611906449451)))) (.fork (.fork (leaf 138002199175241) (.fork (leaf 138002333392971) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10201686040))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 19 35 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 19 36 (by decide)),⟨(uniqueC h sub rfl (by decide) 19 60 (by decide)),(uniqueC h sub rfl (by decide) 20 36 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 35 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 36 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 1 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 9663832080)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 21 0 (by decide)),(jointC h 4 1 21 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 32 1 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 42 0 (by decide)),(jointC h 4 0 47 0 (by decide))⟩,⟨(jointC h 4 1 47 0 (by decide)),⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 4 0 62 0 (by decide)),⟨(jointC h 4 1 62 0 (by decide)),(jointC h 7 0 8 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664225296) (leaf 13087408144))))) :=
  ⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 21 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109960827043856) (leaf 117657408552976)) (.fork (leaf 123154966773776) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 139647641436176) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 1204259) (.fork (leaf 11543085075) (leaf 11543928876))))) :=
  ⟨⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 47 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 62 0 (by decide)),⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 0 21 0 (by decide)),(jointC h 8 1 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 1204291) (leaf 13422977096)))) (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 16643981331))))) :=
  ⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 42 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 0 47 0 (by decide)),⟨(jointC h 8 1 47 0 (by decide)),(jointC h 8 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644202616) (leaf 16912449555)) (.fork (leaf 16912638076) (.fork (leaf 17046683667) (leaf 17046855806)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201096216))))) :=
  ⟨⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 0 61 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 8 0 62 0 (by decide)),(jointC h 8 1 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 1 (by decide)),⟨(jointC h 11 0 21 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩,⟨(jointC h 11 0 25 0 (by decide)),⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 117657945423896) (.fork (leaf 123155503644696) (leaf 136349643374616)))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) :=
  ⟨⟨⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩,⟨(jointC h 11 0 42 0 (by decide)),⟨(jointC h 11 0 47 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 61 0 (by decide)),(jointC h 11 0 62 0 (by decide))⟩,⟨(jointC h 16 0 21 0 (by decide)),⟨(jointC h 16 1 21 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13423108168) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 15033172003) (leaf 15033720928))))) :=
  ⟨⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 42 0 (by decide))⟩⟩,⟨(jointC h 16 1 42 0 (by decide)),⟨(jointC h 16 0 47 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 17046683683)))) (.fork (.fork (leaf 17046986878) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 117659287601196) (.fork (leaf 123156845821996) (leaf 136350985551916)))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 16 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 62 0 (by decide)),(jointC h 21 0 22 0 (by decide))⟩,⟨(jointC h 21 0 25 0 (by decide)),⟨(jointC h 21 0 26 0 (by decide)),(jointC h 21 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 21 0 32 1 (by decide)),(jointC h 21 0 35 0 (by decide))⟩,⟨(jointC h 21 0 42 0 (by decide)),⟨(jointC h 21 0 47 0 (by decide)),(jointC h 21 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 21 0 61 0 (by decide)),(jointC h 21 0 62 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 13087703092))))) :=
  ⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109963242962996) (leaf 117659824472116)) (.fork (leaf 123157382692916) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (leaf 139650057355316) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 123157516910646))))) :=
  ⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 47 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 62 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩,⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 17046683715) (leaf 17047249022)))) (.fork (.fork (leaf 117661166649416) (leaf 123158724870216)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 139651399532616)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 26 0 62 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩,⟨(jointC h 32 0 47 0 (by decide)),⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 32 0 62 0 (by decide)),(jointC h 32 1 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),⟨(jointC h 35 0 61 0 (by decide)),(jointC h 35 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123159664394326) (leaf 136353804124246)) (.fork (leaf 138552827412566) (.fork (leaf 139652339056726) (leaf 136354475212896)))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596))))) :=
  ⟨⟨⟨(jointC h 42 0 47 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 42 0 62 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 47 0 61 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(jointC h 59 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2301963) (leaf 2465803)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2695179)))) (.fork (.fork (leaf 3088395) (.fork (leaf 3088523) (leaf 3121163))) (.fork (leaf 3121291) (.fork (leaf 3285003) (leaf 3285131))))) :=
  ⟨⟨⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 1 59 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩⟩,⟨(endpointC h 4 1 61 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3596299)) (.fork (leaf 3596427) (.fork (leaf 3678347) (leaf 3743883)))) (.fork (.fork (leaf 3776651) (leaf 3858571)) (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563))))) (.fork (.fork (.fork (leaf 4137099) (leaf 4169867)) (.fork (leaf 18858770448) (.fork (leaf 20200947728) (leaf 20335165456)))) (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 22885302288) (.fork (leaf 23019520016) (leaf 25301221392)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 0 26 1 (by decide))⟩,⟨(endpointC h 4 1 26 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 42 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 21 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 41 0 (by decide)),⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569656848) (leaf 25703874576)) (.fork (leaf 26911834128) (.fork (leaf 28522446864) (leaf 29461970960)))) (.fork (.fork (leaf 30669930512) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 34159591440))))) :=
  ⟨⟨⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩,⟨(endpointC h 7 0 7 1 (by decide)),⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2301971) (leaf 2302099)) (.fork (leaf 2465811) (.fork (leaf 2465939) (leaf 2482195)))) (.fork (.fork (leaf 2482323) (.fork (leaf 2531347) (leaf 2531475))) (.fork (leaf 2793491) (.fork (leaf 2793619) (leaf 2810003))))) :=
  ⟨⟨⟨(endpointC h 8 0 11 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 0 21 0 (by decide)),⟨(endpointC h 8 1 21 0 (by decide)),(endpointC h 8 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 22 0 (by decide)),⟨(endpointC h 8 0 25 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩,⟨(endpointC h 8 0 41 0 (by decide)),⟨(endpointC h 8 1 41 0 (by decide)),(endpointC h 8 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088403) (leaf 3088531)) (.fork (leaf 3121171) (.fork (leaf 3121299) (leaf 3137683)))) (.fork (.fork (leaf 3285011) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3596435) (leaf 3940499))))) :=
  ⟨⟨⟨(endpointC h 8 0 59 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 0 61 0 (by decide)),⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 7 1 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071443) (leaf 4071571)) (.fork (leaf 4137107) (.fork (leaf 22482714648) (leaf 25301286936)))) (.fork (.fork (leaf 25569722392) (.fork (leaf 25703940120) (leaf 26911899672))) (.fork (leaf 29462036504) (.fork (leaf 30133125144) (leaf 30669996056))))) :=
  ⟨⟨⟨(endpointC h 8 0 55 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 59 1 (by decide)),⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 61 0 (by decide)),⟨(endpointC h 11 0 62 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩,⟨(endpointC h 11 0 26 1 (by decide)),⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (.fork (leaf 2301987) (leaf 2433059)))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 3088419))))) :=
  ⟨⟨⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩,⟨(endpointC h 11 0 59 1 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088547) (leaf 3121187)) (.fork (leaf 3121315) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (leaf 3481763) (.fork (leaf 3596451) (leaf 3678371))) (.fork (leaf 3743907) (.fork (leaf 3776675) (leaf 3858595))))) :=
  ⟨⟨⟨(endpointC h 16 1 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩,⟨(endpointC h 16 1 61 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩,⟨(endpointC h 16 1 35 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 4169891)))) (.fork (.fork (leaf 18858999852) (leaf 20335394860)) (.fork (leaf 20738048044) (.fork (leaf 22885531692) (leaf 23019749420))))) (.fork (.fork (.fork (leaf 25301450796) (leaf 25569886252)) (.fork (leaf 25704103980) (.fork (leaf 26912063532) (leaf 28522676268)))) (.fork (.fork (leaf 29462200364) (leaf 30133289004)) (.fork (leaf 32280772652) (.fork (leaf 33354514476) (leaf 33891385388)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 21 0 11 0 (by decide)),(endpointC h 21 0 22 0 (by decide))⟩,⟨(endpointC h 21 0 25 0 (by decide)),⟨(endpointC h 21 0 41 0 (by decide)),(endpointC h 21 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 21 0 59 0 (by decide)),(endpointC h 21 0 61 0 (by decide))⟩,⟨(endpointC h 21 0 62 0 (by decide)),⟨(endpointC h 21 0 7 1 (by decide)),(endpointC h 21 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 21 0 26 1 (by decide)),(endpointC h 21 0 31 1 (by decide))⟩,⟨(endpointC h 21 0 47 1 (by decide)),⟨(endpointC h 21 0 55 1 (by decide)),(endpointC h 21 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859016238) (leaf 20201193518)) (.fork (leaf 22482894894) (.fork (leaf 25301467182) (leaf 25569902638)))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774))))) :=
  ⟨⟨⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 21 0 (by decide))⟩,⟨(endpointC h 22 0 38 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859065396) (leaf 22080290868)) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 25704169524)))) (.fork (.fork (leaf 26912129076) (.fork (leaf 30670225460) (leaf 32280838196))) (.fork (leaf 33354580020) (.fork (leaf 20738129974) (leaf 22482960438))))) :=
  ⟨⟨⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 30670241846) (leaf 33354596406)))) (.fork (.fork (leaf 2302019) (leaf 2302147)) (.fork (leaf 2465859) (.fork (leaf 2465987) (leaf 2482243))))) :=
  ⟨⟨⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 1 11 0 (by decide))⟩,⟨(endpointC h 32 0 21 0 (by decide)),⟨(endpointC h 32 1 21 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482371) (leaf 2531395)) (.fork (leaf 2531523) (.fork (leaf 2629699) (leaf 2695235)))) (.fork (.fork (leaf 2744387) (.fork (leaf 2793539) (leaf 2809923))) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3121219))))) :=
  ⟨⟨⟨(endpointC h 32 1 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 1 25 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121347) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3481795) (leaf 3596355)))) (.fork (.fork (leaf 3596483) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3858627))))) :=
  ⟨⟨⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 26 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137027)))) (.fork (.fork (leaf 4137155) (.fork (leaf 4169923) (leaf 20738277448))) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 25704333384))))) :=
  ⟨⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 59 1 (by decide)),⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩⟩,⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 29462429768) (.fork (leaf 32281002056) (leaf 33354743880)))) (.fork (.fork (leaf 33891614792) (leaf 34294267976)) (.fork (leaf 20201521238) (.fork (leaf 25301794902) (leaf 25570230358))))) (.fork (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 29462544470) (.fork (leaf 30670504022) (leaf 32281116758)))) (.fork (.fork (leaf 33354858582) (leaf 34160164950)) (.fork (leaf 18859425888) (.fork (leaf 20201603168) (leaf 20738474080)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 26 1 (by decide)),⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 62 1 (by decide))⟩,⟨(endpointC h 42 0 21 0 (by decide)),⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 26 1 (by decide)),⟨(endpointC h 42 0 35 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩,⟨(endpointC h 47 0 11 0 (by decide)),⟨(endpointC h 47 0 21 0 (by decide)),(endpointC h 47 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543780448) (leaf 22483304544)) (.fork (leaf 25301876832) (.fork (leaf 25570312288) (leaf 26912489568)))) (.fork (.fork (leaf 28523102304) (leaf 29462626400)) (.fork (leaf 30670585952) (.fork (leaf 33354940512) (leaf 33891811424))))) :=
  ⟨⟨⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 38 0 (by decide))⟩,⟨(endpointC h 47 0 59 0 (by decide)),⟨(endpointC h 47 0 61 0 (by decide)),(endpointC h 47 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 19 1 (by decide)),(endpointC h 47 0 26 1 (by decide))⟩,⟨(endpointC h 47 0 35 1 (by decide)),⟨(endpointC h 47 0 55 1 (by decide)),(endpointC h 47 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859622520) (leaf 20201799800)) (.fork (leaf 20336017528) (.fork (leaf 20738670712) (leaf 21543977080)))) (.fork (.fork (leaf 22080847992) (.fork (leaf 22483501176) (leaf 24094113912))) (.fork (leaf 25570508920) (.fork (leaf 25704726648) (leaf 26912686200))))) :=
  ⟨⟨⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 21 0 (by decide))⟩,⟨(endpointC h 59 0 22 0 (by decide)),⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 35 0 (by decide)),⟨(endpointC h 59 0 38 0 (by decide)),(endpointC h 59 0 50 0 (by decide))⟩⟩,⟨(endpointC h 59 0 61 0 (by decide)),⟨(endpointC h 59 0 62 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 29462823032) (.fork (leaf 30133911672) (leaf 30670782584)))) (.fork (.fork (leaf 30939218040) (leaf 31610306680)) (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34160443512))))) :=
  ⟨⟨⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩,⟨(endpointC h 59 0 26 1 (by decide)),⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 42 1 (by decide))⟩,⟨(endpointC h 59 0 47 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17651695740) (leaf 18859655292)) (.fork (leaf 20201832572) (.fork (leaf 20336050300) (leaf 22080880764)))) (.fork (.fork (leaf 22483533948) (.fork (leaf 22886187132) (leaf 23020404860))) (.fork (leaf 25302106236) (.fork (leaf 25570541692) (leaf 25704759420))))) :=
  ⟨⟨⟨(endpointC h 61 0 2 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 21 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 38 0 (by decide)),⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 61 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 29462855804) (.fork (leaf 30133944444) (leaf 30670815356)))) (.fork (.fork (leaf 31610339452) (leaf 32281428092)) (.fork (leaf 33355169916) (.fork (leaf 18859671678) (leaf 20201848958))))) :=
  ⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 26 1 (by decide)),⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),⟨(endpointC h 62 0 11 0 (by decide)),(endpointC h 62 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080897150) (leaf 22483550334)) (.fork (leaf 25302122622) (.fork (leaf 25570558078) (leaf 26912735358)))) (.fork (.fork (leaf 28523348094) (.fork (leaf 30670831742) (leaf 30939267198))) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 33892057214))))) :=
  ⟨⟨⟨(endpointC h 62 0 35 0 (by decide)),(endpointC h 62 0 38 0 (by decide))⟩,⟨(endpointC h 62 0 59 0 (by decide)),⟨(endpointC h 62 0 61 0 (by decide)),(endpointC h 62 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 19 1 (by decide)),⟨(endpointC h 62 0 35 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩⟩,⟨(endpointC h 62 0 47 1 (by decide)),⟨(endpointC h 62 0 55 1 (by decide)),(endpointC h 62 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72018749874179)))) (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 12645390409731) (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535)))) (.fork (.fork (leaf 4210951) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134926082057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 663578176264681548157429039108)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4342029) (leaf 4374797))))) (.fork (.fork (.fork (leaf 43433863536647) (leaf 668530539777937239348428750854)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (leaf 17044108140551)) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (leaf 48934106112023) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4342039) (leaf 4374807)))) (.fork (.fork (leaf 18143619768341) (.fork (leaf 31337759301653) (leaf 693292364427837485998026162184))) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85216110829595) (leaf 85218258313243))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 15944730714125) (.fork (leaf 17044242358287) (leaf 34636696870935)))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 723006552590849304252500951044)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4358437) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 727958917284696619459513999394) (leaf 727958915513773156287776047110))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 4374823) (leaf 92911484330021)))) (.fork (.fork (leaf 92911484329993) (leaf 92915779313703)) (.fork (leaf 57727112224777) (.fork (leaf 92915779313701) (leaf 732891937394506634678946267144))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 58827831877675) (.fork (leaf 737863646672391243276268879882) (leaf 4358443)))) (.fork (.fork (leaf 742816011366238556284191539212) (.fork (leaf 742816011366238554634722770956) (leaf 742816011366238556284191588364))) (.fork (leaf 742816011366184511439194325004) (.fork (leaf 742816011366238556284191588388) (leaf 742816009595297080363077369868)))))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4358445) (leaf 4374829)))) (.fork (.fork (leaf 34637770743823) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295)))) (.fork (.fork (leaf 4374831) (.fork (leaf 35737416622125) (leaf 35737416605737))) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 4210995) (leaf 4243763))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 64324987297813)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685))))) (.fork (.fork (.fork (leaf 4358453) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 32439015923739) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 35738222026805) (leaf 35738222026797)) (.fork (leaf 68723839311931) (.fork (leaf 35738221977645) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 35738356244527) (leaf 69823350956091))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106107234672701) (leaf 106107234672697)))) (.fork (.fork (leaf 106107234672689) (.fork (leaf 106107234672673) (leaf 106111529656383))) (.fork (leaf 106107234656313) (.fork (leaf 106107234656305) (leaf 106107234656289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106111529656381) (leaf 106107234623537)) (.fork (leaf 106107234623521) (.fork (leaf 106111529656377) (leaf 106107234557985)))) (.fork (.fork (leaf 106111529656369) (leaf 106111529656353)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 802244386511778662864833232900)))))) (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (leaf 44535523123271)) (.fork (leaf 57729259987013) (.fork (leaf 57729259986953) (leaf 57729796874309))))) (.fork (.fork (.fork (leaf 57729259970569) (leaf 110507965620293)) (.fork (leaf 57729796874249) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115309177476872504115208) (.fork (leaf 66527500640329) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58829979639883) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4391243) (leaf 52232238784527)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)) (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4292943) (leaf 4342095)) (.fork (leaf 50033618231379) (.fork (leaf 63227757764691) (leaf 63228026216531)))))) (.fork (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4243795)) (.fork (leaf 4342099) (.fork (leaf 51132995624981) (leaf 64327135158341)))) (.fork (.fork (leaf 46734814781461) (leaf 51132995510293)) (.fork (leaf 64327135043605) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 66528305946709) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 52232641470487))) (.fork (leaf 47834326425623) (.fork (leaf 65426781003799) (leaf 65427317907479))))))) (.fork (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 66528440164439) (leaf 4211031)) (.fork (leaf 4342103) (.fork (leaf 4391255) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 51133398278171)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 68725718605909)))) (.fork (.fork (leaf 68725718556701) (leaf 52232909938767)) (.fork (leaf 69825364451407) (.fork (leaf 69825364418639) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4325727) (leaf 4391263)))) (.fork (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 876496006111077417330701516834))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 57731139264581)))) (.fork (.fork (leaf 55531981545509) (leaf 65427989127267)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4211047) (leaf 66527500755017))))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66527500509225)))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 58830516477995)))))) (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 68726792429613)) (.fork (leaf 901291679798411096616602468428) (.fork (leaf 4227437) (leaf 69826438324303)))) (.fork (.fork (leaf 69826438324271) (leaf 61030076637231)) (.fork (leaf 69826438291535) (.fork (leaf 69826438094895) (leaf 4334095))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 65428660183123) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 63228563054643) (.fork (leaf 66528440393843) (leaf 68727597867123))) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528305913909) (leaf 68727329169461)))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975162455)) (.fork (leaf 926053502972486242928262037558) (.fork (leaf 4260215) (leaf 4325751)))) (.fork (.fork (leaf 70926621139061) (leaf 66528440393833)) (.fork (leaf 70926621139049) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 137997098901611))) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 137997233119347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4391293))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69826975227967) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4358527) (.fork (leaf 70927023841345) (leaf 70927023808577)))))) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 74225961426947)) (.fork (leaf 89619258433539) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 90718904295555) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943)))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))))) (.fork (.fork (.fork (leaf 4424073) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 112709673787525)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 114912723607693) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4538767)))) (.fork (.fork (leaf 79724190736521) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 1000319631452539333066965942292) (leaf 4424085))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 1005271995260933923337441165334)) (.fork (leaf 4407703) (.fork (leaf 4522391) (leaf 87421711769627)))) (.fork (.fork (leaf 102815008776219) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 122606352326811) (leaf 87421577519247)))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 106113677910161)))))) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 125905424130181) (.fork (leaf 1039938548413040041170150916132) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (leaf 4555173)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 101717107876007) (leaf 4456871))) (.fork (leaf 4555175) (.fork (leaf 4571559) (leaf 128104447402121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92919940849705) (leaf 128105521160329)) (.fork (leaf 101716168089641) (.fork (leaf 128104447156265) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 1049843277800734667185996464264))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4571561) (leaf 131403384938639)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064685864255900868649226977326) (leaf 133603213631667)))))) (.fork (.fork (.fork (.fork (leaf 1074605100974796305447552958514) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4571571) (leaf 1084509830362486425114991837238)))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4522423) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 103916399648923) (leaf 138001394393243))) (.fork (leaf 138001260109979) (.fork (leaf 139101174472891) (leaf 139101174472861)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1099366924185760434108920725564) (leaf 4424125)) (.fork (leaf 4489661) (.fork (leaf 4522429) (leaf 4555197)))) (.fork (.fork (leaf 106115691405495) (leaf 140200686117051)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 106115691421761)) (.fork (leaf 106115691388993) (.fork (leaf 106115691192385) (leaf 141300197744705)))) (.fork (.fork (leaf 106115557171265) (leaf 106115556974657)) (.fork (leaf 106115288539201) (.fork (leaf 141300197695553) (leaf 141300197498945)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (.fork (leaf 4440517) (leaf 118210990497927)))) (.fork (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231))) (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4456903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506055) (leaf 4587975)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 4424137) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 130306960629957) (leaf 121509793800333)))) (.fork (.fork (leaf 130305886822541) (.fork (leaf 130306960629901) (leaf 1138976170883411369896294056012))) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 123709890896077) (leaf 132507057660109)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 132507191877839) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 114912858284177) (leaf 132506252353743))))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 1153833264669796396540917596242)) (.fork (leaf 4522451) (.fork (leaf 4587987) (leaf 123709890961621)))) (.fork (.fork (leaf 136905641107669) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 123710025179351) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136904298930389)))) (.fork (.fork (leaf 136904298930377) (leaf 1168690358493065901385463300184)) (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4473305)))))) (.fork (.fork (.fork (.fork (leaf 4522457) (leaf 4587993)) (.fork (leaf 122610379350171) (.fork (leaf 122610245001371) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (leaf 123709890977997)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 123709890863197) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4522463)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 131407277777123)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 136905372803273)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 131407546245347) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 131407411962027) (.fork (leaf 139104396091627) (leaf 132507057873101))))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104396091597) (.fork (leaf 132507057627245) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))))) (.fork (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (leaf 4506095)) (.fork (leaf 4588015) (.fork (leaf 132507192107241) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520560)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 135805995344051)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 139104664576213) (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4522485)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310421719)))))) (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995245751)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 1242968575382764907675556429942)) (.fork (leaf 4407799) (.fork (leaf 4522487) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 140204713140467) (.fork (leaf 140204713140459) (leaf 140204713140443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204713140411) (leaf 140204713140347)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307)))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791547) (leaf 140204578660475))))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 139105067180221)) (.fork (leaf 139104664527069) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 140204578824415) (.fork (leaf 140204310388959) (leaf 140203773386943)))))) (.fork (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 141304359002305) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))) (.fork (leaf 1204243) (.fork (leaf 1220629) (leaf 1237015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1433647)))) (.fork (.fork (leaf 1466419) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1597507) (leaf 1613893))))) (.fork (.fork (.fork (leaf 1630279) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1744981)))) (.fork (.fork (leaf 1761367) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087))))) (.fork (.fork (.fork (leaf 2105473) (leaf 110512260587561)) (.fork (leaf 111611772231721) (.fork (leaf 138000051691561) (leaf 111611906449451)))) (.fork (.fork (leaf 138002199175241) (.fork (leaf 138002333392971) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10201686040)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 9663832080)))))) (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 109960827043856) (leaf 117657408552976)) (.fork (leaf 123154966773776) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 139647641436176) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 1204259) (.fork (leaf 11543085075) (leaf 11543928876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 1204291) (leaf 13422977096)))) (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 16644202616) (leaf 16912449555)) (.fork (leaf 16912638076) (.fork (leaf 17046683667) (leaf 17046855806)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201096216)))))) (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 117657945423896) (.fork (leaf 123155503644696) (leaf 136349643374616)))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13423108168) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 15033172003) (leaf 15033720928)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 17046683683)))) (.fork (.fork (leaf 17046986878) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 117659287601196) (.fork (leaf 123156845821996) (leaf 136350985551916)))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 117659824472116)) (.fork (leaf 123157382692916) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (leaf 139650057355316) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 123157516910646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 17046683715) (leaf 17047249022)))) (.fork (.fork (leaf 117661166649416) (leaf 123158724870216)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 139651399532616)))))) (.fork (.fork (.fork (.fork (leaf 123159664394326) (leaf 136353804124246)) (.fork (leaf 138552827412566) (.fork (leaf 139652339056726) (leaf 136354475212896)))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596))))) (.fork (.fork (.fork (leaf 2301963) (leaf 2465803)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2695179)))) (.fork (.fork (leaf 3088395) (.fork (leaf 3088523) (leaf 3121163))) (.fork (leaf 3121291) (.fork (leaf 3285003) (leaf 3285131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3596299)) (.fork (leaf 3596427) (.fork (leaf 3678347) (leaf 3743883)))) (.fork (.fork (leaf 3776651) (leaf 3858571)) (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563))))) (.fork (.fork (.fork (leaf 4137099) (leaf 4169867)) (.fork (leaf 18858770448) (.fork (leaf 20200947728) (leaf 20335165456)))) (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 22885302288) (.fork (leaf 23019520016) (leaf 25301221392)))))) (.fork (.fork (.fork (.fork (leaf 25569656848) (leaf 25703874576)) (.fork (leaf 26911834128) (.fork (leaf 28522446864) (leaf 29461970960)))) (.fork (.fork (leaf 30669930512) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 34159591440))))) (.fork (.fork (.fork (leaf 2301971) (leaf 2302099)) (.fork (leaf 2465811) (.fork (leaf 2465939) (leaf 2482195)))) (.fork (.fork (leaf 2482323) (.fork (leaf 2531347) (leaf 2531475))) (.fork (leaf 2793491) (.fork (leaf 2793619) (leaf 2810003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3088403) (leaf 3088531)) (.fork (leaf 3121171) (.fork (leaf 3121299) (leaf 3137683)))) (.fork (.fork (leaf 3285011) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3596435) (leaf 3940499))))) (.fork (.fork (.fork (leaf 4071443) (leaf 4071571)) (.fork (leaf 4137107) (.fork (leaf 22482714648) (leaf 25301286936)))) (.fork (.fork (leaf 25569722392) (.fork (leaf 25703940120) (leaf 26911899672))) (.fork (leaf 29462036504) (.fork (leaf 30133125144) (leaf 30669996056)))))) (.fork (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (.fork (leaf 2301987) (leaf 2433059)))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 3088419))))) (.fork (.fork (.fork (leaf 3088547) (leaf 3121187)) (.fork (leaf 3121315) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (leaf 3481763) (.fork (leaf 3596451) (leaf 3678371))) (.fork (leaf 3743907) (.fork (leaf 3776675) (leaf 3858595))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 4169891)))) (.fork (.fork (leaf 18858999852) (leaf 20335394860)) (.fork (leaf 20738048044) (.fork (leaf 22885531692) (leaf 23019749420))))) (.fork (.fork (.fork (leaf 25301450796) (leaf 25569886252)) (.fork (leaf 25704103980) (.fork (leaf 26912063532) (leaf 28522676268)))) (.fork (.fork (leaf 29462200364) (leaf 30133289004)) (.fork (leaf 32280772652) (.fork (leaf 33354514476) (leaf 33891385388)))))) (.fork (.fork (.fork (.fork (leaf 18859016238) (leaf 20201193518)) (.fork (leaf 22482894894) (.fork (leaf 25301467182) (leaf 25569902638)))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774))))) (.fork (.fork (.fork (leaf 18859065396) (leaf 22080290868)) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 25704169524)))) (.fork (.fork (leaf 26912129076) (.fork (leaf 30670225460) (leaf 32280838196))) (.fork (leaf 33354580020) (.fork (leaf 20738129974) (leaf 22482960438))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 30670241846) (leaf 33354596406)))) (.fork (.fork (leaf 2302019) (leaf 2302147)) (.fork (leaf 2465859) (.fork (leaf 2465987) (leaf 2482243))))) (.fork (.fork (.fork (leaf 2482371) (leaf 2531395)) (.fork (leaf 2531523) (.fork (leaf 2629699) (leaf 2695235)))) (.fork (.fork (leaf 2744387) (.fork (leaf 2793539) (leaf 2809923))) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3121219)))))) (.fork (.fork (.fork (.fork (leaf 3121347) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3481795) (leaf 3596355)))) (.fork (.fork (leaf 3596483) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3858627))))) (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137027)))) (.fork (.fork (leaf 4137155) (.fork (leaf 4169923) (leaf 20738277448))) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 25704333384)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 29462429768) (.fork (leaf 32281002056) (leaf 33354743880)))) (.fork (.fork (leaf 33891614792) (leaf 34294267976)) (.fork (leaf 20201521238) (.fork (leaf 25301794902) (leaf 25570230358))))) (.fork (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 29462544470) (.fork (leaf 30670504022) (leaf 32281116758)))) (.fork (.fork (leaf 33354858582) (leaf 34160164950)) (.fork (leaf 18859425888) (.fork (leaf 20201603168) (leaf 20738474080)))))) (.fork (.fork (.fork (.fork (leaf 21543780448) (leaf 22483304544)) (.fork (leaf 25301876832) (.fork (leaf 25570312288) (leaf 26912489568)))) (.fork (.fork (leaf 28523102304) (leaf 29462626400)) (.fork (leaf 30670585952) (.fork (leaf 33354940512) (leaf 33891811424))))) (.fork (.fork (.fork (leaf 18859622520) (leaf 20201799800)) (.fork (leaf 20336017528) (.fork (leaf 20738670712) (leaf 21543977080)))) (.fork (.fork (leaf 22080847992) (.fork (leaf 22483501176) (leaf 24094113912))) (.fork (leaf 25570508920) (.fork (leaf 25704726648) (leaf 26912686200))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 29462823032) (.fork (leaf 30133911672) (leaf 30670782584)))) (.fork (.fork (leaf 30939218040) (leaf 31610306680)) (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34160443512))))) (.fork (.fork (.fork (leaf 17651695740) (leaf 18859655292)) (.fork (leaf 20201832572) (.fork (leaf 20336050300) (leaf 22080880764)))) (.fork (.fork (leaf 22483533948) (.fork (leaf 22886187132) (leaf 23020404860))) (.fork (leaf 25302106236) (.fork (leaf 25570541692) (leaf 25704759420)))))) (.fork (.fork (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 29462855804) (.fork (leaf 30133944444) (leaf 30670815356)))) (.fork (.fork (leaf 31610339452) (leaf 32281428092)) (.fork (leaf 33355169916) (.fork (leaf 18859671678) (leaf 20201848958))))) (.fork (.fork (.fork (leaf 22080897150) (leaf 22483550334)) (.fork (leaf 25302122622) (.fork (leaf 25570558078) (leaf 26912735358)))) (.fork (.fork (leaf 28523348094) (.fork (leaf 30670831742) (leaf 30939267198))) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 33892057214))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159173344405303521547842500169728,2795589178279578608743152335584827031729545696354209435652,42512821916204311943080085215842464,319035490701483669138864181300555681968,32453915510862602248068972507795634,249914985269416724659593102111327424706,981963250768067513135275099564824923027322495588686763565849100854563479966006809936068186308,1785934792839017557938628384321845416169669,334986145461851586930232759772161773770,186104251976621770942652866670885540047,334986226591490000208748862462601466064,334985658515652789990457702792176603346,24340595129364760496257937382445276,10397347780615468719630871670534841109873695134828451991773,43242988661935772078342186262139207,65898438297686970381916857629812305274454967678587803707044519989053226689438435579165828102125359561,32886730854116157514563312765433374896712696566220,41657524977320113908159717963498964063937754141136,186104251976636278052704415003095339475,43162096766047774152942870219264468,2525698731155825208326818042326,329669314667782341296265542130132849111,36997412993723310739679069849522649,319035490701483668991164112528150106587,319035409274727554664651217962120778204,334986226591506927531424742891830645213,37930847710031327007199,138792112608,139865002465,281815159094115033863545688605492253155,129667797477,5934523216631897545218722287661325828012691576042243297767,461387378545777733428486544686427401446378964303068763896757302540834502021612,265863855316467392913848121517423464942,40891804034948983438035269082419697,3971546201546115876350800794101,18824324462786328761422470980047352,265862475864980392987137256747411444218,79660492936459243168279190776369438369388167270910,45110475893359959425771834543510015]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 379085413592536096251478343288969356447431195647196138443096665599011284307509653472221187304264861283045286335994592840248198782136661012457229175866801979636025631867805175217031661010318959796007509862268467800926624440445406512625340186710684331748355663669811532581498624733445611774493181979611941540429907085309894324350768816962183635935124782912176731807985472025824512713242569930585844456758533230256006931922308856093262984660324213190823095823737734881101915098824805293480056982234030551310836489525896756473695396043667764050592576427895406056160810667284021039198124101604283917608630204349193889998988453866023289551145611127178818607160466337455252335051984563623754765653820081470659197048435986711228217229255477796452279744108221372117856142580695076467108199863967134418631857145579002437683354308980830572917682275243504138981527980389177539821894584683913320785013236554579546328485997740976162608942143965595808714587108466812788821236041423705568409646886553919262723456165724736243450399330561341645284060259786985624402820610096173449589894646086192395839431569117835915977342194306800133189589198039492042620184309560639587121026856908684353150781252721167385767524652633694576579592024973388664282377820483534742552260466962726350643592388638100414242307343010454405520717201466379174535337952942530711448992743188784450917521059065387072601505663506321769958023049302638213389006016093724220137379745338664205205698925537861348215774492812838650035069776731183746176306944740593185987519776732673492980611515338794322417615080144503860285663357106776455187552516914173191781290368399342193973102844066771352290932239918175334877762141343645651754922251022235201750320301240975987196382975709244862696178109587600478051684843229253612078322493285112133547884526085969557557808332925466757710468911572395239623343144452306092176560108170849711019993837532197297219524959777604965025018127997952263603606123473800753384630105387549013170028374350249811764986157708458552920361996973409619036820445866537901176659964664883004447971047643912402616300468773409164115367709076613115867420679036828248097122889696430719076079321666247277665619332026802166680270477192494969093273254495704696482576933457502311489168633134904254557616729557458121652581197897574462704839974927025506415606404231243519297810423841676191298471537756150423082598859293626141056380102601112163502938683550367797597555128806828055330630735644382634262960915248312369107061097693856016625825691474233777693240758240834656369369542828429949729767960201277859060457899463728011248714083841097821904867503159424758837011554724145695754752158735854591586505723735523276260282849720387190595597201630556133704562131129264286806252089635634762775502070114781144467788892705475676301003173498162100878369722749676582633061775386021272369496281112888910621813325581390978304828648137921975950454922266247170878370431356979407691636953400500127399062698984026)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [140940972544,139867361796,101210296837,265862476033365630199739766799394673163,146314007053,43567507215594198805125342282715663,1633483645677465335101701452041166331974160,303082807254481255116275158327312519697,143087342098,143085310483,3347527697054309484932488565268,28485105885198946079254,2482854357434467581172826530653520412283415,265862476152228425857607645678338052633,145240330779,18824324424095979590810715439764002,42837716812101885105776616469959203,42918232394773811676058716882440765,265863855316467392913848121516618158663,265862475864986437616253342092771201609,138793685580,1414232825836624255874555085827321382103047450707775890584366411708457862632139757616935778295569045623737299610394004482976064311896,169927165832604272209685540816534852411979405191190387903242067530809689350417155324722910943903637322828647156350019809551946329,1414232825836624255874555085827321382103047450707775890584366411708457862632139757616935778295569045623737299610394004482976064311898,172635677632759918694505436899544465554110838900148095358920555733717634331141832185081169960841330971149886880410098037050937947,40242836246227191659959081829175903,30506655569610208934367595385623138,184168743150449764029975468500158152892448000119398,145237971559,133428187753,147386045034,122688148075,146312434284,186107578935543724132006104037534732912,4991675297235271593199790232177,56226414581983599497850,40891804031324567594826765564154494,291121621600902208966333579933303640704,84776373077103231986465578079568327562106046517892,338973910638288843731310175021873173132,281815159004974888406578894859763192461,265862475865004573717246924568182395534,148457951890,40242836246230734011422724123497109,303082807254493345407579024947864146582,281815159004983351034890149853662548631,666177898668168375387841807871915730233441775499234389096494821729442051031103802422939028593561585466359414096237209,36997412994931793837440328041501341,303082807254484882484119864774075093662,148459786911,319035490681676628510171989515533554336,680953650991816305092446447909469585410346677725658931596975431756034196695415256402219378439143428831661899592602274,147387617956,149533528741,1524593286639964284574687585481488823751336,24502240267035117713557344344019626,148461097643,265862476112593792714022118791179670188,149534315181,303081509170366727872543827391292904111,2177945404152109054947954768107927327216304,38944762012252738341072510657761970,150606222005,45516262685145530513867681840501431,329669233399483760924209078747272843960,2177945403989849778118741404711951270417082,32453905637567794908869738300445371,265862475864986437616289366491743654589,2674006099871630507778622296766,11285489357459730314209831646181023540432605894,4991675297234983329838289687240,30505982130226771147785024806064842,42837340469862738669863241236419280,43486615319706200879726026239840982,674797087523658787404645930371622040330463044377879966912281548667653205734680954694214722423760658778388085656883931,679722338298208097306180810384139992056098011786688147745775085343183920956118106020641505705621273233488914155672285,43812500659521239347676858829116126,44461537766838092801243170870268639,45110574874154946254809482911421152,44786056320496519528026326890844897,45434994447018386152554990564086500,138791064293,138790015719,138790802152,138791195369,138791981802,138792375019,138792637164,41944676733798531495709248820712174,41944914447302065171209562179834607,41945152189828673927506035142103792,139863692017,139864478450,139864740595,139864937204,139865985781,139866051318,42269195287456958222492404841288439,42269433000960491897992718200410872,42269670743487100654289191162680057,145236660986,145238495995,145239282428,145240068861,145239020286,145236923135,145237840640,145239806721,666177898668197495076959890349715624810601851412465650453667859485474454097165939872967851680504583481961635784004354,43893531317140859200334999466349315,146311123716,146313745157,146312172294,671103149442717685289376687884433681959076742908042569929988358404972766252540953749365811875422199921460242595025671,44218049870799285927118155486925576,140937827081,140937761546,140938744587,140938220300,140939399949,42593713841115384949275560861864718,42594189297145527381072347183256335,142012289808,142013141778,142013207315,143084917526,143085245207,143086883608,143087080217,143087211290,143087276827,43242750948432238402841872903017244,144158659357,144158987038,144159052575,144159511328,144159707937,144159773474,43567269502090665129625028923593508,147386569509,147384996646,147385324327,676028400217266995190911567896951633684711710316850750763481895080503481473978105075792595157282814376561071093814056,44542568424457712653901311507501865,148459721514,148458738475,148461032236,44867086978116139380684467528078125,149531628334,149531693871,685878901766365614993981327921987537135981645134467112430468968431564911916852407728646161721004043286762728091390768,685878901766394734683099410399787431713141721047698373787642006187597314982914545178674984807947041302364949779157809,150606156594,150606549811,690804152540914924895516207934505488861616612543275293263962505107095627138289559055072945002864657741863556590179124,42918886068220688735045050043634485,43243404621879115461828206064210742,41945350216704183943947613135672119,167493600068568106667903728027558974264,42188679704785031652210304428806969,42513198258443458378993460449383226,10385237520852339916978208663147323,10385257331520041161886863639712572,43567883557833345241038717516256061,95714800934034795188991086548042126142,148883921072444186920596501391635125055,164834657259547664938235198895631110976,41946301012693421259463800241984321,164842932482730034972550205919299048258,44461220852975272587126889360790339,44786095939414070378605580794204996,45110614493072497105388736814781253,20771099043283620086169228716380998,20771099043283620086169229522375495,20771118853951321331077884498940744,170156843362579415745898321648043168585,170161305522405198498319906632558711626,170161630040958856925046689788579418955,170156843362579415745898348038470374220,7963589436820193592954166693175012141275790005502999288423183143349897155191565039019064601290339470631080782,61029136355853189321434198518551180723385459623340101732986239293552334280130925109865843963786022052665409770319,65237724666431025179186097607982176103465622445110987807489878295991841911395970862740692130105495030478613353296,4700810827069828657118785705862859704208839757070470597349442593731273523312426088771924735346687068470480898632664060753,30506655569610208934435771281085266,7413149768708202130808489898581671442666535830989867214253762660809658911342190617024345181011252508847346515,16876707997218406375844691342529364,30506655569610208934367595385099093,34076795542902018856058973218509654,4991683760158820860556136420183,4991683760158820886948710454104,4991683760158784831759117456217,4991683760158820886944415486810,4734189810298395324043813131099,4654951976229946064833425904476,3763492480381300689683561190238,40891863459698680045194428683129695,3704068939758483449699226030944,3466384448821147227396076671841,3783299521305050712456902415202,5051104882929962842485103203171,40891804018024022215632043527377764,280485769175771770241790212776003834725,2990996125904086208418188563302,2911758290802637288883922998119,279156378920707607008699846504945423208,4892646137688395506226247963497,3387146613719590219267166638954,3387146614605051960198850876267,3387117599499919468166973690732,3387146614605051960202072101741,264533085590115235525574396691014423406,3367337155239348876812875338607,3367308141019678125712682390384,3367337155829698736964179202929,3367337155829698736967937299314,2891948832027175977058364953459,2753282622960706511864854680436,3367337155829698736967938872181,3030615042274309120559030014838,3387146614605051960202073674615,198068764460375793728817864608751653752,3605031317730906067128516219769,3307908780684086572791647114106,3307908780684086572792722690939,3307908778618033211142551573372,3307908780684068547398021354365,3307908780684086572792720855934,4258743457023603474596907914111,300424026853304950734035560866265568128,3882421770796710636236935664513,4952060006904763897976056320898,4971874301531059630702225724291,4971874301383395579727426818948,2654235326722504952678078092165,2911700261182596077374702556038,2911758290802529200292499755911,219339008541363719832000028015075627912,3723878398533908730527935632265,3723878398533908756916214698890,3723878398533908756920509666187,4674761433972263605541853205388,301753417108369114557421737496029631374,3723878398533872701730916668303,5031297842006212819711761978256,4952064842608042356492755145617,2990938095398691344568707126163,2990996123838032846769093022612,2990996125904086208419262305173,40891873363221060489675871935042454,24501794601365354023634349066752919,319035409274727554664651217958094246808,40891873363218994166107041290752921,319035409274728764623614601508596749210,200729086443508504259230918422594786203,3723878398533854687332407186332,30506001937267399695828636403504029,3723878398533908730527130325918,249914984615789220062894583661262017439,38944762012252295511121753501864864,27747237664542397488160250478138273,32453885830527166342785339377587106,1633483645677465335101701434026762185348003,225985959678008653015776373916385317796,104345694765116975278435259980736639602309176564469738490846123677675678830901484006860366036661334378161252327735091296681178228548767185034943408477093,32291636424574613711617968346076071,303082807254484881893175529471421453224,11182356648804034694504781857287661024129946358339140326314,3367343200458742729527102575533,364891908741540593091378091121184084910,30506011840787713996911622384948144,186104252313355968737949532009231717299,674797087523658787404645950743474016247810285141488665345145613338204118441324292446445528821613202267583608308994997,27747534802792970719015794819929015,102823138232,2436540451517046901664355390396,16876708003264511321536722106848191,1392044021322834714254794490383504492261740069812975891721224023255498447353479363327829603585385805589904841937037486948538109760448,3836087548218650282393803440915119821295817666,41378651200962255605637966211027907,329669071140206929202052464347744572357,18824324472458768444223765541557192,329669233399483758415451884722773824457,5620435763430931010193567583939150291674403787,55639722121949175288781,41472622673340239647695,299840168737720965272867792,38133455720958694374519808792925137,281815159430835933474880638422035305427,199398154735197429860928588432487322581,37930847710032938406871,75909502160305735629153794892487080652187589857007817994455402892605611370233216765488246783049157486305301599193,74707048357925533016474380826930940094171240391966758220653269915181120349374537242434832895876155910352950891483,40242836246231324307233082829149148,36835133924360283479665662222242781,15659525655501925509137795014300641,69296006247214621259417017531928307583097667799281989238543671516770910755510479388694470403597648818567372706787,35569628373830396744677,6394106317946052364899105623800059938287383838558076775754248490282547697209103083070123128575489012485210899473331244330343250423292581982163276778,291121621571191648023484453335724659691,34239074626772155843319758445450222,34482394204079429426728637911274479,40891873363221060489675871935501296,40891873370475058129221416012977137,3138748439698822351143627207897035612669799578315847209970,94907467496384486733083401790485377810884300293540553806415056014802033788039479316942558350742598381321475599782630353029916967127092401139,169927165711561309174361687236851496045526581746705418590762315844880656568389894115805459100905123564759408870411812996800156661,20743062220649573873823448149029723638369944060874412084428861290797357167928389421218247489247641123458585877245610711684087,169927165883040073107156453475647115719232697258611146607673008912984847571698946052580256915281022812382360911590161069371397116,32291804823107943934244923040175101,7224068506856297470,34888101789465364883099033755128831]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 127520420370426354366559316972493716899097565867537237053100341817477111349612691820873006713363842586418780234778853157067923970292763800076695007751756020675658132177233376793361366893074958094182163363908574507443544081931201695929832055889822873504879446579993180148077446271015642126532370967643448385148382101175468300043851264104149669975783170491034429803564962604678032903877060662367790056536368207472604367574927413025475637418912368213542241270628770215564507430241368954334484619823357537905453238013081017661274454083312500807445301431391070426064083365767351532739325496518365925885126444336240963406719697147310170650867728772220293376744628739763731030475356970354476697411098528815672916882306414131806840173570051754317593834953904334556126254711588964828050646307602864001789506438156811593463233130283685284016574477675979834090620903769078114449380429375679313570521180427734654608482630394850972603139597604565435967138457335548260246510524055193859866070124336162796557285194389772750579769208460220508612904792263621063216389332924346419399251016090895854421742930021686190214813780924329961828148421713593076266351486060836354589094689812130476362813047771725668681554703826815110159836970715420905038211554238697029189021069204968306594419957213857703241558519339350071116024074815732279155789875343830362435772491222045758920630233732968179616045802232985795129732528202930586448391649068605777790086216578111995846333298495908765859724689962082149860350025371765489281691976163973796800756232408322555995653913066310716638031474023190764618556841344940768919203506604358951087350095224076929625977897194290722167556491539658239477308705037615749116897234401723828033041042634999743573271214016558184420417955751026605217382394964686439873559986888924710754895153187425392801307709388033715593837122147711968140713622864087694715750349731969355792527612235423733872427269038393920015865326735655814427742643357223404013788671336006668036357244763236083290460486375142249109568677296093095800666360444516091074831700081704359181478011222042722691117869035915529540652742505864203262250974256914675576574225107229222632092367362136058882800169511114986383050447094187160302851237810874915818210335430355944823870034930944774573890931978667756167502237165240900928273496096625465655034897771629603690012300340118799143488692284384810943394061045921449947354623478846066078589540196395886219767483164699241619511467058629599282455655884060862166247273408837269426262660498790918463047618016735934851584458318932718953982940418356987968312075787146200037066939156388081856500130083711793140568113179747393693059210333361890623393130188180498844984301687224089364373604873051532690208011240920305867171695801470332877204098659313795916384641079025903527297647457140817785026516718257696919200405581089611774667686876320498598210234360406855907655255465211050968216671076908847620012616497701801781315562458654376509238883196515311656201125475567389668375842424118348819546337339587444380762135968584961751876703249196451197377600755022103864228335774278791237482159810168609239350325488186463960906694645386100737554688272125001751692308415000580398836222321098481802001605300920476124165104798096759466161813053000268902179163295992444380188847249688386298363849675247178884024555865657995656145650113502626181338141199408133682894104445205424830145808116805553180721903612087809770887187410140546618410625415416973957224216233190464272023668338115411088332066600180099216163931013115068198526132359779691628979478001294598184624309299715515198200897104520762102457761275090624540507434528850241074245027388328734753082056307013931130374976414021853999585234142277755718411981764445000713467494120840270595932710169880958401499218070753291054953200310434070445925905958450875580487731152419271070862952666094256619282207831193213932647284959767412888486399582156070544127041161294938935705844060658652795110792166016293668348411615152516255801859868003963834228484658728027856149534021043727498103221151674411780290810062589647493206617641628189783557900165572337008440422019396926966988040379240963890931903286021485940835023459510543673295378817073145547836969492044272340206159888209916238517326034422428738903597729921638191633826649609715544215906565272347257277616006462214662405015109952334521411674624652822710986)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36835133924361464179372770690438144,2504637082432525656116913580300826929665025,40891873363220617767842298336121859,12332794539905621135675576866509830,2177964679743216948405753035524182314062856,270821817014423915722347531,303084186705935610504063659309661426700,34238985495089327422093531833013261,264537061606031335744268153004509729808,1520705618576899636024408867811401691915327575013594131,148883677931164104082611294525760214036,37191879002803437999129,354244615838900884223001227105633670171,217629080951426410447901724,167500901706355972364752476481194300445,346269247864191388985578384743951602719,12332576616512441276819301631890466,34076706411219190308679180481565731,10397706959259821905587907771238521048732123307904255398948,40242836246230734011422724123431974,35537307324328882912408855878767660,20121873694116767672762243749450798,666178500078630092141224994348060910569835953679996187739393255286913191405961794266801912262886178273885746291119154,35537218124944732582975341588059197,35536693226277636685843594380776510,16815589526833631979081236127545110438210540609,11494529371267776467001957436166110634029303758590033353765644486640897025716756262906494910000433760086379719350524367876843299831649349,1077385854023175355161544536570220303640549452724721997125326456300180272425166792217945348056648947700808,2177955374092244187550528059554800274510923,167496683272188095479549585862881055821,204715715834702797636837746145349112910,319035247015451934377179498607323124815,164838389539899928650383821837029545042,24340595100350540825506837190480979,3367452003782562126735776289877,186104251986515618079329415779473167446,348265037206907844846912664000298030170,679722639095190099319792744527974242307373036682568620216930539570972056855651069940387512125167296353475073434293340,5568290322093184583965827840502431009853394881472154239575367534568507603299677071604922319028594524268140533766812701792,666178500115348473732833750321628103424654260922288997087163192703378742197593078501194318830481241334252129466029154,2613538739339776394350457057030856751715428,1054988406601397313055970113764535860859332997752375501776326565290542353713365182764136573123932876543081,20743062230500075422922067952099475513769547476507692678809104686778778357670238398405451882370653895968935686933979861193834,3763624253738522689211404784749,1392044021322834714254794490383504492261740069812975891721224023255509966688972233542889097249313420976193047083887918028752655848559,319035247015451933934385583244255958128,30992789678530975436446945351537777,348278099692785807195385091746758464627,380176407275923842260080016913644009504578146004178039,30992779767755925355850484384502910,1796857725436021511875542372921538752124032,30992789678531418158289324976575618,319035490404372015081094682800634729605,27098388731365070240011506409739399,30830530399284353119650688324736136,40891873363218994148061856455693450,30506011840787713942842038577435788,227305614386365374835544676479433086093,2482857681396932593296603055000183994848400,329669071140206928759258548984677405841,1377623212093587274734824310552250469323922,204715715834702797636837746147764376723,4179574539400897930092743857300,329669071140206931710809658372243592341,281815159173344405303521543444453659798,2047267000283810651023372814909685486294203,40891873363220765341790485939492028,353595011656118440685056017081438377150,170160738040838447601477548916165317823,1377623212093557549664262436495120904492224,2613538739664294948008883855871606810219713,329669314529129430118718006656287380674,319035490404374433523083748017005663427,38944752108731390824156412240729284,329669314647975301553089130066223830214,4991682551232749009157282829513,1197372493953162497846776390133162327638027788209362122,6154882267792998118155890910144099388672193548376363832525,329668097535028354859142040314178966735,21824526406976074435153575544984784,1312265068376470086359403337108951977956565,30506011840789780032247877854729434,303082807254481255116275211106286572763,281815159004974887520666802760361186525,319035490404374433523065733618496181470,679722939708640694370445914382485277815332114054218685031500481144622658264913960414475566288002868025413024662787296,6154876281482291610777537947851024582776945037676667802850,169927248696638790892993482780499037717429309168013065365080381842586067048182068186778164664946598806870537668690306587724715236,35293789645192550940581364921079013,36672854840491326993900825301062886,41216362200273177183299364752069863,30506011840789780032221487159350504,329669071140210555979295098069491127531,3114405128404368115794575498863618333190184312272526316780,98208112355398021447425088815500618046571880639138054738550526334046661191437447381440455990770867358278281961889999987208415512705882365503297888031987,3387273555357886358414428935412,319035409512424132498784145951800956154,319035490701483669729015869874115712251,562241828791627243860728265887783224421274771226947022984920186078008371092707489685124984512868981511424,34401264526974473574284728154100993,329669233399483758267625693162247820546,249910522465864539920636756203629745411,11330128965464792009358452805232378657444533509,265865153628345960063431576791345009927,265865153628366514163547994210236142858,32453915510862602247805089448629516,16876708003264511321536723452794127,168829319118902086851254227110924686613,1131139727835442656214923151303862966315468944658353585962926194723311277333490654907086407895167518479642,21156323113375286276986934314693704118851105371268996426953466755477134284414224466363811129715069929075791953805120093918491,11182446443465256829501446337202161484937215855299666220322,40242836246230733434821234062300451,12261401135043706109721428903616871151969335941146512200999,5527942667748076637252454103439883949316993228459197622187388482122559984205663927938834110383592370651954546704738522409,38944762012252738395109109116441899,5422347146567456044,460617562613519507898078511,265863855316467392913848112689118090544,30506011840787713942824443169248563,281815159173344406336665323354186847540,269415772397458143863466829732639541073837354066744630,32886730854116157352294127580202540085207434892602,309095714189247706971527206429241200002292634604322316753136958526944689775828677884586092244940234629794544713045309,204715715834672573900997500470514849087,13045745475603641712921596667935706820156638837999758546247,2853011780385303424781479387309118018884936,1197407569992621785689112292567490223501408153194992970,24989711464845308805800154712642891,2943948836627406061170542579514286872836805965,319035490642062546810263893361898296654,30505982130226771093715440998552911,30505982130226771093715440998061392,1392043343492500087854223151333617068089234340886676878403469283052556814564872523225854952320407879405778685941635944233920022811986,30506011840789337310394512240809300,186104251986542214890082795387124684117,30506011848043778176203183173145942,24989711416489013981043327020701015,204715715884220399208252957141313918296,172635677632770997051087980488353866395585037561394838218591245817162284987646177162345446199168298680232924897715489063944951129,11585384217221502699722517981155454693518923057263694523056690004294408813674864715383668790482955931250743453228603192287620638538044763,30921872737681517827215728850833937265437358264468248197789184503629059420,291121621571191648023484479724003726685,4199315081582879372452476130656,343611360027678467343618696126251767138,10589736366965755908272466255817075701612370580822367550332421142136072572971224863855708327552086767742303409143332377027155508188686943799973352805,30505982130228837183121280275846502,204720989895025047185262673179035080039,319035490642062547843209503895595259240,41216362200273177273371357299479913,329669314647975300667699521503689708912,38944762012252443229196128323900785,265862476152207871757274762973417051506,40891873370475058345429382498850164,12359480849659569049679270142935860484758493690443663938960,4605885061461010381707085954167544277304582554660781938072509686200332673719212798976819554469481833725793726,30830530399283615249887734573471167,40891873363221060489669274865276355,329669071140206928759114396404884706756,329669071140206928759114396404884706759,30506011840789780320482652052035017,11539956791536995646151354810084319293666310963896412414953667467129674396865526582394728099484414031867134313886797232395656909224515019,1484744640039488757422590916850152210626010859584820684,249905167909729171452120005061897885133,369545018587740310148280724233217185231,186104252313355968738111676993543247312,921994162525817190440759806284696126513418239285138900,2177945402286038239729172541724987471959509,20743062230500075422922067952099475513769547476507692678809104687381380124267359751733687666998589871914761809602527174432214,5458375943586420183,6791441433288087000,951960148461218319370327768858387424065737304879581623170927066646207927639077779276616208433438949217753,9119512739004581667050095315787468273214262743159201147542105730999577880557938193269814001558276985564796378,8458985137599441071706178897940467234264852026278736183905680145256144092244454568545648658262560787837064667,9339688606139628528084196724130912202161811680877037560507661062612099359858350127373687557927580939495511516,8385593181887758783334632629290800452159361946625351187946077302395762560209623054687408064563036765867316701,8550725082239778251056458030726310348050890859666802694115778451423764113003579836677361729691314728690882014,8055329381185188481582137022761743516088771340740407803863880559822648485172240365212496392092953010386343391,65237724666431025913480533550853957292031625957843226980802673071565739508489427367457645031907515636904777324000,2060145019191591904061881325025,34076795542902018856058975634429410,2060145019929749903983484868067,2297891170954439494140212549092,24826887607559927467183769577952741,4159752987235241874657971901926,4991675295168948024369145943527,23853123972658047252904718855411176,21905457970150020451226353882207721,23690844888787910067430565584410090,22554891247294107817265478655645163,24826798475877689269710307633239532,27422946894268903300566948704785901,198068764460375793728817864613315057134,21743495796512383939867094728938991,23853094207694261821410492064830960,23853123972658047144816119916893681,219339008541363719832000028019639031282,2990941723799463673539741554163,18824324433768419273541642602255860,3723874771756197643273661879797,3783298311493228867758369248758,24989711405600417246976269611570679,21743495796512384029945686762034680,24989711416489013981043330779321849,38944613459448024149449728915936762,30506001942105612235917321215677947,5467047890685610293948526237180,5278658539781617894542712935933,5120204632899912386988392814078,5120262671966055852052971722239]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 199261154582998173170205772701040075739845502718237542548831575903955311438576114271501567735035067328322267979965347494590989599874176612462711099910989991176020790396292657881796606780822608223554055504153359656258485140997670103235063507759038975477246953765699940601538570364517308413669002094426392700631711958561466812298030338828744716657500778484298813640200473390472633128452032483589979481916059595631835920571734064340289297829414670218767383847738813797991413617923328232650297230662903861578697947280020672261895991415686513389613949798115484449391914742338982094170335882444419109307778677017256830725139604620579307692546692411361154960433880214741159779406573956691918349125711270252338236892107774788144141239658603111717771280205801808667468166091677800578950648594522370643747976490755484309999912830073392882304290867021958140070002586802853398245237333485075931475668286287210423090378321834561285936431981971825853198759123146216569940809913488827690326770710155897485665546245333998403618691201013185738399367938211341794936914591747508278875796693861845656939203453938582502560135603863614043992354266040297148076640853570748424412737584674961801018580170513573212382204569091708594023977766592967224876638354450306182355892901586237010061084578823592681534756221998044244219954775972989951662849312783346122041654960906745653579222427879521120228505925648030426438584830296737670926646803487464035628778855901606163990771617343225021702989533872102358241009202823471806800887698221166172144748181459972568369765396841585632041450257281407777107616258534230232998244739117458432694601669581382760326427325280789972018769750387328386350038045930847444954764952452658706826836835940005681233749825164394082531093955472946460027016798840512577787650044245859220129065759507639861966694884696968258126182090766829021309280074297256618878404346980258235238537233593746621503865515763020453012552018870005709289040723746884212364760836636638173073125148044156566165031901719408120010131905908234714191265599964393663589890230912061997347414511080221898234429707604163343498639605505430414072426557539396921918156154805948564100454399237271166081138454368591389945145619509461255327658943846892736269804936547537436224218098484795208261099870893889279476564574724829515559294433328307472469378746810895962660942936149691239870946022201628494641708392496212021662232419910399599451756588230710360201180832005209857387403910622931447217077733601984805955293937557092253085862140581683510277393057202051769221515750727250679652890852695014664281888510313966728356282340721472880989833446847870037029870268214852220330571777225275894287642486753773033677171507967054456714899748873073921096160541979910136608919483114091586507882719786054846046793165746468648526590253392957475982715939979409866505787723443711635466534110527150530320898929703219855616444761121732038323187253766631753516538672675950711090523111826217886928209458242688975030568011691840679912819934677082393536454312142075270632384913946796168093978345407369346875402063592736638542001000667392282143329378856344547311335138034395445799238751966413565476047985053529300069165535510895050231385312561052591571090380391734279923316154391064547757782021746874399540307077649319051748642673058927860699959279222909647515795389859263811790871831733485416141083316722813664513412321167808080025430960336291267410133588394764172473961352665560418766496804930760620115707570988332757410796431135899089889246572188509693982480502965802912524154556552461310314812902423477680346777412531501761994875712759294543915189177854030750729387743031857396763267957448248287455459175135087453180126352839585688130703263149275613828513507029816882881330369498416877891655155381707858904783336489702018618)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [5427433809428478125151754262016,5506661971942742462745298212354,5348205646914213787558210311683,5239044458524485725745940960772,3387150244481545789673023673861,20743132872143929039821081955810944615690478484313773161934043151488412507496663562177329006882464279690881593450064234255878,2532112087481637435769463885379604936324456062118458506400007481639664195661160928341327241811024320867411641092414739975,2052684268412308591196439956953730719520264,40891804032532165248837301326059019,30506011840789780032221489575269900,249910522485671579516185172468912068110,204715715834702798374707509096146441743,204715715834678619120391383975094031888,3723878398533854649948206536209,319035409274733599146247396112355825170,27584988290024277386234661385180691,20445897001630270464141534842557972,20121338891929652748654646628914709,2582558973800694125608756630211633803570691573641234915399592306281389885821214830079585842547839527890708154658265863702,184168743150449764029975468500600982836608086251031,32887667528986589827083353238847600211146114700825,1592405056183803951818944812885491337569732450139051546,1365044731868317484070000773584248228087702372921480731,1496753068242639905971854114211043841793131824725104156,1508725689611074948358682919015530911812638283670754845,12737511568007443271293366696867265576453756904842497374370864706747519388537778809431197025959635543112520331864703095405699143736492399665306768926,1113221769898020222530463613059315412090495780680476389683726281915600942364049367344039387948994661553697,1032590959179619270950395690958851418078116542780029006427326674280904435001563573310327798191216805385762,1140098706804153873057152920426136743427955526647292184102526151127166444818211298688609917868253946943011,1023631980210908054108165921836577640965629960791090408287726717877049267516842929528804288218130376922660,983316574851707578318131960786345643959440341840866716659526914059701013835600032511948493339241448838693,3030625928657217708396455761446,24826798475877689269710310049158695,27422946905149826026989548906583592,2654235326575021078678824130089,38944692687610538143571344817657386,219342984062014344711117714778482644523,38944732301691795347797735627560492,329669071140214182314032084179932943917,490050477595868071202846282418960631698990,1463414540518994764164273996323812822096007496790456339987242360674764586131304123377644268105465498744168079830940268614890960972412701949138479,460771810079832627041093502857336901650322994166656150652374324784,11403619066505210451355774060685680128281244093576331650882984573835999075432816155056416781592012422853010903131071293520568424929007163,107069113233770075964653986292522145887922977118101515521857085,9345562604258427780276404655622518973221445147760328660903078380459167328763759160500326974461507,30506001942105611731507565880415812,65237724673150260140013946182526284133736958792208163472506621676265706811380802980998127868050148116719598671429,319035490404370806155329021205692814919,11770583520216987660035016841813066461138233647107611956811,1524593286639964308753499125677052647446092,45600675622578395649616,299846662153940434245686865,4734152332860045432391905285714,30505982130228837129034101865354835,170160738040838447601477592896631084628,319032975355870601331167012330057799254,14026033775765084450025698800643098859397270514439601785657345818021172825,1393924860663951681671003006025760255645274,30506011848043777960028196129511003,41378651200961074725771479485224540,303082807343625028236126541080311371357,30505982130226771129770626296583776,265865153390661472520638568408759670369,89619807471454264615124262668092031227936025453758741743959774506096681206864242715517185912089881206299825791026018773783494691097702904688774261872231,3723877189607530627757351016060,3249043855510172873607756531853721490756428445153572650817393781249671,2308629782568754278572696685155660848174728,32453885800301659398955601280636555,421297581372109035452750818854424090787868489334276822305210766992,186104251986525289928608190582436894359,204715715884220399946194777687492007579,265862476152207873085710572049356297884,281816538377197453617110371857541109408,348268039597815355338288729511734613666,1392044021322864979921104709343444474752586846142718953735455236892992049415293903032280951299428983440223434031507763013865797949091,36835223056044292726752563427382963,50623281255266651075869158421990438421725667301325391033669319,2177964679743216948405753035524183924676353,5457329345889635346855687125560625961185656655807579788509567221065138375755934641380472230603269784643999720483418380091,186107578935593293485531795933704230718,1017796322169002408200634725103428685197006021714876223,11285532915594915308005085571696310864234026817,38944732301690909904082197569083203,1524593286639974212273813913129007712573252,291120890879548459426307418228157781846,353584951580955029456525739244800513880,2795589178279578608735841581499071269200339637687650719579,8386653753641288805509204857525121873774138196929150195561,1851215174527564114806319032918494121465769,37731557238762462442476209874898682481661572960100348548315363352740895297452993891117878092470298870780591708115,40988052623970416943550497345968918776405426939349870508303134312840166589197623609815896554054501554030267567650859315730431]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 332596326885792773513175343649627047234071149978715526142337899592156856122626623111046208484429218678734734817775597896503475100461697804845281780328921042697572451847765650497423065040048685612761620353517737765964578435784674238852134460555895258556694191482126895950383990442213294167901460849989243506180582410146197970020241601505389120104333465050693300140942173307893078611163163820154503965141395374883054315050978993759713669469086366466234070522256832057143559660322332556808678509798913075200476308090860028668529313020519666700941774244756243298872916150540757383485041872601941231691692275250862572803356882672656168249364135798594507261661816159886148377872748740427423790517786021458429778387043324696793952339355796534194867476390045805831891594738535710084616816416555161854751492376665453236260599024414419857391564092202395170948218030049974106570956819380272341898212527008456877633947003555290556063116324006736376499690416765467933153721665714756010826966385083376181589662808351615696988735788184759095673618432829108454855114723189635803826353452302492935817051484971134078426977474288319953550852722604603620100086681161073656955252244135079598222271977006529608407363304568253729759699269948102179450016701380590361248562168611172779408022255984625682298052684018935074289894096162907783419569392270615978634569679525657495585454611559776056350582048333140960066169293355991750837925284122551893246103463014653985838431953523584099718127681344037056039635326130164087000178255893559570668041522503080518833801249545147015692279228222747554478895774969420654673618789500467007505908070078424930838248643087065657622763941431188840036967000757706639548052279110894530436307642978739347719674071083313581578203576046536973149493046551619389794608178529291625793090404173763621313444265152118417441263176047382931826589037269588271745008992374617563595915404708769736296401414311742093340252818768199975478835445163796395084951834770782949763657880261000018788296950465625850962655058655690001754392664361655349317362643376087077358354571975191048124647707204906224673529574710448826863343582843771477263080818240516072914420714103887511579701067011536088959164120723270582410861749771363598427898049566288045733432306938360084043410722738251517729683611071010166570721536615354237192605462866524901620980954158346286445893986628828160110562119457212705404496665604719357555933908441701803574091031683996801132890486919245439420625106460545625993586249991326922269434228272366243201928404972677872784945878047769787645013328893819124899905932460156107134236415310017944277306421585617782775109663960668291568097110633404724869559203862802105020905305132856750189916932564896158450439341215018203499759841379130361619954857385000975920176251241601328902525602316998184515973421260976054121502090900229998696828167638608946052377064642159302949007585120367472662875832077530346081552800333275839887031504519937025561957104195209823997866228100936266153336819752522831425734910549238253585871065585134651391699399306499298695734069497613081542973815132288896029499027969820682416961706029314673552985257361206591110517061053637153739724529427087243686333310)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [329669314667782341887047811617607129092,1512192233849963823344376902082228844204409387774811146319308092926824000402683062801725016971444870157894593979067991174420653118176847659636741,184593778523950712101905730750689678573856299272384718404111192792778533835461384146775324978915073757503129495777549389360890705917790754822,2542211319455824729629203019124684004737906374593688685496945628699959142751014963420704741947804830348903044681973209095,40242836246231619887547615263856650,348265037206904216298512341443082000405,1524593286639974214691665047944108922083350,265862232476082076342284162620258261016,1269244030291959321704792418636468296963987994231445529,356903639985527626072656766729055213595,2858428380248850978979040341165996125558812,27585225980556892053221552448247837,559537440815203397608053559843405367582118229098777951097994778657,2852987184798959339917560711098509702797346,281815159173355286669041855016759203914,3723877189607836876930057803869,319035490681676628362598036925857143086,319035247173919140771102373584718272816,3114405128404368115794575498863585692045426717101557881153,204715715884220399946194777683734075715,356243407532905944832218536410596055365,43812263020971992112173861098854726,291121621541481086932971302155921856840,189059430229699423678227996300269893958382444789893508483130391501981213857990869138670547849280970512990650475080972165738654070190326782284,2384860347001734430674677651759696778565965,281811264772427466086040667257717397838,68633035741165435041592805894504788137362642972021468564885029391032070106447501472940259626354579791,37930847710032937621841,24307807068381469058846105047862208944503783713333265234499923,30992789678530975148183583850994004,676028851321003410864318618896674537514043701484314157382159333866533229538587411330360215147906640891761655975876950,11585384215867164213047713033425086328270067759897720562075703534137538525050217052021215726725920190278936536469083268919456371881122135,204715715923834481203200828100095646040,36835302284206806991090156971333977,281815159004983351034998308820271503706,250134371140221600248795678167426143787016128853640935492053735773,2049155070433311888610923516930994611040513818303714145317828474018142,3026389329664077594030064710062274958899647012333988551122494079001354759844233195821153616640814412049466251057163245927,16226908237829729717828490520271210,16226957768730665740421124818311533,24502408677655787688965722352327024,383148002892922650286087305649073687243541895312415091,339710811823014592576067956,1383067729964322290150238304213987380173174,27719462521635375296414153841480162697434784365853714442572068658987768189,3026383171597285222090038848610163085363541806841384574465466111834644687989806230446440447623579325619943921547474999686,22123727749190213382068843521576820494615124362,11240887863074984912197657628619219585390287245,377181059268800736508475604873395809294997236631280015,119642203556371027525186123998421326225,2572472060214820866362760460188432332085138550554999973150809000162128535704453028763601307185209386490885087825406040509,309095714189263385184722451057222889533170979015614677019041064006112333211478439775721853846889723164452639117253118,24502408643805422017898334552267263]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7147939080597338588491491469936644525723090863432038585700431071183663652645715289383884713800727177149679343801463497725401162667276199895417494274106299750563607908097367306636862725891654569671735872870046860454266743026969628113979627210556171355424529476752885101266083556781589769680390826935118013496527304698770554584726408779018787392046877945128136540149743172145666957682244692203635395887495425359771038930856487106124460475952756924083558702311846924627900733940055711009446159554765966095873078717023352702530755200043181271170787030751169444321287932054314319280289988743320236313101082489146181218156010691944511524212229113940702806179487759524297390041450434916591092060791636119211601921752823341649999793434373565557596539900701332933111421123535061389648722345407518243483373048321098734565599517873567945531450196738690541796429598143768082078185077589797796752246809757419881225140054105242288475530531981986906331646582520405795505875758100394247724122933457554087137561176400596600675431111919797425115252605472779892628527470522716011344306801689968702295423093619629016719820031060242215048850664076842861287899950526078032646467222687562982784188618481083314754952479551389615173846779818980202295763003682806299230084901548717583293520773169279754916092141121071940974738392088440676815311554976482014857296594151798046639684740426684010628349459728480967713139543231119879015965189170435778452261515871370685166696424069424766947005360707708487821151775331662411368500121005706212986225333880336312609338252803659545845919003938446911908607284517458478975682767017910824652054177852908972139315716683552211949100786206098027209670463786058446759586418076768880865182562766725200108392494255229914898260879176363551659792455380034767156111625672673706671971285235804126838945945839828903629423978564318534856095402340208765914580030556803424591496888983566111931058889569706554767073362533645759307347231537666419891931749715928211396513815919603531430231596700858122995865193645628199302994678098667668426791390845136404433584410446766939070704495978975306681861265121790257516221516682643795071116681225540316036177802808826297738308176484716023344123018866587535775093353032587881555555093021720023392803249137651088928872943488902248302836003845815812101673906840139649889587886596904278777617613844295746192317895399917403449333951732202445353385612401371709261657569895396251218562749163474538995156484244531312381997867433780703134416182984165913678588428719169955742710486313375599306495519982567012441223968347382217833735969699778499001054083921848629636847770167561556865735841608501443990974624155445383554172081721501486348769877689529964050159284074399438636409200991578588492154083247300733822230263549683292952841614568629755429713330531728017457796397876759900667572484188057488277970085789115774258295667790997501213566490671506560967722551635234169796297087105332161813882038157848585656384918735360533676996059574030785167351242573)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [199129957238692059277636178043274022466557583609330748035258489346,41522631667882115703284710234559152807448981651864146373437158039851473415,25513108720202808276324815041835659463858299811312963833403913,37731410423488597046944448136419083669168807504153119880845440461483669610557097497678503227972062166211365018122,396611798474068551750986219417274030341372973915222672745144523280,2532112090638372259477534636772398364787086993312374219047354132756715390013217204387494936805243537071812871223731395092,1113221769898020222530463613059315412090495782890138800183107181894467487095319970546758003530109498268209,1077385854023175355161544536570220303640549454934384407624707356279046817156437395420663963637763784415797,96427856828202430009819342711668004930180967361344805863954999,5709589710994560870799236688023364626264037945,149277618301628090367081736320905654585784835271888808743617786999097520334635226018711406942061876857714750245348788399491837028765662719783379900179676767834158359131690095497604778476804687,319035490691574103013900472982969195105,1392044021322834717949033184746081969066069932717828721086953667227905856752575273435281636082391585677043861951142009748362117618274,369431539501632935951314051383116138505021003739137013233574458714165660683229529128662881753357594523330515086449252,120587176901122513389319556893259373131269912238775,2700703529128402341945454191438290191129282,37930847710032400751312,2700699541444414987197835480017109350095569,30670864533880307828740875900231047741513547781654967084471069144444428378239468645346731814122869748402763133415903015758197499143890580308271035628379637485574282851435780862,2601843856766451881405263102394783663954224208142894236629977163471633,369431539501621731212162945386982798506291724467942452937678968729815025389380643365043999954048292185571148752329519,181237399315404638158211202750792429971251141122865,11403619075983679029624017073856557187274852750042894856248910882661496697144991797672925742458444028197280282194024665610071666281519958,1392043343244412437115971975063701851801832051895513404323013900240423528635655108751060437996774995828060644341298157901252325907291,6269205881918979002140831805440933519889020545833867286746523404226528400628163836569412343951014067418701331375804471649393115223200446563351632771,2786595441529701806182591654997828965258719907455290391334218463867706213346155453,93418447403892561246673103870818822844775564840841249165557530090189088059299630771437906497802361582887609173339876284440948091714724273089,2700680932252473998375614826718265425271758,3744028739369596588580614605741551160509674785000025034406453892285584988330770138116057997530537814220078135266191686037335751960526218413676680715265107419172632883469311]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 695105123900838314068898120939700643944741233314735693593259710930473867218342956991636587175836245361684756160699320197815624940752492064575918287532324233482022702146826725715843581927059759948288233507903030599902643611888296907323705586214536507850238224847917578698637026225024944967041357502299671447814019488563938428762489824791097048222951340011123902366313384664190306416999005292349326502502346215138499866700310486936869396462175326820494311426190893627030583465277613014558611778789960545286428138128166512377301809000994687297263425770239494188199118851747778132187212829525275779495158533352954505892380785082385988345434492480144472704481832802355066704227278067500541588696259914122932261146395102778266622800385676774937109901502741086335572672294017994989891825925701762769403790269614344461926520691521713405825361181229868799937455135603076594987555665098123570585224021098078437752001279811553997390613110730780054649692584572134279948743884327340191222864511021142549818541958155844881565566840181108377457485229734555613589078221782727793586158195310460481604116242667955313180823527616167959657758896471886566495357451293656179280749747654990121146975368371553306196572953873310946609636666695207646151391313827886772852251375758033407533508578719050809931168061313369648468217323802989774936504296763411759373154516897480185376475362145906575101484479729428665255352851433988503523461072910152812298082101473337920525407551529031020420751831271059551374817612291936971569203781787671950620881557995627577667004918881948661834095168207566622352123605827677288076706314446205234578678706355688765707737765058132931050198521566687337241211543479920352829179054169462885396853200432952409705668008259232196339457976503608457548759108570786474381001407338296164928942060258833122909689926436998554988221600551625258558192519306363847515965081279341345817069195962381917615417980904480543791177894966992915259444548807178303609360028993364633489093159963225242877361134893264319815487724532921813588811186187567709045769602097079698431555859228780332665636939732798648139758034554885972403761860088530847653043343912984592900241984796217817363044070244567554344966365705004705346368042699661683876878516357353460839969537193276206473829982405412789269164603247899786566671358063783984133784552341425504750587224822682343086979855536402765717303676999877061628349178557882217094405097598958062796179805445205251805843161220060777529738285771136624864863635248452652300154950035228710345474945415240555426215488243375688937631239632757367137711478108047103245664966810969710509013536659008434967372711200680787300385412906187764158879889938863526453822283482600249861692414016864131187539012240415636556559216944683474904495300630264534942630700871534866972628000471229454032577977482086799758569337583128108419144556999412474039148880445988072083210)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [23487368322145455414947689300993450422612341699636459221204528668537449835008869282275938580953498497375591867794484923855946025317538844,55789977584717680951953928494388816042691132218962476716901747064112180202758281770278099073153465277207291880344357482371922332796490060903559940341677175582333999,484804196275843040406510657,2700731442916313825178785171386556078365768,2700667639972516149216885788647662621826131,11403619067857978738431178145112305210002924551797818433890867534913065170100934004881311128647532023324407980427805190706956760340602018,1663799498238667196907264346608492913625017453252000734457518869363839262819417021279529667673995098777261663420983899231747248856231,181236953251482061157466078633289472851580925975727,2700641054682166295609862784042866656255215,249905005630645305594903428385948310773,751327671079381300143742187551607743700505094623698166,12387863531575217121090843602356140573132324917887750906212658019332217465553169203224856653481038891861891276408939021594002649758585328152122334466,442665837342659405557307462948693549225723297525637636143500959089,12776008300748285719172212175508065496342262917172655365490,251255722261542872708335590733578463272041321831052615345720177343921068874996316738466103909392455923519980400806626095862961647758700670352504590756953831555398885799888072842643,462411892030513878063167093139381755285516127913240594503684267433,11403619067857978738431178145112305210002924551797818433861222949822972047382139911364545375812757475177632653750235599464391993517514196,181237577721366226403196335040818201715854726864341,276441497530007705609345784571130796420073815626953315785154732610474817428425630701447256432145648442535009255386380356305162721652528471315638999801331190173553237500,305338021141392634601011914720532807755405741699210751]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 580841923669034518032924299658514990043809575981375958749417704634679213532493448532186356735415139108520363725371563401789591766771437859523115567258161468446131845662918068848769215767455915557092685980108230679312435514890602537230762873217549682871497784421456950872496680873372331826569784270163832778629700078223510690931346835257970103182820380998776164810073726797651463110699362407174852282368130454986131241222347766781962465510918237884344759364674068280239798340841558146142128435308537546272201042701097447831621198973563492639119164465763617883348392820282369823314230897251280972412010200430881870198703279205521073891390945923661077053430574741275336307221085264362593741258164963099340814158353508828199109041004654950496947704431880535435600500534744533900166671949377142409026704727387480312611758943125796279848463931259252302421526208540292505292970506238917115888096976383258235009754211284951640696902958416003915341114492639758353970194464091148823425790647252775912719762124172486072400889443914872093394813073215561910069654684554894486169577418791194170335914568415920072699452180913408573361235237625707297958107903726190358216150275496309170947565367497883205846529305342540287024291014936309552990350870070677159512353125558871705609833614539891142172179395023916518310713137754984942282867011293230594813887032989602478581813494772226035787317825276480206889876437527326572227760004251878599782162721615876453441217591710176667051112971654022764986482477915125276071788404237936755004306466618497677050080243102865402054357543791075485317814727683777061191557730224932766954286828992930439747383197391593554776845830674725874344072763606347054824136434568903976317924956317624143739172127572938492059125085143806141685566179794217777013707681859314314683542190188632124028142244894314598981528348270570017557600461681871194723059806154828761514925600601116520969859067697957817750169023017128713700776951523195992799524296115249276041660418833407886696188619676724825397227800049698372602690812439717287046963875833079007360383387975531187278165817207238115319671105877958532606568704574584958585465180120641302013082191821218255627214525674506429805158622974401592185557416757210718710038892515461311818625704934892704506074925327130740757240121538186896513834261005366505460526479855119005802718525717325460154867796139741723618526356796047686188981919134371827684619573497419976665957927765382409324590913248401681876004398794661260952054402007329932728309892384824630862314426695069569832996844594640635342566588054502350869947824174616423831280386918477222824095505734468925021752353245487882551385409877836411904977147054517871969436278337637303076553576105509726992280763183393515516074206995599086563393532526430190520899912123723112731917679966189200789114429251170118958319828)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [199398154735197429860928601628237471308,101481378050664178655976190790501503575100005727336455423694094494369525477811562112818025705316670602132613336342032454772854417673123404225667615792719,7098830999519102853588136570847777354342848825931868253250107495416116353156610455181121233100891248970718240933398475122451047056218495812814882885334655409816,1392043343244382170218649675917029444580435125951882133039700067117062017502702625898992355445893246481644611052757650763703331692226,27098517496472559311170319352798992,2700682261480469783291487730525325705617174,181237577721366226646704113080443724663487381053278,765283921132687861732746066909747796744401431004194062107425207328869917656830883226132285271589551545727429090770456019876159079041471954919389,52380518932220188899174349805021711089417202873211822989489441841769433275542269265332048422831017913743350467175637123295962353454627870722481862057964,51629039895333143175437062693450057420544389707719245773774834,831335448991040951549756954955788317287219246918340242830902055472672589524857622963750479619333051706205446505823965473453051020009912188970110785853431801,169927166044468864488040784147942428563842879944978361003481227491809483464316550184335325594669738170533509920676178429774766079]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 436376668375694390665065701745544879546173692394515543589453201154343314109277153192788972808685810683929157101555009081110361500756697457417999579229111418495303206295498463944864013725562539640341852808802979559872112248999017371364711097957121240441006336287047593368122830890727432661548256333363940539330121108384978516722832151740869365284434664134539427790620218734782516901021210274317428529502202369178795191495411006040075268426250909695592454002815320551601767890101277903522789726028854513642563111914258261069129221962979724793087680348644449555974357603801035826079539230943746152792329853208787951432375181093856866010781747457361422798325139667636552115128705024930042226245486680288654061097691483132965840437935736568900031795719190900518707340119327915177860978425442897927351289666213315516941831784324042374939963618071253388100925402695153999010032223141887048551422804480644324504222517924818759058815784708686212499981541988074991178177427288778908133988962486900484795513398558923140481163713142960184676385575341612970188963773988222936058678217081971009168378139423857248817296086200679552380071671397915684247053856122489621485856774236480099959799570481167032657247233620588286715217288470703014691280365649179411716736032072657311399524887471996051682739602580589169835000060769936058044623836525909391883210672163623978829139700423970600433541741696204022397916660371628373537136950527924654440113683261913887767049190641836865131049733632088112834676956111213314018741342541688116505339449329234076040071197329668777427797193308129952752918296871808133357206710821174181144611282715028097523726064448930136498185362435644872080292260844485461569726097316720645666946879072122949821728889878821118441035593987793270626274512066749533230155420136343220794109106251608719930316598517255710218384589119053190090702712522247543184982149620509441200968052230884881321944080248535448070408320308525072740690028186589499609460242227295765415935531001785007389297696036128029444904169566428356948143859893983888540470573994217437289295935997738178345593126369907269333702891994663956555089895671939549757785964192276230623284164585970781372345567601431099531561420400705549589504233849448667041271686740778983730281171344509118133060674211196259586170573476606552518239051144182714402032465641695213992469649910976243116748889187957550078993016807542765832696336018394609534253445741793609225174178847176792377119763230832138658889420045391737684523904041700642493753866376815691943773636321676924496153743456798162255256139781074819966395024604361613073489036205703991821472614118282789620984834114866475642408641366726554974429445743249246846954883015922549481822132984218626458336441134543200868068686666399833556895555004116912872292130632993742455445275364445781)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11770763109538004475428670007440092314862506571931815780378,1219657083940788582862853905121800598069352,137752015900705914540324442615327036250810906648765,169927165923386495388018759267215508371635147210923111943322762099250734558435379138015972438446100848584224506729848808331649250,855685296668601942460094853574737825232595357393460261681352644417871737519939785884380332151861397266672,2700735430600301179926403882807736919400701,3026383171597285222090038848610163085363541806841384574465466111834644687989806230446440447623579327833661296783678087482,1392043343244382170218649675917029444580435125951882133040604913791442927316846725556597052043420921175366820328641276193534843658646,104583144560933537409549589382507053858201013721343573593537118815196421817443647772746267672893059225114629725397823155512502947293706690978,484804196275843039869641166,1513660381019859336289918784786454227821007,1392043343244382170218649675917029444580435125951882133039700067117062017502702625898992355445893246481644611053495556575243163247060,15521801962561965960687476317834692331049216889120664333480082830722957391354695215032187693671804303875521650497727369323370437999025892929891688893438156752412101631866413550,3026383171597285222090038848610163085363541806841384574465466111834644687989806230449099309322769608938937046357529174511,900985438742169208795271192782920624634443411546513912,1062403140235120903183707368132551843043825221338845933478702089027360064779099654167861997361164454413451536111141657147745733491511571988307732591975248112399894615056909013748916735]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 17203544419650996181991785037479573835713082405167980579912324629835879536155050630124792755467022144737893526452514125941009741656716996136258546997472967301621422191653418082668693056579493597162432396588229816971947397111080694393524311123029593314836069797975576564053175737505778430287453506539327633436828649789714736670284922495490246168457429123388587949286474988168481731723636627298806800000354738784350740754888852461527350924719070528831260230329113870720768362079584941896331758261486168637356214171444205049880418079117101281470679507335972388155257840256083727192344414827693057098631235987254800324729317281483600233648242407339224427410163476313541418830792022132765677911183427465626692070941727749688516735551482658147727014234040719851540084227283006106138643503496879788942761203375926859359574928218103354285834343302402382675834751943540771751296150747337102149733682850475031906274380415340662835648657860218894206773628676562642446921357257507551567378240218489323006120670626025933159375075285500046179381812153740325608707431900089486596510643850553904424409595855763689529326276379409191582729359374596957806206686872302543940899800576459845388243248933944907790320898648931594879014443552250522784566987859018973188753361403854283424827946786084830868082258351033342529775678689109451549892316886919210299814283241128716521195490730954008656824257429259804703462179991084621811463609304745439985572627250957743150693511580794970453817952348218854452087991772157932699719959126122555805443448805679966034623294507201256293918757793252709643240263521658874851573616832269547938525433522228448693705388103284062894784277738571057290675923180073620001442779510916750984861650806409557115671282796265522138006572730151712085857456374084084572972455557920340845395966491906893846510424832823236933585148275422034355288417708652661475306727408188302922361787352514396121137477583098788038945124261561031301510813909787641961541338318931571468046044684436311919197122135334253480055448689411725295096617448149764536583686897635854154960443105495266795608269284439578727500212182068195754229046949789185355900458443477736865117318855791731677468884887443483753592662900690664282779284315150985043375819438343370730526291923701626133213802345591312466939505901215047343503916274656350076326135898808845895950632746448173724492880562837062441248201310252609458720410341974577512170939710932606474340932830262684390947687313006705211742108226132692336381870816679295793677261799536251865569605185885268953472990276998443923757242801398733295637841909218226736272163918229534924254962020636102207395358994545038236726157803100109266343345204942055662844223967352603899930585633113609152486682837356586687213625818820952709527925980827108516840870611938834260613259889666567403604195302475498565012633744589824986676)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [30992779767755925229732102632579634,204715715923878002532706954744747434651,751328401830199965595201289394025873053751355124294336,319035490404372014933574755810274190017,138255371325052250088146331120909689539,30506011843208074879754457489089221,37045439875956804002503,37731410423488597046944448136419083669168807328890425663718065011383781594293883035253814502208053009011343205064,751327671079381300143742187551609514912241527158022857,22123651519957847875628673539332197782985384650,59180199740703496053451,1383075042016531646354468745133006284399312,1197407569992621795658484658882890735245172730359194322,96426042353473640226272527959391495109624083894238692582105811,37731410434693336198050444269759082398448078523450721559208049362019075443179646654135613811510390768377677325012,253898206473026326987016376494206001878,2532112090638078680455964196729891126925276923342393516649645002175133445239594267875194138861389470824364192881698775784,26612502229795121375705987180405496,169927165973848152950325805391288605654436985390010012362429470914519731622155346346321791071387160851191176182262278631553344387,22827841759911686179745977343227690484616483116420657528535808801915799351999873524627,20447105379826709087809689741894607,1128539420231766321336581520519413645988427794913272811,1128539420856709871244934625880035090931749384301421548,1392043343244382170218649675917029444580435125951882133043318790882942524441809544610632588876845863092851810129180316478953681429500,43567705290838844417848026817733631]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 525167394893943133929547799757444048818263001107828294840005733381111018483726996312147778824171270225359294821760073917676239811391880638868112674134747860717002046637157305306099923574459679158326905474630165908873967605266187587564953932190291673494061273910637522906914319561345504500364032768398845111722134342684598042893924884585520450227630826946219101459793623709012347408262285980126562397855816061885599970023012112962125898842715339044591806804743864358466373880987166771580445406904116781446585140758593515831067680730572246052797906972371791734598063662778772459839134665095023828581871857152109242983303353423754593807105366049582469731374361515372187448503903644891424593696082807315350760993350729323334435257587537345718294115362615213828817880209289124789090282902960547382776330390080033032256775575361896515191634990992550453677559181120070604753636098647422481723307596511444716599727329748355332959126680206944642090255865735517417339656819856907997504195272679670065932539215913975824852496014220396353001596714061806743027089790281161128085134893167977508572798153180392536859313154362452964024515404831724233378697068298329073058266243472895903036616399461910062290047949266293598219744594242598594989279880403618870613886111604198565943265420556460150571850387449359842027414716034453884133364854932232258249709166278685143018987538816349131408830652582650066647161797708078765101965622015462346826274391559710441807845657570430850237443520560675215825972654622346336149708543092281078721808298123310680539717720484902675011305209106183967673503786411854908541440631996717803764157798665716554866298724171477744400281633066012866112487965428598122739106451370203079877551057055125710447626539912733672258382296035739404642262900114838592709667030099255325336885140038557405122940932089360871486097297187792383493512584301055333696599755378880631276003754287043674612869307341445134691527637613704456692618987999662536160516319830283263449138729878448088950236277250331333599599521893601617648756714781758943909067121416606963296627362140224471279571910337514424951957727685035073022872485621458450020760991590398975530291279399218814764296457315251012245095976934260480055672208801866913243886041710659382361733631400242523250450523661952864232390764640422495730220664700092778906502288721776587174630140962833873118509883070559149163564272296250209585226685924974447961676832312803930706010050355930106349105264113582157349463512277075683703125766401426785045004129725796642333793540454912909068052041075604702101958797270502340791055660180080656271440466609945495750372487692192265612158261893070322329818647365835443947878190219907781639844658531971124623427627184597333487039339788616071500866796057335407268507574011933920075138516064245789631601893844633973731391976725633041822813424818352515712279459464622780320877671638718122249715559983145)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [303473439558738934466880557,318191525701671126990711474812215230583134397955114602304610672535713602050742431746875083375342841568319119389065054746660938872,87986111241384520013652142848622961801922008913767217385186541,1484780446785067220994414828219895286420228250608346357,20743062246507140550295258699611268111771868556020887688393891857818546054847347660214182541298573884797628176177155625035036,304675872088404222179714336,20743062246507140550295258699611268111771868556020887688447815043970086044696115622082838250351635561776047547015931417961854,751328401830303414092227759957897941909822493971522945,20743062246507140550295258699611268111771868556020887688393891857818546054847713303248793197498947291020930488835751995876787,20743062241583242628015814464776633968641125105225164195940702833548373555404739614330053541611888043474041273191416929035739,31072162645232322229420475441736968763061945376244559699895143022899247303591844111652571379746366748906708460570429580486125,457057254838738064913299746942956342330478238943730851527539895899380651251555105869830314505585440466494312277554533486276608187492614696315920225495160972563651339775]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 18402831731081860082717670815781684276121884820830631658184035532637325434197697889427950636878621630147760677633048863699357391157237054765166901948938760218813991262714901732552553695659979732835310435819794024177265635879909311916075986201209382304896854103009977294499196533269466867360128295007518706184162235508039306841175381450538208869765518384315152281424396017309464543652389486332241665806907191807682672001839782068772792083197194743886682084317270417486187973327251948055322394398138955842784375561418169500036767693870200101620229340302514441877497517050303099184468227566229636276034835438402135479348690319175264808961764542773321214947915442639286144706371271350730253862151359133532060115586199725314860264283995193761913152181549093722585456109123811299713313016900364100837513834041617097627222615421470215050295396658209932231874486703945537400872187066547845617088405580242453561872111182902377399821419437807366771204889308742569116767069405842098967729940762139214886077813945508557824968805799668440866774951049209342454774673278846662879902978500996867021784402336929269044860354979396983791306614422404798366521938625731991279370146454636153729516640767482080038069527759732942730550481024785463174137991797271282243322577223679439130907106531931092690462013592128228689702974294677990916416001784735978190661184699219034010493638483302333656980462896507945052088635875734218517857249234378766619247361056777661826708190822529542611212404936821788792165207878690803715512608143305203739156883155410832340359761008610027974300589563486138776038130757672014891597122699885208208289025052068631186574334785972702952048380579570710827960407096235072213364036459222158752197706999118987184881453553221558867124351746096140488883109432260899905128940444544881764237500282651810994890468794672834199953917920683416244519230995908845775448236628170991096411302055404473611611694850143880943592455643777317841430714944952958830188544948922008821460928145857955369931101839587616637687166789509924697367608262779978481959078353075306395210130904226093338576419936147157198746868426313063359020715196636102727962440660284391014301408935411472013975153351437968184184845979736317396042814298426322589680072395841771060567039443152823269636821465023153140864554016481088354540338198629686334104782731973159028883866789090904661588352950557110919343806773280976259832691897107304265326000005900212460324943047220130412069058768487193678695061167149602360167541481015333381609797357395052548291345652204107075918939528302237838802680144112201571790442651584891170137186948232206273536738332795696181723646522335758723269846967652933175653949693184261017911547359130476290488291098730514881748464887236245685089011709612634560764269038401534925614058880184006931871499742791086187582876978765)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1484780446785067220994414828219895286420228250608346643,204715715834672573900997509266607875605,1512275593438721001432017132970890699119013772252631967191175505445729045095998272065865323778215414392426912543744455388447799285421542593373725,169927248696635097405832746690648866312200195287771548395654825097358362071475286684546219623456599864439349897724571948482143775,45617703879071335366191602147380995179076051827813114231166767516365738041937354497032556718424994717340006451965458726889020,1377612576890417142359527563342537069045384,1312283015550848863655619528704559545853651,305742967216069981009046641445880342386,4642603440591962072305235530552238147410446594579532297564240619596204200160138853366365349499917441481942902,37731410423488597280620995115189122064788295676445864389086440237985782104892400930501357909267560660881337591678,281815159430835933474880638420690151296,22123651519956306293636000206523788764974098306,2052667653387256216754688273913291515963268,11770332089685969477380035096543505801574752521879648577416,99641929076151468717825818643073461408021306004813782291523471,10000216207545403293474731039122874578454967929790163320094719137265831806948328466846180848409260852106078098,2532112090638372259477534636772398364787086993312374219047354132756706410547157443319965493365631328228940105174187354003,766335836255271964897766767335262818251492733767559063,11285489353472046257530441827488306965240620953,178639515694520422789414701805059949102581389696451600773474408407460237509016624624228297759478824667904317075261009295221425069477366704028,5909997299839879846613365721810971086833696123495664592804,11403619067859631590193116784810882956530313582630669871288676683675363405470836409682631856895181717893898503039387819837343364703954899,325620307414937585267354615390794557353357838558059703085390501572802397101716362872327230533158692836407345091105011168213837793,52380518932222050605889262281738000894304039094103199506449091350139632172374408171745456045294235924236274387896402295881067674453248216571305888163839]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 33427941500270827315619200388710901469835487712062218559680048082146627066994820365011820831521662764782587729432890415387279855154713547639618694955171359257024771041491397662952370381478333057147117743025537404682225380137745136447454892994011837168926042754474683539769209577560340802496711393309922504819822873682709461289136448366344279043433830034412564598366148936315534594940403770291688585494722430220565688117324919897894177201767904004448400898700948284374540223624391582746708322196279700227848592384059614720853839649294143305159240537328387330220557159175643966638740814145466452810203896367100158932680627964997026652557603830182858408249399730867197353909574169922607241413449715659217829231331010307136800282689990492687897481357415699419763441638832138558401273193215078033828640084788368426016019788927992330915369065154995677483416718572876843318861735254764517354361460950423242741679180249417078297147657888628600255329607191227892245895619650812610974410374938665176699097256790153682874594385586707887858188575652744119792567554861131957932336631543818526638142440140794111566025256151988787558747921956186767867168090485945604191735376203510591710468706498933044827038905397812883950149215386195659201868433109822147728226407697482365254918096270110184740067011575004973254742634600070759498954872692628863849699544193427546544393553243226645084012856303658770539767663464204991110150614297424061523846819671174404267552827100750885182580405523517253062422736877333567473597153259133611535446093863767660036786217063573137784148265661211334747981485358526989215156222303628648338748947201692076716426307242474946081166255852029815242925403274606228432084533400119316596367199992003082239100553734438864401165962990444418720536122921481828211304434153851386579330976968078452583870999181263444713790238473615974789923833208080448047187469221540572984768866085851643834845761328787044705843491578703626917873301267419058054077742734726941624675930779525227850333527213430115576855007417510176834154613164269332696113129265997892517979756765474269154966377569343087119241795492385275692335421569120498526983056519560026061186672310336396494426472656491078196105678632553307905197580281081886322209120667201464614476227720294413308862628538425983162062709132464579960748780719634202862799667794780354299504030833176298025695026309652315482922582740218743228831410803076986667024374811255620989681510923228160448118468735371544481713852166959126408049485599610628354992808120834367958875405047523648405146506749490895441063947140214483520584845023341599187751708283891940845836862180073246672918264974174799841760672228469692544160569651057352747154537218496880814502084104294791422960472700344029131122837262392571528857181869643216361495675241480066339873786034874788325955665608922995678267352873638120886698008095994989540790474605116302344630832988)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [20743062246510146776556835613357015000762561125933244122257674856126877858483664010348035052530759544005493394066547192998149,696981374021574484518262312636021608327433,11449101950999631614761587753839142593300061129893259529779596835468036106290810348365511432676487345495069954287326557252944002828839200,1392043343244583914647991069447132503132134610891940952879389785330954519212849372624263217383416971100182898637794480012306046626222,777481973457772825575759686159793382259166940464786716383532107239192885122826172501960805996792753821578283953064927952259944198973820514707888,2085217537144776185525361020072943565651086927583357709664050179494616614853100038146590585308666106657867429672598699918869219355060,777481973457772823544830475933643596673049234985380943574490415234643335589323639775409005067011864992910203983850130453560500920945428406577622,74707048357926353602618946255309000194151317428041237875749996720373486522786506399464184959154017207921166887417,29682494057737458864345466510218594427187894954224125650841801125714460241667913418631007707381792455325152113738845815872152415522803730422048099484021729893279319242657868287]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1575792580182399161048239061316395218508574922123773202159322155068296591810703617703679491104449246397750881470032448249694357240807807762562753999935865052758709625384543188645466164736386585580309403361500051242588023479431461132697186210290478917914520717889620918575624268015968527602073285180019194094043632424922857391341457683464877604297463080046377010499906449891023838841711854498962310513764223667459101420642116930396590280840500762027814219545891527104596162564578083058745414817820563432236978499412417624572067441610582235843387679151971048042129787399491843986659366885557113661222031257355808396858437649204457779400192774086357553426421317516428865224883975487791810114754624144428441653899019262729155359962629479580196071413568262746171742433582334068126225808729862187697319297660157903437670317155978998966592672550189077931240453519901998158046437864173683292128942793906326702704620737792090750192130550908358188771019249665742969757210303171018295954179021839597626404698482871399174545184819335849510326093632661634612313984620568885184940328633229247033787898150740789558303613902959897290500378196547138212845981555782964383230836754164194552707221910674734583855088865454780652350465243091945544620025390534820204973778627040675135613451948297951487943303536611998202722343944516703214149086636783985534407220240737155939968792301156814389456651587314714188529158940504063908896929183273424290270285163684696866876840913179767801779251228501433720504826622796229673671684630540881442083304330684328565492721857513673267945865534515037441483341851023614090367749736877964352507466204506068631044522840257045605571133844551367419210905580491375827498567058686520477173258191714727952219139652412980542787143738176884176880635545919755290251816049762802440496318621235753545000485959739137853937556252442224163956199102239206441124493363033852132460138166873278280081729350437209746171355444316771612665213172151896753745812803644984662463606469253096328006216663150877199829041955289458078639643942188674688108902741853689316077342948533144223609674998442395480848136006911875500872599145694368102288814097015195501727859280524087165069774495836173811480262391807898213734245053490526050522518885465442971090578966757269117067355411937529394311038549736376606233532592780983003837786934325240554080883239322104545157084652797289234968197346646507722440417718863092609207300070013062521590782404457109372699754490864143362656376851125440914047035231024751058863491809763166417253241095479495754239433665264842201818942000222512892118915855830074433676448722882166333882632655309479341688668975124115224791342477302319850947166821854562490790622059054815301065595750086051990239502212573621126466779620816070768477214622558587439204811872641992172352595261)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2504635087535698116875325618500884289170031,2542211319455824729629203019100239075698656131771825181853784943946501421570872931065353616091575361592245991674396912252,6155100778730787670613280392857076395180962691694666558261,20743062246510146776556835613357015000762561125933244122257674856126877840523635273948838347471646515604590525267997234408423,20743062246510146960054646131810134202779299558078009345768194916109001420535646295418280770950187078580162177425179163077631]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2120891988043855204320829147078595113161117650642294079355621346217785379987472411543291267914403919601985308956692112748604510422896078808363006607908058948380771957863005929199922371392958915180815735878188983560463853169846316290565960848046157669399054976479977984695253681682530332927963795602153588087322424284356088706039010147438910879080022373488323479165578308824461559081957805070821592064493746950727257865674820289874368850542979098604481814425591237866542231719846438894592517118277495531663584897603612162500712509086152618382405738778498076470368141505311610839684508865307998461453668878272808288403418896552229333839921761256482320434138563737468763254225476621181815754971668565656330161265636206201743563945840979862781749663650946062019894918952468733976032619982708289602811564716301347649754930685911539359080733058923060900026555079332355449018221752515419281301424164055895889191967804105758970216800218811900041838331758709822886233638264423395954988637910032198886919768653163444263863119811804926222438821054331921705199054402847052469303269205054062813531782167834083634714086489267656979369276651559577039407015087099322428342531277438194963802506087729026990722174879550510885282983455216700887578947517454244540645489181504242074330672289004219620897748587921342349321471272627394114953422402657580040947650029378715987207882232461308404818164310775380765905578751830795596048785767085627233342021086091964265517493677845210409469017372433948700816322902766633084368158379079314970424313734371491888391038355416510487997301199439290116620462457892486369959909304652075305987530855461930363186622954390226781942784364842395330286068008988850841799957796099047580328496141647215147900164532417482404947256604854629081394120787494774504180024242672280153869754625089364510182504486086950787772881652380241737844342303014159385179333030240311580027205969064028675458933690213496254899734856841545401199527188586454875780572766550741273044875865565089221555070055939322042173331165495003118807045663850948373416332173423217973424205744592358767621648961457360664171904376849847171396014644416568765863431303578139186699029481699758703944681922697699869963588999148927667786358019601369241572342868295975345144210973677401717399890162368495894642928632778274716564491442328613392758740764823011112436684901334029925725046510837210992853390817648188131699644656491545658556270470498047308863302350736472391783589988308114545405713608888809486170487123922860235305386516895444561728189917214676501562869864497159611546359845908804684651982904415623030087692803617343127764591848523747937978744642313380119647208445901795154002252215583147418347419393136791722490171831564866649578074927616306095345866642378464695245362629)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1312283015550938009848067245114679184010300,83086567492511345271116615760311266439,34400789148326948359630810229419180,1312283015469719225241012865023169052814509,80356661767205337177484018213261928482985783280803992182467798,1312283013928137232567680056614151041527019,329669314667782341148637546343317384429,24502408643805864739756103581510894,98208112355397276710275019978949791814827268582282796196804671712638310747307728213900567585333370552182156649216819691717869808684219046456131672190193,11585384211805057906739585967836520550194696642379687984129556875964439180324434097514988471920012824695910651477749309954949209674329331,1512254755653934479137301758643950667775418496233936405931005047593537631304462398888753883388984244514793712533734451156350998063383046399306999,5013505148093943344390850538326620625243209255764663677443971378926686839551686078333879760055234941387017702380404845821,266529767695598123919132492766916390148,204715715884220399946068659301981498630,10750260579672056728750095221348734797325020425,81841084381753307587703747135223594384953084408600807032681379863641417963217527977259099700384273796592895482089594209291592861946342190174481651182860,282480503645017114393978131307567787277,5013505148093943337668335135328782477353674351745637909386926330728556333002270418053931074475152203692172033963384220943,329669233399487385192874699813278985492,346278497385772159584646835894950735125,3733778287938067680007212084507,376389405828127905732431909321849803206936465398402974862698982997054899601311240095872883930185678666900793048968414957678996765,319035490404372013900286766138627435806,72302140753165128024739134749668199240094040574190920342222826132507473133128540133354142725673270644800481242399,562241828791627243860728265887783224421274771226799897426686354240227616815807994870632693837316323650848,1312283014171645010607306083991334534524193,11403619071244403444655823674425544676453871752626795053699372270467384905121676132026711701443923773650615017692755910580193036146421045,18913215334226889645167663849805060888574831927,2945653665003042101881496248761470667533625,329669071140174287171688991064904445242,2049161653455902027895932178998354271370989974288733273569842117586238,329669233399483758415199645759977303362,319035490404367179230296297297333464388,6394115464438404652917508807288782935149373552606820051689116664843231719251861143642087977847290632196385543216149065745207925238624620827826564422,2613538739826772122839259407100859623943495,18824324433768419273541641257102665,20743062247741760083631319670940838032145093512914063869573800466988613875985682910336446560321832717732228247146295996820814,169927165933500498605107770744347345159332606057792011219548667791967082489420359689960654870556002458160433629499653821995003241,29681580679592295780985506331013868303652735481842872541405073624978911455279847744807643278099807601612275593697090127815033620963979230511185660623411713580611652888129809774,6394106317946052337171054674703836715509825286002510931562898254161392626631275407080317737049209712949682039845600284406109160666894418142843481467,169927165933500498605107770745167697696613760609567641337781904006054288609536808663748795371239661184850025940142647748296027516,11403663440052214386416051208673111474547645572796928928050548799628973286535483040293235350444873965069989390584941637518635555442765185,169927496592627087236218089748739550006569244819769176970537613585884294950353781803532849110900513700102355515394815971484085634,318191525701671126990711474812215230583134397955114602304610672535713601584839838061109502544983821891095053409400123499854540163,20743062258823574326367266949394318060310484895592740539392207342349071395929792158570037044782095101918610771123160119094662,2990996126347006224572701945224,23070623496583703072675683949864949706299823087027781803788735681123087225484656881035,291121621571191648023484479698232913292,27747594223915741879003328620473745,851497285054312112076393500854690446336148325219061260625708698665343927082310647005699650619876242922551134959050050188151266548766635847262468088958922131,2384860347001764141235620428828700319624596,164834576129963658044454643739103899032,1350324848062409468033477879998450888617369,26774781336636177137299595848691098,2466257062254640954353794100636,91720290224415643234496657529954055916350954024352,3446544116742809813353319209969514515738418782739786018807546173729927877500803949626655902407401887362482165304300473544705177535332538563297412736342240112115,8597335442856528990163411852940373343754327146287627994304219143931808073454259847831615653792896393965176965848276179473077990080935803168510387897421722655231320570947832596808640907963352536428031]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 105275333964120226438717127149196728157473273246538555442842334147467395223932388068978360218355400158249805693658257854665118294811163124120282643033422821874471382136063244613661084386722540539095673528026905102138565544296840310596135357046013528932055581699176981922196463575340025055153226516070304550590126647782311170055210302043013097954883547178639199906716880309300166826942386513073727128497926230278855242323874329690323400546657795983156206633905243298256801663061677966541304391091271519911576525954239770589525257330374967048615184768766995469604917290184324795787809207533270226160317248859050898972078957139722976630007819576305788790929595144160828203980302338126060381380936182315887615815228596297694105312430690797765109391102609974913133047209389187754705040251304493770300450976593647584273245403377661528851859250527274953001961072581465905538307518542409945234961283831517574900190143193820332409788931789618405594598671874409349458226122217884451953840669547514620980129610814241633845566159890580304155691051693278126471280072279927901989964475831972019666408083795751611307953434697818222932537761777747213719932681572651221685849470942681591689498938721342601765776940493395482073808294071293361151984356544742170406683637057524466451455596034373508183543960480947454533567324167879987604088137096793100038565867433971356931932719786746712609963666737010461503400428743887177535511529511090979154571377765842310222351060083759686230959473901290834356392137919616740680311324088551658337062796049168698504634563006640893000429669687087327086425416000850832154848966282004876265939742686883786982312571009058947675207441025332302041459758254123292562161900109766569231877410853406927789472257325788875714085328116625078957749977798502703619149137406391978646621022748340286085930346848619055770465360315633788018107011593054165045666467322722179468095812828450741868002907480329141073456027532947084640358560085565311071118262726702146051032640455571911138927098787429665473712432261047492494468833390949710457551258118123010434704399140814428789126785648860245477544148609753889678476998766567096017993090996507390033733597505548915833660305061735165865445549626190887733894610501849882801465340538470441529251299826604320093376053488017161878889904924469289317775964494630854715351838874693607332727494544688304458702998997416743785428586441671095358291929928997050567114987033725405257306064033387736681162314811652979564635603510847949740103524048527434447682990892893179614624010144473898517934783388841210120530823649109423577824129942470109151713273431801234533387672976289494259733523686696253010607443201791535383471532810285034649632588040360200674259037365426489789997352375218009172682993854969244754271971581598179809510205985058842708113330599212720290504838760040553234584200304451695939873534884804476157913160240674615208323584519316895089066590948354360191478854698298021718305819378795410431011514553889881456640871381827518964584988811350001533825534813614010289338339332504987842442699342849975782552)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [37731538890773534889026888787237940476610402335472204899504325876154191899923947203504186298822403317709471330076,1312283014171645010607305939876146458406686,29682848732810015868547428800560389709445639931280482545886615582568526186404891980555695570423202731517978913997800529941090716339142303770567101608899776163076634302386122530,1991982258742719692760191276926490316798186965541271249026278644550871994523939597784112361569627870911050016752607608692674322316577297367911662199006465315824829213118703047125610277,11403663440052792850736400027696548032010352711112383908585918597751617382613049483610990577190529836935730186906675081762747649529851903]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 13926243501525690833864063511243776449897716112211777623056556985039539492300346573895924000608203537787932965416575814264003089398320638143965067681326519033397330130686721177179455754142031081319361031256500555542080759707549692476262148717996869824932627076997729280233499530951422241806498266241041823432104594528010849804128960069036162915697197900609799220319004461482570787078662374303981497227771501259443330198990420564001294705727508345072243009810281835218932620447174914556257659903105749382561842468554710115991114516029970014334604800544906189445931967286993733372266783663405193949456001645490669900803561917020095812847302374368606603231325716722229214809178720696163099745045436816445112481255285706186998984299843471051930077939156940108873990387162165216669499977366482540949248783061014337835256753864481527993108293280387379418870405721218066752617579294972213872378809147036398359830590145130904477093736758981341361046496161177329179396998616664386496261267764117240405620501703469227772647502766990549382004774705974894438137636747379642729901050126568638914476062093163551181787543164147726101336083966566048378035279386687040946037188865738380169902318004248809425289160589666531036595800446819724688673676841239676675043448444574407499579894048933499204008992957437854324923414970780588997769562003812331672411561630920977229389242676678144430721949526535523235895111884148547843027487479029053019389399112190238975282533708956861104906671948114997152705612337088823927128968914550110062355992946318028250113286702101093815438291014913879973042565361767946836868000998493027131835971687834708733182775420259174882107326922287696773521809274175872505200274949300055520994562906571223440587133178446850009815115177659711661646238371987689420212634783315390284266025159790816577286062261304124748606356898625561832139886111450007536290429751554800950323529272267066043039625198067642964808997168212445556095581194979956856990010538127080297512277288161503950402905184944309079458853133750103481455860041984506664790942272027661372719999723554935782283067177759028926623438031370402592656523621952088611532488455736105718324596610528089639086778318610776713061209965943909859400932811554905634817742066210460788836150052364205222180434954023328043412425468694190047243580015356176350499206928230947753384639986189040753692634257019467915609490718643065742717042581636587789539010960473080505851036368291567740539780522958590452071463018764153689540456728140111544483495971227838255795015385223464532154904939143775830814305714303176652362055394452271486558854116395471821265409604009898119086394838632837517974510900539146653920845510306636534295506916853126671092132745194206574864168801013494435727994370953904478559404988)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [204715715923834481203200828100095815728,1568460177171815787977549467101376294105667460831457362,562241828791627243860728265887783224421274771226897983127612477634540903987838689464279541651835770220644,173312598944803595734857710287853398533983516790177927018283631241917484568618170825189875856481351482285662217985346971579297904,148888140368311424635036691127332024435,204715715834702798374779566687769112742,315253780981579327763806627740975231594145381324247940368384322012258531870118063397811371480302781671914999679922402,21156323121999886890213386415235217714935887564011228377297445417858379691292783838965246742243415072028391339824065340879205,2816238219797815316488730950911248743444802622928196020964259724202498901063872903,204715715834702798374653448307358872056,74556741632635390762584294867298860449434885792412007001367077539541222219930069220050429555743380010869828203007]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 26484258913921558745915884023033364663277118279828196309870789849568405412223394537906943313050090435886294924953944412146523769612651011716233654818444919564965963101011880521065352957754704721052545670331738644454348420205813647029556996496676863211774154018586485704510639347695764110007518063949975720015348255964772750774326592753517768828239761665474592275347618640069108463245587728864358626216164520424431991290505246216762502851673750414307991428310029850575905219040742154901170866646293337858299557703324833794338422272302296593200599224963663165664973636690392821411851818952374934702908227081929966430116060513594435427927211571280170077565190357642316726850120077558603531181260753373134613732426069882374944399451198066212143414828250978061646506700415814426573112522355976898048785945677054984885612449780136683686512122681374896411283684912631568073971180627660663973405600993727983921930332293125765901920529185350453057736348158162318002173828691050954031763676624911298893228103028129362731538173961041080610542447963284350008925216128912982950669954279693663155317842492903452593296187708868970410999485559091161217583136051628253673410512633428514216910278678405094175415137763208756851870198825078080835148354503323738761467429683559121473672071195452175721674378935138355725056455759245717161422220412088915128393603774130480715720699007651507535925977400541307710570385824839976056517678836368362723322978918860032997383283307246409454217514356409527775668639989747484453287551815456543835360971580031620942406504883446787082906273954041487536272752841293647387425171694353396108960459018108877886498506041446800146633718671018200836495233981089397265038442604683455282898343910420979532958646317461202319390638955300958637832960333350244614932561681890380588250952902472996149967567840272954808242367678470595883754482754246711564096318601564449139452995406684576235486347649336111142989144837442379232304522512242721130802890004599092677914638948554171280748918869569624617917122646188895599994018764106496213315760128687123070026233527539967102556972271335546992660597303370225501073955854326104421591659799548284842436224980595983948599116954364043889857679733261560378204882476973357872070048409055334771007342549796699764617434425535887355783484784839400159973153535572863777760244403414358537052092417298472905865469259097640506436590766860628470349943033812666318696695998082862756468832446819689028517693081027583878738380519812180129904251348764875118683424129980021716916450519276508562251632847801298876312496139536209008755092160571308627807004728177476538617331533686474889486887295061528049286673840477403264153302063297935206467909987718735579864438427157669694227127815287886028151332414342254010690431571965801181951549122726010858411614292710522166710073656601608426352084312180964473)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [68633035741165435041592805894504788137362642972021468564885029391032070106457174502990799131287597773,57868016081638402383663061886330726893618753889877639979670454171697689303,329669314608361218967845494937888502489,329669314529129430119150407204417843930,329668097554835395487708124712564962011,281815159004974887521081129528032768732,30587131580516086306458065924109028,38944692687610242995666165464838887,3723874771756449844852794634984,38944692687609210050055631767876329,281816538377208333949486903520113472234,9119512739004681836257195587806274437762611990727689900651440689579804641052002838090681344745072390773519083,169927165953674327130642474528029393829224252693050008878971013345506441740667772350037260424700962180415430228228629683450786540,5568290322393981550286620386919278005783933031943319638984265375765503775563871680490785840250101621304170005964339131117,612000140148186442586466687248750102013628650193457458058045805885845092945492604195723591210972043232676521183392494,21073691117281615850962888243207259081492314155443705837230376685861799926673145792207897260163664002895059788447832575423215,343779079565163002501065789906158293877539381626850499723615182944750413132529,1436887037817457748089497014806745706922935294725468914,2613518134115282062584606098351729944867571,5457334272644137730504050063580426593378290335686523541758425140342151650791140926523179745254838601823629069346108715765,13634565030145194585845972088277159835375220777737631838966,329668097535019888836485723184371872507,30993730512961275047298244552405756,460610477334201814514512639,24989711416483701318750098670007047,160190229572317863665636563359413842696,249910522465864539920636754004606497545,30506001942105611731507565879407370,124842764583317845635610163449839408649421117673349691077988391099231624501472824467239824,562241828791627243860728265887783224421274774039137640295460876719909499794610856412331462387767934301099,186104251986525291257152081652191769516,9119512739004581695568598984470273480972502380892705064673162623222664256008635754834354916860571986969080750,303082807343625027203054713208815498159,2052702877198403311497811784128642636952498,2756206988555034765396587567360891306762391172156097930355708886833045796848355738290323458653865104464577263990528973262032692425676,41070634173184832453711294918194260251829631323021706201519890451008118401128046032268330220619201331507638838155187790656505,74707048357931001510409110155648291761383390193283430980385091549690850347155177188216401820501307184716976337919]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 12046128411901041784638001227638864495194600768851803746157496451705937676408635090623657024123307338433708921747288162173329416821946135780179693858639067560685635367447793032555286807274609185836466736312226580307465994738444931840932085042166358554171425993581687143927056337202662938817685203321435615890689650949591432434585211038998628058003070073429891758573020465537970176658906931819773645559702724835097670970116696860555310092933083361599195318529983160237730831459453116731721966038070913834736630934772463034664540520336080038177413805662866211660697217786138403597619307440345306606099884780129455476628751161177905697245450080210871449625475631281619198125555019847009532160204327317817603303401780616499459505233528817555081439697403585839837956090233946616668073879770124584300898929005314003049518713143936295088313920466698462332629617994334255751832464837808128906659430707215379766105017980746457260265904619668469510162472020811716517774652203337247301150239234197155012360858777551224712607174567305327625265327020034309893395379785131878450919772729634017215136741465453481466951693165167488946093468955154189517360612675692622712653156097039872770665126781425781990841935863621576217576732664942711400855290236802389240200685048491857293384655437948049810804111608195109845107045264805420679009134674717794347208478229397233770099648733334623625065027943333498936251860799853349064893645451143822002998287060317837802039543347846796585181503560987874462024026550984062742323939841288859510023865813194644174220789909820883080731200361218263075005388934398130518429791467069087247921759210826967033603309002295573601609155526940832328394478253514966515307100385048376366805152341857273477683274816335864638392110882775403057859066004737314403382064533013463958313494653045104953219747010053649351275815094056786688916075198585504744088828358105978922700196307969237840421834420644163134803772103072534709601686773345614494714674080265287023244078164909581785857442538246135516953562322578532129393939362224851223510391177301125750918170426196209965353461211839999655863271733246161808953679407608783207853732056147757171559856127857289608294706635642016646940775968330116507780371855478405951654084467401616172756662275052989735834082668540324103699067684015601833358984564903031944566522030126003365108863225862304760484625284600547917611646560675587118768898349993383427929219222072302776166576988367333531970576030582389580954068724012588915936941233108663147694673931811060350147626299160243784608884437785279724911168550989903840143523205267201047020269849591162326322866350232029578695154088293059584509609057354103623095635858086585955768147572199788717221068617845169092600070271718787170136914988057244331955588622078343731005929210934219235984685548197173838191957730257123359608662922191738720255480463950468858468397291698373434446135272027008638971955472314508248880057788067410685202033852688933211210129081421882020314895118)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [7449845746564110024589135561346579678147598669320543050980167667604235084002012887424942990524733939920254004,9119512739005315957408484607986985459831563671707124885620948686546750548074830674856447176167956386345497654,68633035741165435041592805894504788137362642972021468564885029391032070106449920948073111356239361079,2177945402286018432688543975636191039468600,303084186705946492017031811689645093945,5120273553921439564649423418427,266530416425670921078716590661901235262,266530741340423424796327713621361046592,1666098242473152462940372425421932816610371,32535451272199866395522819577623621,319035490404367177754430598042698658913,7358105801924206774651488536878270710440740469211465161642694394573507487172679422236580668071995459695129702,329669314529118546244638725419421938793,329668746621658106478532082114384901234,4991675296496933422904813270132,898206274648951022296324284286898280083098201807844003473500270829744535309753446005163901136597099328632,59180632174237241259129,38944613459447729001544549563118714,59180451995067237217415,898206274649040653868575947313840660314917207034066502926412343376382640974481441867468828535373349106849,898207368608208067686357497742119843001841997340854938061896125349001921930063514621239393893073501140324,146532354955214301544150210182182209331162398176627,15255560930304859824744549845105322218922587510,2902194550974443747550101626839679954433490,493794121705807080091681320240577840727960942180420401065437276253539706297782897093850907748129116570645766353303008,44046899082095326876771468451058781342238705458533578238886578748058613239625902092943151594546295823938706591439035092284926,12261401188023631095703885813863161007692631364078758540799]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 40508334164758026666591301460842197004080203262744026302701582075403460628413368407334239018262645563951537615941747298491400022481203557349558261573039656091205694969882726307446412150867356344945905749667689176828971178210098081089907702335581235700900481836440023904925186133916696412068162332582542277476170229930863080362043801602004562289280616090146016476241846462073758841240842994341002012273907448059982090716784629847092534705287028213286418981662320655870912932740235426977361405652524590127881623226546884053644985925246329501426080263257050796097361545194868172567370789137877014088194835101580095134504148275981229697244785706544457692283175499070345955132632826735571640773969374197267566479086999918451218950759419880964215176054589358713614372974201515030597585611665493465499372764769932309313847387959330624492200376976677843141742406431172577673446811340426495391806016071013365626143182200001662848851064091814752423181090499201393856457725756633938158345411894165156598785126910168709717787648339511981552715952262916131208970156390703216293376341143977327719246469995236330842106540974612744842387351552608598839211461838824699930185662389006487521661331542158416975460076878034893050331269756986400132839802168511152805088385104543935679029246012021309057091952297547248032894122221569284936387120487250762772437525632783990395077313175976263281619029611607792309797879925202565977332888936533217396381179975320037121967109465969080482920830822604451437089989150270185961892543372701160164660290048077078261039267831611876338662655259368873929713735972220604693356598000080044533647744766425300718925393024340874867060684958322645379387481412206779220525518611989050101874388042949823184699703624441761516881455314173763908252402561305154086118825621773923312877168620613613032675301414641782689539312775199804510336164415310401991077477821343237762556118093430600231481683663329437485421633492327368031578033598527541216243992813523403112708826969144908224782743745141495328961945660573344535102161590471572460215110697878343409464999642915970246901707822779448553680541702706407271838592942683039225533790660634174282537117336139768056972655079321070854390196681885837739076444163348339009398957415217713975739475762988313424256019880294148859313078661621414296349448350033466039344782446341360110222580054113843066447144381779117613326609015596212511531200961436277981946034538379288545254706228883399105618976070196170199645282706377761347487582811173780651742601169914870045083851300081840794559166347638287109070954911607895349143026491157445268504246813470759764041931694758824483503960430842825799427379034415983757808519770312441442316866075922782213787154417840237480113922762219452979089544207341181235678816028748920277042573298284614989902331796566385021877245851415941556905135330571547492622599054192803489210402220023210944727909741579332583318037522538797518085072483928374055224623853759811354737447789444805984724636484707680360)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [109644320635869220442941399818584064979848291874275693965266176088363229054364134106348206639718446900,17886591608646533166635421320141224239601039160,265862475864992484459050771678291834693,2613518133871863435570917384523136175748934,1436839539058758855902695488711045253046835878170408775,22717804196362452921568692107753289,303082807343626236128838351819945293670,303082807343626236719224161600209696616,5084113544400501239179697995480685372723354287198982047177205712831637944695919374351880644980618848504877780222603278185,37731557252204759018183772080728003385498319646469935301021946761825238057123644448745509149415433357775490627434,575683031775436847548304258911984684265400255432276960921347853076529082081098653523779596738212380391275,36997581385003233618575237218318188,4715995396304378736603116210462223284327300238258391085031539963708600003660064626098050021323141175325079405,65237724673150260140013946182708409342383120892606863026271326573763432452541941061115485281463170393457586976622,1655305898862643779016312449829838001588293648456890226,36835223056044292600528628558706547,4605885064742620763320530530516549833330301264039550028868442061711061633353874068743622280497158796576143220,6863499027326023541,329668746621649643997866837304199886710,40242836246230291235576752327112567,1664287923442523240705803540253514760372867783187773304,257250841637880951281411857288421818053647398253089517817169743045570491324925634699842348735786617167261744494186034119334541177,169714662998894666358884399056455626933839067035412227837205005410240502888010762089909133285106107741919952944388921969714994582847794296699,610768827454549121126489797199059508841096984556578974825779426335804292319167539919053324146297740738111987599390588,39665890239505554382788753277636681968018147473684083426627316638461012730942161553488727097643715279455104069190785542764413,5457331810018750460323667065814729834414053653574116074885188760632224134147719757411816608088252149514628761076310849406,534427440522446931066994247129742117938244153828678550364764624224334696609190275596026679489937334889646376163063679,36195346409515417037305576948578736088779245895858659883649545434109334350101739695701132818143369181165478052299004899866496,566724052806725630706074489789710907152913673443338362781747896672673914596378009742256086765125951928193,610768827454549121126523171996495773061137120979301922886437192566702949592451397094659870180783601209299703636801410,265863855356081474171412646872733988740,35569520300631869634438,4605885061461010381712556934771339885847916657409796379449062929909030098368243271523304899949390183669020551,169927165953675560397305168095573066693083828346743843332606457157993459844830493283766305544537603681198793425148463494828504968,42144900569352149482870004336236394056083503198711064088520021578384268160102063353373988380895403599238443926202441810425737,4715995398492096716698379739253193767516928946774142501744891492591541527966290533279965658720318700038240138,37731410423494066175102189007954078431382290164914766707067761541235987680869046440908036715428915032082977240971,37731410423494066175142935696148843954407746338567502255759678017648966042269942662173443869426641515161034274700,37731520542787887911364904554901894188505732071390944554288630173866302228322577259793486335601364618790343653261,4605885064742620836659794346633847524873095807347536242667610015756830413542055506483866142139697307309946766,4892628003063159413461057779599,562242376071645239273035232726346900975305029279438170499511492700139920901018488475571108265405714642832,566724052806725630706074489789710907152913673443338362781747896672673914596378009742256086765125951928209,4605885064742887851335572271070035592733932508636886869144651746680563798832156878784639120315143827037992850,4605885064742754352145827214189885903877296911629724200112004455882442108731667990051777830280767391907559315,169927165953675560397305168095573066693083828346743843332606457157993459844830493283766305544537603681198793425148463494828504980,4418377247706220107204291915856507455630621540728207349275298834988120149965850041988891985404195296601625078912803518357,318173759721617355399636041870709159171713069456483817275177263453187341717002348918684829198054830330261574199987604919169431446,45615414144760195594575162327852895575598849884504426493799737440433277101996087333278116963814693911575022614988653840152471,169927166044456548054154624206125122081337022350741705584172485297651799038172015461183054019302345079370937463483798236818421656,74556741632636210981536829273575127610836927747018095582427921552306009150829383294837913743913725548579040376729,44706442001531199949815024638704403099984815468227040763883356832292464963108137313154284918804381988090885706563022961620890,898206274649040653868575947313840660314917207034066493946946283615315111531041829658625955769323805063067,41649108592760665597577740786202320554545039099550851368583896271690840697002536399590074604940378787889920485472238766765980,9266296650427946272311691521769607045183482540199475056592368308943427320078298782550836104259620030908577694,319035490404367177754430670610466092962,96427464940358704184798752240799692157618844577001920717666214,86751120339525783593274080726544795188777414476424121790349579849704773808505644973690488532277004030854388135858756920343000667876239675472889786775466,2750745587822747115615956222396511847054275723685437204446854378901509953972642302099562824709502101619014661377333229884565136455597,6106183670026966745799271348531328948984071253284894291890,1524593286639964308753499630086808519587764,12383761323326509145981638241215526060431379279300268668859,10397647096151864660438971959683817949006559241956816861117,658248429428693166574631960217182406255923550749705403407404644288,96425650034615178558724779578675883878055367795878155068618690,38032207385335368636400775950233386229066638075799901855307911006887808553483894667103714683342110223709751064516,8825944916157852542082413909871606352550542062279165080834751251781138127869309699401392542062475899090089925,371670870944799981948581130508489320955856470492774671593094050143734604771019036509129777209469189086953998674873681538111879110,169927165973834608961707728548607973625799451158328687075629028066375115180217909274777145283634933686476831530397316251155281863,8385593181887758811853136297973605659917601584358855105077134194618848935660320616251948979865331767271602122,37766857291673175850408539749475554713043813996815968434457658631623920216902879534196761573451583838107376868190036351367119,5013505148093943362308808742804477272598809994349727502640335523272748487705803733936314435321432886282843564685865891795,303082807343626236719224181391418996692,2177945404152109065830500916058021631113173,1436881191855509914873668373020033527837861288543008726,37731410434693336765422000686250823034625719224738004812889207924927683408937355214505650397932463710616915392483,265863855316467392913848125915469985765,2800654318824972963588945361301414635388933682505589064433940143953881884175559880931168492561506317391426610526553741558468552275952,460608559431332672772880369,8825944916158520054327427004948243486981285554590003640849948893536571382260220434685908576641573859396532213,13561032177100600021218191779977568000256741944148860876790,5094200457986778210173812794337682508140914688660209571434381971817644209651818610206506865426466950755118146728310716409,745377902062284872370204730686782568097149450369644542,372868656088475071243397687149317076991]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 99656632697205465532893641922049096409811066415713515028301761036609108678930681509101765394804569879121152677807171573484252831984366090276475734066512319742052295204564190728492236476078309210021249149756178297149860667235149180689489654735899228226389038349756263061288712935749759559104606988750989202979206245945630957743027423450802379333235139440524447924373494370838367310016018930609607994637150225942369074276415778739800324844154804558766613882500430441622574985775294908835015874190002548349165781099342410513762036428407671613965197829549078605961183794331728210315990015638100626457530544380786229894600351848455992608763166506367249452686441944368109598551222235570701275068931626590555511361499487848572629681397933253463252628459872160709366425242600623414329842600707627253992680642661433448425638593671874989791805701043357865332887131511555937425937771338874219221550499754361796988718407583431385571023348125812943185150631275287632674873673642707910384126340981565510085607956481337272587868415077246372443285287253462395677332082072910232639868095080525450661882976332412368296128748269300298766017668291896963449818818871279888757008216147380604808981697910108061225206240922730631578045234779874340310230814041902128826795445487949459448907873629882154651926880638122212291551332326626229325621287343935387460091283408697094718195607195507259994375244060542656373811494995811450333856119858591455310768033975931055490598996571504262341238562452767059637048931203269538866238734042129597568942945849325119506960856551201999027619208656044619772103734640612675129315866747634128265223504324359959005862500903924627999884359040603860235364216693023842390481211387249237716931744895416320714808589783962530248973456963426913615487285889437781622846967481841018777291974067516319937861268986323215762900030507294421880327647556023277525496204276233353766428927063924029168854106579163115418016198307118120346278237963267564606704495621779166667305842613994918624920002515556337946445693045827019128582126589965666888821892660673815524184557328635208724195349241798812000787534017597877874173292400144615605899777815775857005631362024489183253849714481266014886737400608528816145499768013066340172931689803390858185380006385872804387765282491147994115977212459878950598297980258387387522508669112736377363047663888876393465296058359169598486596519991874024397773132993056803314480935573446403997493052950185700702390623111688328167101647868665367368485437783106415959691930494811596398966149372279951528892971974254493500824411833774510374731374508250001145723252339616919693864023044923536286034293725670641423422934572169720232021785397470742367135820759812556435368138537930663206893901879742869255474511521058415620700439573270492857908445583919172568733478649945608822278330129276749496300851228336011072818228869712097275722414860434880639574935773375638345152836983763053514860416387236645591049150590454231999120609205453585785717530916072547127375758811251098735809666630536103679551845981332715103112175159718048725672430660656295045870495154566764109666087872191923784263015620)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [91605277188718248451595604002610404414655221313923486396725424,265865153628366514163548266922137630898,315253780981599486013399082462260899292158636019359510649946831651279316187398577734156046334658850982482308440897930,303082807343625028236126404740601100683,1377623212093646695856710008790052466538893,265862475864986438501787129623377099151,74556741632635117356174437767612941359723368936335418997712474946087796265526178318338314055952113791990528850326,2482857681396803834233300215789814867573143,2750813279540690376360154941269589353213311666525282616461652142498249326303484395287598825016350868588489413600258623385338596407727,93418447403892561246673103870818822844775564840833101021895055408289037869973267883011614774966508015985630766873669110260743039222523476400,335774127095555803747256034522177920525122134488391058090142654303491646967898050810713129368511286797916378150067004815584639409,1392048082850636346987512505687105091055324244192160750155610977879500245830872500592570158794334121653432098121028519191547069184440,562241828791627243861396087965879497803564709147626017184424331640931608516240569846362949586290600950206,4496487189458531811587967269311,4610212071737448223926823699887152674932106200783199271784382156910926125770452124913754037390351381191940244629801253312,522114313512661542898795158483534972397577208051675328826675194214186188758854123969987313155640365427551864849807809,562244016509688826531978549160104739673406863069940688936085758376708785814840508947102857464380114713026,4418377247255299931311715936130247674251575357849929060893286761019902998115809588065241874014235142406944775862013245892,562241828791627243860728265890497432985343329564041176552916137456068449237476507999463176086138728331717,68633035741165435041629862982005270215181556401378979297600477448628636869911500483412531500984416710,4418377246503509383701433111048607591265373534287093876397667570563088576390868345011301157512618265377174209414572390855,4418377247255299931311715936130247674251560532843672571471474336378132323367428888629971399174793719013744040961953085896,4605902984888343053979707945904884688601337290764174915715328469248929654132257396990422097367782120537307593,4605902984888276263644115890775088118804105724073030360169636950531143796359203965536365457083859779304143306,4605889544778917800124705051482703095165790953612933859843547019665941590234473029221735957398393674021321163,562241828791627243861396087965879829127852312762332970693925471390328646721787875807107466517545882859980,5084119701264729691683803545171326850717546228518603585611978810340651151243766146604527280421666209037518072925361650125,1292692427608124500521541290993295373731978830666692773168352049243427358294936322657881686017804736549148230068320105561646116189938127147743694,4418377247255299931311715936105801253121184257611982950531368272794725611469485237564270749495322761434099779486569576912,4418377247255299931311715936105801252999737803644613191261720176134423220218997781668159445157873851511276161343038798289,620619329150458533118353495559443738845070853625246925600195094101309477532387816417286739963700453645107494633191890,4605902984888276247336886240301006900690732242664778180783114319216324650727812652370870025610167829613623763,75759195452936011969710782786688532160972550148393806763914693977885424347471352355727338308579921106388893415892,10589736369571018505038339932439550193942555478079116329345343602388444913742218461037424941466073943331421463388701019856170578714805896075932711381,4277160456295723359426929938313416771045282419078094514265434332843725715683305120443656525545381031579846799530282564054,522114313512661542898795158483534972397577208051675328826072592447589067405525888185359377179694539304883317536569815,5084113544400501239179698295853866278294309931112587054990788849286031863075173664140139869083274309726838816595278674392,522114313512661542898795191082576038663704036622148414042280470683873399993221069749459041775113462467421339509701081,4741158481264373002209333291289448801979619972141001312200872547880910002313792070392155792268233868615172528993571289562,628007205165485144250915731168676635260699406464164101715024959192694494084893162425392717817771585142363294129043932,93297901530923824117347496484857234049386595962362765765907949447584424574085112109227982961075017253946845832791729276943420582896031532470194638272990,1377623212093745731061033737145706190223839,170604913696632580609450673242280439901255570102473830845537309923361099391167916857423986428068603022560152473081381846322887136,335774127095555803747256034522177920525122134488391058090142654301846142410576844768558160185953936292933642284433424952236030433,91605277188717517923827951332857501565724270106880457574726116,20446788380123513772234119324678629,84415795508103301034608657880075516391,492562808865350003635952622790735482934553582721136453509970207469359219265990913055761784819417025221939545340230131,2552298233042266893006073858708503216851196157090555333432852988981849703605346434966947678300892660354528390452755937782,148867974354816274863480689297540929787193327133586565391163967641312567762039311237305969487237349728817093832304122718547909062571797363192,12388561709456246467183860416174436132605130641718768741438035414844884576700954395162553139502479789631290592712723539139328329052465408690155010559]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 147927156080265815593194563536353240381579886049237210981630693448745051056914546794291786814922302921500344985007715466571964879886771357757921083806433778163677339686874823037233501499065670882151735244992372015186839910603385294861196618231944570859961239851520251533488375307025820681382540777602750292247700952163803303963799492432843176260362717680003434772720694161078880621039823341402735059202903238045248514767117527792417161369529033422154372774649378224609770222052442816279092472610924525476298117477798518503054826916893043462947619566928844381551892919158948737697183751468650833788302563760902479687914049354079542603136414768381833726274734273837544691152110918163683036795753910776002014034621200189223268243297804873353472025633032837264400457947653037817844862533831942013849624287339049956101632709652637003110289008849923627769920441962185682584693455903182730166197464265059143568601762730600523434821661736915029349547101556654141872036459286453250758726138834653288574740729494291419630499235592033777342206083674595577900356033008553243724548646022009497831658540676942512360843061985147749166829830944206494515195960938311769701893111671541617994670304562508981386822823728773398109791320236165301427149413054120501521470287412047163117256187586527170643852128990443434487876147538966671211871537018397691786142804799776516046195505245075767162608796599824180905924628080158440856010784060940707798161719654232777708113711714312315418451255080998595043556191585039870439588232089844843352646803710190129759695929745578344755728560861820100495083751722386197955180556055418004769459585752811645446552375305803322974093777187841291368962569305891114283782510239698090429864457272588422459411247998651991843968165800170591222215182691660411989299455664365369489562234681894642279617960815435524231240397200233285225701073627553846426986078844275888922298712552655891460534035973881831440174019348030217426073973653735650017942569399065027168989871986648025817077001559056164140009361568757383364103443244262855565284150541274253951106302126342108388056274225223874833514776285169516284200620810466719221346891181718498866307028548910508221479004219860339129244556159672536458492830497621632092329913536016810924117619109182146518321388071127677183662175277159111046393960629245451768872135127605267995105602304497730567360625524410953714744558397762817794923992668855932140476503847817977130056336466739170969125305109760834207767556037434135856448980975530173608036328844990818753120560855774858247891300720011616788982096933763903025137028289591617750860205153867771205012879992956699877060258253492704640898036931200700182310447808508328428844859350337101757321553880218958101443468575889197918203407915738754832911428651978985709713167176666705043433163600112608878616140815732664645171269733751509457944569549409143056085854045227755167821918019752022426268941277748498488523792847588395665281681558377569236352919151905001711603474266496122954031796596844875907159881442392802472299674644498763286090945515838713761192)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [10397647096151864567876850677208797503186235720417241741852,2429028579629058427860274030255623080586339069532633953687427736728048436234613685883852111653119743630570981349955507010551454743107,40988052623969214324616215151633046939101823057664924083269366979804044374068790680852506167821433704061266857503941422332578,4605885061461677926555119490647881087535679649084000023892170649867591963258203345009344051537907886472674269,37731410423494065574339538867387441869092287685296125986184860091089453592256863950908811061590871931394277358583,2532112091390016018696905213712857567953023115396830518352944237152824709748505113407477844863959771680099984646799997951]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 45783900088645339029397777767825408886478419267216313637354008144742864766546832911378187293496895811993154787590043665882735739539307741207722691870953631317516790906055331152014555442043206160524527210992831727127379111889577767042596074518728546263187986216472447764835916084690810149148406034073936715494764916673607022420699415468518844453223821565095458663781585780595051618716524872290396192165583132352228804263236675615681052056623480170241883949027106843036614485350519227490706865314428946207185137463237297983374621434007563575833758411968439958327105304038662447626633980479970056821333908136872464229914909577079912816469247292032962592378429663417226747062751571008613516446934755585896693441434666369974655935790575562194893298072485122243673852522610848365092754375399637072587063049934942870090923326460565229994368247452790508122409600937901246246659462965203047389149463155865797815615335881293031970752964775016144491092560291782196360535543376592333727894728890077492341629263789229574587224749505655830041633731096570460684309005995655810969258864247725571651588070049834348753263510083173186060227796706606717607369167464742780544022358671905685555324618983366450269530320097015300680915507941173510945518975340047367709915959224785965512424555180256729378931777191156198292632073687473811022434805620186908268032485890861155296420431922985002065453177823038490204386847739167015364036844449313495116222752464977622516868667138005869182871396220710301157482292555352275668967787121858555603576011663213976577731969067376942107801524302509904511183628269498246015761246503326784328033662585212948967833335402358713560136792382182643654107515594222847785247403319399508002128560854132569361585010569785434934017575083938404275704065645292518193979464356235623597645024783641589973075984166558758391285877091575709370525711605568802091522258101775849116773415227264587807992838954522538946150987724838290709982205878544996413848340286529717456885435665703481985216190290620100794577499085895347849372893981060749990380666888358380400360587977173088752512239321912251186251817152365986031431803918787145301630413552253999507990250715110167389387038236671535421160833464347248949463350216598011391375356966183358977323226757901776695105103690832131792821881192006032440485336664843092184487051786555974417780031011119599849126797839723701443935484571871112204897126559798033302368969506848106012511055807654627725502963636367614238623651173075047664232276080697047491341649277501567024927918528795856183786161779712878275350912733235200614448803808970138817698550295728596641552410920081801787289693830210898928990592236308229100761691569479392831026374051552224062531493963271640522762424385901918699505892168923153067101758666758251333288961777833039399038535311902158766189436902570134431691823123888767633291042354087047466683237362281262372325316122758)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8378056120747733769725684313294041520674150753420589424424442064334969495415954769608641437875684]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 485 s22 15360 (Replay.Compact.unpack 485 15360 530183282326180391110518620919760419064689794436133296921780729398098714152109476095114974799005731240905765856357789829178684648533688052944709321946929792961603796678098607546110746244793347287811278305749711010009149720585706122158710716235748829408798184063531678624027212395715384861808288496714273760798617244219014767199903503922212230056471852073713382458834011096709859351864794478118270189807839941327701920105820930851029590745996640462984022117451418749483476450969808667781796790991156705502430120018078312750433037100373779879110267652284697451617062739696319243782517920706585580601522894677668591787323268529236690039706505772699923794270428273283863625452899460331836775826728977002371744062806820483002307456813566118685414669796370100595971186325890096569502467706322782497098033485783860762485528606457797095967220199508342997970761142476525678056179793359450413699568871054166921387753633007596929515287228095613036111340984910283671629933946158516987878802645609708749017922034045090470890773569608745011868861067828464992053039058362952748334974698465365809853804066996526028247873101132231862285938790572191873650746736724452990897839506528295765989757084675673985320934015116703770688483635109595702143676912084763428332872972861136285532114162054673438010811376201843381573209832156539113821514340879662997468270994925514617328909516482866409068286732850904261359172453608912798118242442995112420864601475636542453516424827153301675165971168183790939508307204300516177483193588491915229398742340638611301906770792613057960903527030821398368313685046314456603747543313470613762945833929530984583448146232018380313023599405081634583936323058459947671785552634626211008495710470738311445628463770843092559686845464928847271980194795909794191521105056993252437700729421458652291565406540703970309187577300570086029783719235127942653485080358815614626835340033731206792933706036649321562458929263089750361028982177506359631723720139075479693060308172730138929373185067594607088920372253133053542679295389852484150551350000267883637906380169063688058569135555695477854511836221785061866568381903977339325189379872164067529821071059779271855031119504665392249481577635099673103500222450071493323864851453982319699942073851178118030664895326488907649358174117618788086178832828907026019010859564744779360908260096204924157357666338745593258916199669938026018290808490126650716344028533272795082220908031871485684271246470912216860632569902934961879652804865347135834900282250057282444950505309204045081648810504985213148809072336938976117914535756143491376624758059248393558044770952111160000109858598809861312388565581801027515418113397979506804917)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3622036698475312647424133003484378271444886475668680840044463398224985653256 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15844
  rw [show get s23 15844 = 3622036698475312647424133003484378271444886475668680840044463398224985653256 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3622036698475312647424133003484378271444886475668680840044463398224985653256)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = false)
    (b32 : f 32 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b42 : f 42 = true)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = false)
    (b88 : f 88 = false)
    (b90 : f 90 = false)
    (b96 : f 96 = true)
    (b102 : f 102 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 252 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3622036698475312647424133003484378271444886475668680840044463398224985653256 < 2^252 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 252, (3622036698475312647424133003484378271444886475668680840044463398224985653256 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=54 ∨ z.val=65 ∨ z.val=76 ∨ z.val=79 ∨ z.val=85 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=172 ∨ z.val=176 ∨ z.val=180 ∨ z.val=193 ∨ z.val=205 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b38,b39,b42,b48,b49,b56,b61,b65,b76,b77,b84,b86,b88,b90,b96,b102,b113,b120,b125] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have b27 : total t p u 27 = false := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b32 : total t p u 32 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 0) (portPin (p:=p) (d:=u) (t:=t) hp 31 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j6.mpr trivial)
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
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b86 : total t p u 86 = false := by
    have eq : total t p u 86 = true ↔ (∃ i, q i = (fun h : Fin 6 => (21 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 21 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 21 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b88 : total t p u 88 = false := by
    have eq : total t p u 88 = true ↔ (∃ i, q i = (fun h : Fin 6 => (23 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 23 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 23 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b90 : total t p u 90 = false := by
    have eq : total t p u 90 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b102 : total t p u 102 = true := by
    have eq : total t p u 102 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b38 b39 b42 b48 b49 b56 b61 b65 b76 b77 b84 b86 b88 b90 b96 b102 b113 b120 b125
