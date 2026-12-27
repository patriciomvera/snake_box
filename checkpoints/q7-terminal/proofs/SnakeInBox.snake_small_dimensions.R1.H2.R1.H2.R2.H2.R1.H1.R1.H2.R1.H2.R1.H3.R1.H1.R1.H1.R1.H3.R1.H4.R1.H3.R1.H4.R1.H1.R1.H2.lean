import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 20341837570051) (leaf 20342374440963))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535))) (.fork (.fork (leaf 4210951) (leaf 4342023)) (.fork (leaf 22541666164743) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 653673446877058986333161201668) (leaf 653673446877058986333161201670)) (.fork (leaf 4309257) (leaf 14844279480323))) (.fork (.fork (leaf 23641312026627) (leaf 663578176264681548157429039108)) (.fork (leaf 4243725) (leaf 43433863536647))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 46731190542357))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 17044108140551) (leaf 47830836387863)))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854)) (.fork (leaf 4210967) (leaf 4342039))) (.fork (.fork (leaf 18143619768341) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 4260121))) (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 85216110829595) (leaf 85218258313243)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 35736342749209) (leaf 35736342732825))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 723006552590849306451524206596)) (.fork (leaf 723006552590849304252500951044) (leaf 4243749)))) (.fork (.fork (leaf 4309285) (.fork (leaf 25841275035655) (leaf 56627600613383))) (.fork (.fork (leaf 57727112241189) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 22, 26, 2, 50, 82] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 742816011366238556284191539212) (leaf 742816011366238556284191588364)) (.fork (leaf 742816011366238556284191588388) (leaf 4243757))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 4210991) (leaf 4292911)) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 67624059232283) (leaf 67623924883483)) (.fork (leaf 68723839311931) (leaf 68723839311917))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 35738356244527) (leaf 69823350956091))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 106107234672701)))) (.fork (.fork (.fork (leaf 106107234672697) (leaf 106107234672673)) (.fork (leaf 106111529656383) (leaf 106107234656313))) (.fork (.fork (leaf 106107234656289) (leaf 106107234623521)) (.fork (leaf 106111529656377) (leaf 106107234557985))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106111529656369) (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 47834057990151) (leaf 827006209981051255051862458382))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106603603) (.fork (leaf 64327135158293) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062557165278745624596) (leaf 841863304062539150880236142612)) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 66528305946709) (leaf 4243797)) (.fork (leaf 4276565) (leaf 65426781003799))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882073)) (.fork (leaf 66526426865689) (leaf 68725718605909)))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 69825364451415)) (.fork (leaf 69825364418639) (leaf 69825364418591))) (.fork (.fork (leaf 4366867) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328209031205)) (.fork (leaf 65427989127267) (leaf 57731273482279))) (.fork (.fork (leaf 65427854876711) (leaf 66527500754985)) (.fork (leaf 66527500738601) (leaf 67627146567723))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68726792478765) (.fork (leaf 68726792429613) (leaf 69826438324271))) (.fork (.fork (leaf 61030076637231) (leaf 69826438094895)) (.fork (leaf 4334095) (leaf 67627952005219)))) (.fork (.fork (.fork (leaf 66528440393843) (leaf 68727597867123)) (.fork (leaf 66528306159701) (leaf 68727597867093))) (.fork (.fork (leaf 66528306045013) (leaf 66528305913909)) (.fork (leaf 68727329300565) (leaf 69827109511283))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [57, 58, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440377431) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 66528440279127) (leaf 69826975162455)) (.fork (leaf 66528440295513) (leaf 931005867666333555936184696888)))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 69827243630683))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243630651) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 68727732019293) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (leaf 69827243728959))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (leaf 70927023841345))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 89619258433539))) (.fork (.fork (leaf 107211444477955) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (leaf 108311090339971))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 108311895646339) (leaf 78624276406403)) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 84122371432583) (leaf 110510650499207))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110511187370119) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (.fork (leaf 110511187435657) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 112709673787525)))) (.fork (.fork (.fork (leaf 112710479126669) (leaf 114912723607693)) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 985462537371051437238592258062) (leaf 4489615))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [70, 72, 102, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4505999) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 99516339658901))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))) (.fork (.fork (leaf 4522389) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782145159) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926)) (.fork (leaf 135804115935383) (leaf 4473239))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522391) (.fork (leaf 88520954929301) (leaf 84122774184073))) (.fork (.fork (leaf 101715094462613) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840251973481320841240)))) (.fork (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 4522393) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730843) (leaf 87421577519247)) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 106113677893777) (leaf 123708011454621))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 94, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (leaf 1039938548117874121592288608292)))) (.fork (.fork (.fork (leaf 4473253) (leaf 4555173)) (.fork (leaf 1044890912811712427400822308902) (leaf 4456871))) (.fork (.fork (leaf 4506023) (leaf 4555175)) (.fork (leaf 131403384938639) (leaf 102816619602099))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 133602945179827) (.fork (leaf 134702859460787) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 106115288719541))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 103916399648923)) (.fork (leaf 138001394393243) (leaf 106115557187765))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115691405495) (leaf 106115691405487))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 89, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 106115691421761)))) (.fork (.fork (.fork (leaf 106115691192385) (leaf 141300197744705)) (.fork (leaf 106115557171265) (leaf 141300197728321))) (.fork (.fork (leaf 106115288539201) (leaf 141300197695553)) (.fork (leaf 141300197498945) (leaf 1109271653573455062324326301856))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 128, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 128, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 128, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 114912724066501) (leaf 118211393167559)) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4473287))) (.fork (.fork (leaf 4506055) (leaf 4587975)) (.fork (leaf 119310502109321) (leaf 128107668906121)))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 1129071441495734758279361364104) (leaf 123709622460617))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 130306960629957) (leaf 121509793800333)))) (.fork (.fork (.fork (leaf 130305886822541) (leaf 130306960629901)) (.fork (leaf 1138971334737397541162416439372) (leaf 123709890896077))) (.fork (.fork (leaf 132507057660109) (leaf 122609439662223)) (.fork (leaf 131405532684431) (leaf 131406606491791))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 118, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507191877839) (.fork (leaf 123709085573321) (leaf 114912858284177))) (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 135804653068487))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 123710025179351) (leaf 136905775325399))) (.fork (.fork (leaf 4407767) (leaf 123709622509769)) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 123709622493385) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 123709622394969)) (.fork (leaf 136904298930329) (leaf 136903761928345))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245001371))) (.fork (.fork (leaf 138003676356763) (leaf 123709890977997)) (.fork (leaf 139103322218715) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 123709890863197))) (.fork (.fork (leaf 139103322218653) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025162959))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 46] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))) (.fork (.fork (leaf 140202833862815) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (.fork (leaf 4489695) (leaf 4587999)) (.fork (leaf 141302345490653) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 134705812644067) (leaf 128108474425541))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 131407277777123))) (.fork (.fork (leaf 128108608643271) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789388489)) (.fork (leaf 136905372803273) (leaf 131407546245347))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 139104396091627) (leaf 132507057873101))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 139104396091597))) (.fork (.fork (leaf 132507057627245) (leaf 140203907735787)) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192107241) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (leaf 1228113899115955198964373520560) (leaf 4424177)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 135806129692899))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 88] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205941) (leaf 140204444672215)) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310421687) (leaf 140204310192311))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 4522487)) (.fork (leaf 136905775554745) (leaf 1247920940039696207939779362936))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (leaf 140204713140467))) (.fork (.fork (leaf 140204713140459) (leaf 140204713140443)) (.fork (leaf 140204713140411) (leaf 140204713140347))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 140204578857147))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (leaf 139104664527069) (.fork (leaf 1257824460501553204927940493436) (leaf 4465183))) (.fork (.fork (leaf 4555261) (leaf 141304358985967)) (.fork (leaf 140204578824415) (leaf 140204578824383))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310388959) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))) (.fork (.fork (leaf 4432411) (leaf 141304359002305)) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 1089541))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1253401)))) (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1433647) (leaf 1482805)) (.fork (leaf 1548349) (leaf 1564735))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 11 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 22 (by decide)),(Wedge.Fifth.gone h fit 25 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1695823))) (.fork (.fork (leaf 1744981) (leaf 1761367)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 41 (by decide)),(Wedge.Fifth.gone h fit 42 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10201686040) (leaf 11275427880)))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 12214951990) (leaf 14362001419))) (.fork (.fork (leaf 14362435670) (leaf 16643981323)) (.fork (leaf 16912449547) (leaf 17046683659))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 21 0 (by decide)),(jointC h 4 1 21 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17046790270) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 100065222246416) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 117657408552976)) (.fork (leaf 136349106503696) (leaf 138548129792016))))) :=
  ⟨⟨⟨(jointC h 4 1 62 0 (by decide)),⟨(jointC h 7 0 8 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 21 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139647641436176) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 12215017526) (leaf 14362501206)))) (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 16912638076) (leaf 17046683667))) (.fork (.fork (leaf 17046855806) (leaf 10939990040)) (.fork (leaf 92369177608216) (leaf 94568200896536))))) :=
  ⟨⟨⟨(jointC h 7 0 62 0 (by decide)),⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 21 0 (by decide)),(jointC h 8 1 21 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 0 59 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),(jointC h 8 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 62 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 117657945423896) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096)))) (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (.fork (leaf 12215148598) (leaf 14362632278)) (.fork (leaf 16643981347) (leaf 16644333688))))) :=
  ⟨⟨⟨(jointC h 11 0 26 0 (by decide)),⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩,⟨(jointC h 11 0 61 0 (by decide)),(jointC h 11 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩,⟨(jointC h 16 0 21 0 (by decide)),(jointC h 16 1 21 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩,⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 100066832859176) (leaf 13087604776)))) (.fork (.fork (leaf 117659019165736) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (.fork (leaf 139649252048936) (leaf 100067101294636)) (.fork (leaf 11543273516) (leaf 13087637548))))) :=
  ⟨⟨⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 21 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 42 0 (by decide)),⟨(jointC h 19 0 59 0 (by decide)),(jointC h 19 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 62 0 (by decide)),(jointC h 21 0 26 0 (by decide))⟩,⟨(jointC h 21 0 32 0 (by decide)),(jointC h 21 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659287601196) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 11677491246) (leaf 136351119769646)))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 117659958689846))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (leaf 14362001475))))) :=
  ⟨⟨⟨(jointC h 21 0 42 0 (by decide)),⟨(jointC h 21 0 59 0 (by decide)),(jointC h 21 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 21 0 62 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 26 0 62 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14362894422) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 17046683715) (leaf 17047249022)))) (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 139652339056726) (leaf 138555109113976))) (.fork (.fork (leaf 139654620758136) (leaf 139654889193596)) (.fork (leaf 2433035) (leaf 2433163))))) :=
  ⟨⟨⟨(jointC h 32 1 42 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 32 0 62 0 (by decide)),(jointC h 32 1 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 42 0 62 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2465803) (.fork (leaf 2629643) (leaf 3088395))) (.fork (.fork (leaf 3121163) (leaf 3121291)) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (.fork (leaf 3350667) (leaf 3580043)) (.fork (leaf 3596427) (leaf 3678347))) (.fork (.fork (leaf 3743883) (leaf 3940491)) (.fork (leaf 4071435) (leaf 4071563))))) :=
  ⟨⟨⟨(endpointC h 4 0 21 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4137099) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 20200947728) (leaf 20335165456)) (.fork (leaf 21543125008) (leaf 22885302288)))) (.fork (.fork (.fork (leaf 25301221392) (leaf 25569656848)) (.fork (leaf 25703874576) (leaf 26911834128))) (.fork (.fork (leaf 27448705040) (leaf 29461970960)) (.fork (leaf 30669930512) (leaf 31609454608))))) :=
  ⟨⟨⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 21 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984))) (.fork (.fork (leaf 34159591440) (leaf 2301971)) (.fork (leaf 2433043) (leaf 2629651)))) (.fork (.fork (.fork (leaf 3088403) (leaf 3088531)) (.fork (leaf 3121171) (leaf 3121299))) (.fork (.fork (leaf 3285011) (leaf 3285139)) (.fork (leaf 3350675) (leaf 3580051))))) :=
  ⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩,⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 59 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 0 61 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 7 1 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3596435) (.fork (leaf 3940499) (leaf 4071443))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (leaf 19932577816)))) (.fork (.fork (.fork (leaf 25301286936) (leaf 25569722392)) (.fork (leaf 25703940120) (leaf 26911899672))) (.fork (.fork (leaf 30133125144) (leaf 30669996056)) (.fork (leaf 32280608792) (leaf 33354350616))))) :=
  ⟨⟨⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩,⟨(endpointC h 11 0 62 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 35 1 (by decide))⟩,⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891221528) (.fork (leaf 2301987) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2629667)) (.fork (leaf 3088419) (leaf 3088547)))) (.fork (.fork (.fork (leaf 3121187) (leaf 3121315)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3350691) (leaf 3580067)) (.fork (leaf 3596451) (leaf 3678371))))) :=
  ⟨⟨⟨(endpointC h 11 0 59 1 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 61 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3743907) (.fork (leaf 3940515) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 25301418024) (leaf 25569853480)))) (.fork (.fork (leaf 25704071208) (.fork (leaf 26912030760) (leaf 27448901672))) (.fork (.fork (leaf 29462167592) (leaf 30133256232)) (.fork (leaf 32280739880) (leaf 33354481704))))) :=
  ⟨⟨⟨(endpointC h 16 1 35 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 62 0 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 26 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891352616) (.fork (leaf 34159788072) (leaf 18858999852))) (.fork (.fork (leaf 22885531692) (leaf 25301450796)) (.fork (leaf 25569886252) (leaf 25704103980)))) (.fork (.fork (.fork (leaf 27448934444) (leaf 29462200364)) (.fork (leaf 30133289004) (leaf 30670159916))) (.fork (.fork (leaf 32280772652) (leaf 33354514476)) (.fork (leaf 33891385388) (leaf 19932758062))))) :=
  ⟨⟨⟨(endpointC h 19 0 59 1 (by decide)),⟨(endpointC h 19 0 61 1 (by decide)),(endpointC h 21 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 21 0 41 0 (by decide)),(endpointC h 21 0 59 0 (by decide))⟩,⟨(endpointC h 21 0 61 0 (by decide)),(endpointC h 21 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 21 0 11 1 (by decide)),(endpointC h 21 0 26 1 (by decide))⟩,⟨(endpointC h 21 0 31 1 (by decide)),(endpointC h 21 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 21 0 47 1 (by decide)),(endpointC h 21 0 55 1 (by decide))⟩,⟨(endpointC h 21 0 59 1 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918))) (.fork (.fork (leaf 27448950830) (leaf 32280789038)) (.fork (leaf 33354530862) (leaf 19932823606)))) (.fork (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 25704185910) (leaf 26912145462))) (.fork (.fork (leaf 30670241846) (leaf 32280854582)) (.fork (leaf 33354596406) (leaf 33891467318))))) :=
  ⟨⟨⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 62 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34159902774) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2744387) (leaf 2793539)))) (.fork (.fork (.fork (leaf 2809923) (leaf 3088451)) (.fork (leaf 3088579) (leaf 3121219))) (.fork (.fork (leaf 3121347) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350595))))) :=
  ⟨⟨⟨(endpointC h 26 0 61 1 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350723) (.fork (leaf 3580099) (leaf 3596483))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (leaf 3940419)))) (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4137027))) (.fork (.fork (leaf 4137155) (leaf 4169795)) (.fork (leaf 18859343958) (leaf 19933085782))))) :=
  ⟨⟨⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩,⟨(endpointC h 42 0 11 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301794902) (.fork (leaf 25570230358) (leaf 26912407638))) (.fork (.fork (leaf 27449278550) (leaf 30670504022)) (.fork (leaf 32281116758) (leaf 33354858582)))) (.fork (.fork (.fork (leaf 34160164950) (leaf 18859622520)) (.fork (leaf 19933364344) (leaf 22886154360))) (.fork (.fork (leaf 25570508920) (leaf 25704726648)) (.fork (leaf 26912686200) (leaf 27449557112))))) :=
  ⟨⟨⟨(endpointC h 42 0 59 0 (by decide)),⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 42 0 35 1 (by decide))⟩,⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩,⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 61 0 (by decide)),(endpointC h 59 0 62 0 (by decide))⟩,⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328605304) (.fork (leaf 29462823032) (leaf 30133911672))) (.fork (.fork (leaf 30670782584) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 34160443512)))) (.fork (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 20336050300) (leaf 23020404860))) (.fork (.fork (leaf 25302106236) (leaf 25570541692)) (.fork (leaf 25704759420) (leaf 26912718972))))) :=
  ⟨⟨⟨(endpointC h 59 0 25 1 (by decide)),⟨(endpointC h 59 0 26 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 61 0 (by decide))⟩,⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449589884) (.fork (leaf 29462855804) (leaf 30670815356))) (.fork (.fork (leaf 33355169916) (leaf 18859671678)) (.fork (leaf 20201848958) (leaf 25302122622)))) (.fork (.fork (.fork (leaf 25570558078) (leaf 26912735358)) (.fork (leaf 27449606270) (leaf 30133960830))) (.fork (.fork (leaf 30670831742) (leaf 30939267198)) (.fork (leaf 32281444478) (leaf 33355186302))))) :=
  ⟨⟨⟨(endpointC h 61 0 11 1 (by decide)),⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 62 0 11 0 (by decide))⟩,⟨(endpointC h 62 0 21 0 (by decide)),(endpointC h 62 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 61 0 (by decide)),(endpointC h 62 0 7 1 (by decide))⟩,⟨(endpointC h 62 0 11 1 (by decide)),(endpointC h 62 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 35 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩,⟨(endpointC h 62 0 47 1 (by decide)),(endpointC h 62 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 20341837570051) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535))) (.fork (.fork (leaf 4210951) (leaf 4342023)) (.fork (leaf 22541666164743) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 653673446877058986333161201668) (leaf 653673446877058986333161201670)) (.fork (leaf 4309257) (leaf 14844279480323))) (.fork (.fork (leaf 23641312026627) (leaf 663578176264681548157429039108)) (.fork (leaf 4243725) (leaf 43433863536647)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 46731190542357))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 17044108140551) (leaf 47830836387863)))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854)) (.fork (leaf 4210967) (leaf 4342039))) (.fork (.fork (leaf 18143619768341) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 4260121))) (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 85216110829595) (leaf 85218258313243)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 35736342749209) (leaf 35736342732825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 723006552590849306451524206596)) (.fork (leaf 723006552590849304252500951044) (leaf 4243749)))) (.fork (.fork (leaf 4309285) (.fork (leaf 25841275035655) (leaf 56627600613383))) (.fork (.fork (leaf 57727112241189) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 742816011366238556284191539212) (leaf 742816011366238556284191588364)) (.fork (leaf 742816011366238556284191588388) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 4210991) (leaf 4292911)) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 67624059232283) (leaf 67623924883483)) (.fork (leaf 68723839311931) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 35738356244527) (leaf 69823350956091))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 106107234672701)))) (.fork (.fork (.fork (leaf 106107234672697) (leaf 106107234672673)) (.fork (leaf 106111529656383) (leaf 106107234656313))) (.fork (.fork (leaf 106107234656289) (leaf 106107234623521)) (.fork (leaf 106111529656377) (leaf 106107234557985)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106111529656369) (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 47834057990151) (leaf 827006209981051255051862458382))))) (.fork (.fork (.fork (leaf 48934106603603) (.fork (leaf 64327135158293) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062557165278745624596) (leaf 841863304062539150880236142612)) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 66528305946709) (leaf 4243797)) (.fork (leaf 4276565) (leaf 65426781003799))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)))))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882073)) (.fork (leaf 66526426865689) (leaf 68725718605909)))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 69825364451415)) (.fork (leaf 69825364418639) (leaf 69825364418591))) (.fork (.fork (leaf 4366867) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328209031205)) (.fork (leaf 65427989127267) (leaf 57731273482279))) (.fork (.fork (leaf 65427854876711) (leaf 66527500754985)) (.fork (leaf 66527500738601) (leaf 67627146567723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68726792478765) (.fork (leaf 68726792429613) (leaf 69826438324271))) (.fork (.fork (leaf 61030076637231) (leaf 69826438094895)) (.fork (leaf 4334095) (leaf 67627952005219)))) (.fork (.fork (.fork (leaf 66528440393843) (leaf 68727597867123)) (.fork (leaf 66528306159701) (leaf 68727597867093))) (.fork (.fork (leaf 66528306045013) (leaf 66528305913909)) (.fork (leaf 68727329300565) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 66528440377431) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 66528440279127) (leaf 69826975162455)) (.fork (leaf 66528440295513) (leaf 931005867666333555936184696888)))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 69827243630683))))) (.fork (.fork (.fork (leaf 69827243630651) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 68727732019293) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (leaf 69827243728959))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (leaf 70927023841345))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 89619258433539))) (.fork (.fork (leaf 107211444477955) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 108311895646339) (leaf 78624276406403)) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 84122371432583) (leaf 110510650499207)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (.fork (leaf 110511187435657) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 112709673787525)))) (.fork (.fork (.fork (leaf 112710479126669) (leaf 114912723607693)) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 985462537371051437238592258062) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4505999) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 99516339658901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))) (.fork (.fork (leaf 4522389) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782145159) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926)) (.fork (leaf 135804115935383) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4522391) (.fork (leaf 88520954929301) (leaf 84122774184073))) (.fork (.fork (leaf 101715094462613) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840251973481320841240)))) (.fork (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 4522393) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730843) (leaf 87421577519247)) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 106113677893777) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (leaf 1039938548117874121592288608292)))) (.fork (.fork (.fork (leaf 4473253) (leaf 4555173)) (.fork (leaf 1044890912811712427400822308902) (leaf 4456871))) (.fork (.fork (leaf 4506023) (leaf 4555175)) (.fork (leaf 131403384938639) (leaf 102816619602099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133602945179827) (.fork (leaf 134702859460787) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 106115288719541))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 103916399648923)) (.fork (leaf 138001394393243) (leaf 106115557187765))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115691405495) (leaf 106115691405487)))))) (.fork (.fork (.fork (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 106115691421761)))) (.fork (.fork (.fork (leaf 106115691192385) (leaf 141300197744705)) (.fork (leaf 106115557171265) (leaf 141300197728321))) (.fork (.fork (leaf 106115288539201) (leaf 141300197695553)) (.fork (leaf 141300197498945) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 114912724066501) (leaf 118211393167559)) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4473287))) (.fork (.fork (leaf 4506055) (leaf 4587975)) (.fork (leaf 119310502109321) (leaf 128107668906121)))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 1129071441495734758279361364104) (leaf 123709622460617))))) (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 130306960629957) (leaf 121509793800333)))) (.fork (.fork (.fork (leaf 130305886822541) (leaf 130306960629901)) (.fork (leaf 1138971334737397541162416439372) (leaf 123709890896077))) (.fork (.fork (leaf 132507057660109) (leaf 122609439662223)) (.fork (leaf 131405532684431) (leaf 131406606491791)))))) (.fork (.fork (.fork (.fork (leaf 132507191877839) (.fork (leaf 123709085573321) (leaf 114912858284177))) (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 123710025179351) (leaf 136905775325399))) (.fork (.fork (leaf 4407767) (leaf 123709622509769)) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 123709622493385) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 123709622394969)) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245001371))) (.fork (.fork (leaf 138003676356763) (leaf 123709890977997)) (.fork (leaf 139103322218715) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 123709890863197))) (.fork (.fork (leaf 139103322218653) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))) (.fork (.fork (leaf 140202833862815) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (.fork (leaf 4489695) (leaf 4587999)) (.fork (leaf 141302345490653) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 131407277777123))) (.fork (.fork (leaf 128108608643271) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789388489)) (.fork (leaf 136905372803273) (leaf 131407546245347))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 139104396091627) (leaf 132507057873101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 139104396091597))) (.fork (.fork (leaf 132507057627245) (leaf 140203907735787)) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791))))) (.fork (.fork (.fork (leaf 132507192107241) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (leaf 1228113899115955198964373520560) (leaf 4424177)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 135806129692899)))))) (.fork (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205941) (leaf 140204444672215)) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310421687) (leaf 140204310192311))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 4522487)) (.fork (leaf 136905775554745) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (leaf 140204713140467))) (.fork (.fork (leaf 140204713140459) (leaf 140204713140443)) (.fork (leaf 140204713140411) (leaf 140204713140347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 140204578857147))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (leaf 139104664527069) (.fork (leaf 1257824460501553204927940493436) (leaf 4465183))) (.fork (.fork (leaf 4555261) (leaf 141304358985967)) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204310388959) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))) (.fork (.fork (leaf 4432411) (leaf 141304359002305)) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1253401)))) (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1433647) (leaf 1482805)) (.fork (leaf 1548349) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1695823))) (.fork (.fork (leaf 1744981) (leaf 1761367)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10201686040) (leaf 11275427880)))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 12214951990) (leaf 14362001419))) (.fork (.fork (leaf 14362435670) (leaf 16643981323)) (.fork (leaf 16912449547) (leaf 17046683659))))) (.fork (.fork (.fork (leaf 17046790270) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 100065222246416) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 117657408552976)) (.fork (leaf 136349106503696) (leaf 138548129792016)))))) (.fork (.fork (.fork (.fork (leaf 139647641436176) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 12215017526) (leaf 14362501206)))) (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 16912638076) (leaf 17046683667))) (.fork (.fork (leaf 17046855806) (leaf 10939990040)) (.fork (leaf 92369177608216) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 117657945423896) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096)))) (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (.fork (leaf 12215148598) (leaf 14362632278)) (.fork (leaf 16643981347) (leaf 16644333688))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 100066832859176) (leaf 13087604776)))) (.fork (.fork (leaf 117659019165736) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (.fork (leaf 139649252048936) (leaf 100067101294636)) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 117659287601196) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 11677491246) (leaf 136351119769646)))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 117659958689846))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (leaf 14362001475)))))) (.fork (.fork (.fork (.fork (leaf 14362894422) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 17046683715) (leaf 17047249022)))) (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 139652339056726) (leaf 138555109113976))) (.fork (.fork (leaf 139654620758136) (leaf 139654889193596)) (.fork (leaf 2433035) (leaf 2433163))))) (.fork (.fork (.fork (leaf 2465803) (.fork (leaf 2629643) (leaf 3088395))) (.fork (.fork (leaf 3121163) (leaf 3121291)) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (.fork (leaf 3350667) (leaf 3580043)) (.fork (leaf 3596427) (leaf 3678347))) (.fork (.fork (leaf 3743883) (leaf 3940491)) (.fork (leaf 4071435) (leaf 4071563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4137099) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 20200947728) (leaf 20335165456)) (.fork (leaf 21543125008) (leaf 22885302288)))) (.fork (.fork (.fork (leaf 25301221392) (leaf 25569656848)) (.fork (leaf 25703874576) (leaf 26911834128))) (.fork (.fork (leaf 27448705040) (leaf 29461970960)) (.fork (leaf 30669930512) (leaf 31609454608))))) (.fork (.fork (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984))) (.fork (.fork (leaf 34159591440) (leaf 2301971)) (.fork (leaf 2433043) (leaf 2629651)))) (.fork (.fork (.fork (leaf 3088403) (leaf 3088531)) (.fork (leaf 3121171) (leaf 3121299))) (.fork (.fork (leaf 3285011) (leaf 3285139)) (.fork (leaf 3350675) (leaf 3580051)))))) (.fork (.fork (.fork (.fork (leaf 3596435) (.fork (leaf 3940499) (leaf 4071443))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (leaf 19932577816)))) (.fork (.fork (.fork (leaf 25301286936) (leaf 25569722392)) (.fork (leaf 25703940120) (leaf 26911899672))) (.fork (.fork (leaf 30133125144) (leaf 30669996056)) (.fork (leaf 32280608792) (leaf 33354350616))))) (.fork (.fork (.fork (leaf 33891221528) (.fork (leaf 2301987) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2629667)) (.fork (leaf 3088419) (leaf 3088547)))) (.fork (.fork (.fork (leaf 3121187) (leaf 3121315)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3350691) (leaf 3580067)) (.fork (leaf 3596451) (leaf 3678371)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3743907) (.fork (leaf 3940515) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 25301418024) (leaf 25569853480)))) (.fork (.fork (leaf 25704071208) (.fork (leaf 26912030760) (leaf 27448901672))) (.fork (.fork (leaf 29462167592) (leaf 30133256232)) (.fork (leaf 32280739880) (leaf 33354481704))))) (.fork (.fork (.fork (leaf 33891352616) (.fork (leaf 34159788072) (leaf 18858999852))) (.fork (.fork (leaf 22885531692) (leaf 25301450796)) (.fork (leaf 25569886252) (leaf 25704103980)))) (.fork (.fork (.fork (leaf 27448934444) (leaf 29462200364)) (.fork (leaf 30133289004) (leaf 30670159916))) (.fork (.fork (leaf 32280772652) (leaf 33354514476)) (.fork (leaf 33891385388) (leaf 19932758062)))))) (.fork (.fork (.fork (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918))) (.fork (.fork (leaf 27448950830) (leaf 32280789038)) (.fork (leaf 33354530862) (leaf 19932823606)))) (.fork (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 25704185910) (leaf 26912145462))) (.fork (.fork (leaf 30670241846) (leaf 32280854582)) (.fork (leaf 33354596406) (leaf 33891467318))))) (.fork (.fork (.fork (leaf 34159902774) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2744387) (leaf 2793539)))) (.fork (.fork (.fork (leaf 2809923) (leaf 3088451)) (.fork (leaf 3088579) (leaf 3121219))) (.fork (.fork (leaf 3121347) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350595))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3350723) (.fork (leaf 3580099) (leaf 3596483))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (leaf 3940419)))) (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4137027))) (.fork (.fork (leaf 4137155) (leaf 4169795)) (.fork (leaf 18859343958) (leaf 19933085782))))) (.fork (.fork (.fork (leaf 25301794902) (.fork (leaf 25570230358) (leaf 26912407638))) (.fork (.fork (leaf 27449278550) (leaf 30670504022)) (.fork (leaf 32281116758) (leaf 33354858582)))) (.fork (.fork (.fork (leaf 34160164950) (leaf 18859622520)) (.fork (leaf 19933364344) (leaf 22886154360))) (.fork (.fork (leaf 25570508920) (leaf 25704726648)) (.fork (leaf 26912686200) (leaf 27449557112)))))) (.fork (.fork (.fork (.fork (leaf 29328605304) (.fork (leaf 29462823032) (leaf 30133911672))) (.fork (.fork (leaf 30670782584) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 34160443512)))) (.fork (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 20336050300) (leaf 23020404860))) (.fork (.fork (leaf 25302106236) (leaf 25570541692)) (.fork (leaf 25704759420) (leaf 26912718972))))) (.fork (.fork (.fork (leaf 27449589884) (.fork (leaf 29462855804) (leaf 30670815356))) (.fork (.fork (leaf 33355169916) (leaf 18859671678)) (.fork (leaf 20201848958) (leaf 25302122622)))) (.fork (.fork (.fork (leaf 25570558078) (leaf 26912735358)) (.fork (leaf 27449606270) (leaf 30133960830))) (.fork (.fork (leaf 30670831742) (leaf 30939267198)) (.fork (leaf 32281444478) (leaf 33355186302)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [2795589178279578608743152335584827031729545696354209435652,4040896236944540014442923462666,42512821916204311943080085215842431,147385979008,319035490701483669138864181300555681923,249914985269416724659593102111327424677,334985658515652789990457702792176603368,43242988661935772078342186262139114,32886730854116157514563312765433374896712696565997,41657524977320113908159717963498964063937754140913,43162096766047774152942870219264242,329669314667782341296265542130132848883,36997412993723310739679069849522421,291385510879342594234781942,319035409274727554664651217962120777977,265863855316467392913848121517423464701,45110475893359959425771834543509769,140940972298,484807885930895959371387147,139867361550,43812540278438790198256112732475665,143085310226,41864161151126604925427148408230163,2482854357434467581172826530653520412283156,265862476152228425857607645678338052374,145240330519,18418567331989838239479334831395098,147384406301,4318229862674610502618921439518,249914984625695158819220811248368881952,42837716812101885105776616469958945,38944762012251705215302598703190311,42918232394773811676058716882440490,2613538739826554216375616409903186559635757,370018526308356498971092585655616207791732868814902901336743876359093333004599,319035490404374431752070216153469817152,265863855316467392913848121516618158401,265862475864986437616253342092771201347,494487705428296436656476490,138793685323,319035490404367178935148418506528133452,1654193081344554183017555695948428959129851580766050363239014169639346961060331783451146981709,1654193081344487483154768641341638013762582775590675321447277292920460473806684276070686396750,201927866375067649294135216790780696792184090400848390771564032171839909810549745017950546,8037328552692973013989920395722090017061397185654706634922754975285060723997449657031378435655251201798705491,65898438301761042820356817950921104499216627611119582724618937522356034432346223444408375079139283284,4679299418448637729042810780859616170236068707779833250121606537419936143034466898989212698263978410863235413,334986226591490000208748882253810766166,40242836246227191659959081829175640,200933219902246266758430119228732571948188306741757187672084286388042215905076375508750681,145237971290,147386044763,122688147804,30507200271690417942902501638148446,186107578935543724132006104037534732640,11182284813075556605964545660575170697285347266140484145506,56226414581983599497579,30912303818500688910586557763948913,1644372681581184756166685124323950216024437,196739374185465904240951760203689398647,196739374185465904240987789000708428153,146311647611,33103031866897103370584529874162045,148457951614,30507200271690417996945696361288064,196739374185465904240951760208252801409,40242836246230734011422724123496835,303082807254493345407579024947864146308,269066503290380703912031195487478690868604619294878664729889791704239759358994417965339014,2204192794954798726447359553433425435595609041264315065604607726582726776570143238397620654471,36997412994931793837440328041501065,303082807254484882484119864774075093386,148459786635,319035490681676628510171989515533554060,275034382127298143617895782465240540949810093104446837339175359426957673323144818471735694,147387617680,149533528465,24502240267035117713557344344019347,148461097364,2989194518925966947684246950778023778193815,265862476112593792714022118791179669912,149534314905,303081509170366727872543827391292903835,2482854357028740152473763949927351749710236,24016036887874255726649669692133789,2700651024622608480868969384942470551835038,45516262685145530513867681840501152,2891948832027248034652402880929,2482854357028740152466532808236059095994786,32453905637567794908869738300445091,147384471972,271180036964461581656358234543937556902,44542310883356645489690779599475112,150605435305,265862476152238097264218605906458841515,329669314667782341296265610300122206636,30505982130226771147785024806064558,42837340469862738669863241236418995,43486615319706200879726026239840697,272547765945260970982988162159539711701859880448968609557952544598461479460837312919245247,274537058890900117551609691152126995062261705052158000427714400506034117448887446421377473,45434994447018386152554990564086212,138791064005,138790277574,138792374728,41944676733798531495709248820711881,41944914447302065171209562179834314,41945152189828673927506035142103499,139863691724,139864478157,139864740302,139866051023,42269195287456958222492404841288144,42269433000960491897992718200410577,42269670743487100654289191162679762,145238495699,145239282132,145239019989,145239806422,269066503290392464487900486422511965821156687393387175535869296760209362981749579290513879,43893531317140859200334999466349016,271055796236019850480652724480065974229006443898068055599651647611812397347044551467471321,271055796236031611056522015415099249181558511996576566405631152667782000969799712792646106,140938351067,140937826780,140939792861,42593713841115384949275560861864414,42594189297145527381072347183256031,142012092896,142011044321,142011961826,42918707850803954107855503203832291,143085244901,43242750948432238402841872903016934,144159576551,147384865256,147385389545,273045089181658997049274253472653257589408268501257446469413503519385035335094684969603562,44542568424457712653901311507501547,148457886188,148459721197,148458672622,44867086978116139380684467528077807,149531693552,277023675072937290186517311457827824310211917707636228208937215334530311311194951973868017,277023675072949050762386602392861099262763985806144739014916720390499914933950113299042802,279012968018576436755138840450415107670613742310825619078699071242102949299245085476000243,41945350216704183943947613135671796,43243424431337890851080237217976821,42188679704785031652210304428806646,42513198258443458378993460449382903,10385237520852339916978207857152504,10385237520852339916978207857414649,10385237520852339916978208663147002,10385257331520041161886863639712251,95714800934034795188991086548042125820,20771099043283620086169228714021373,44137058832097216925039268753052158,44461577385755643651822424773628415]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 42998663686355319082872167140195533348639088500199302510153072872849794310498294071366062476201026243675503399354249341916559975418457781543895773954496877993146325812998100211086485299767809762073775637167673551272971834409150201359050577723415874997827406520209423410373064579442087207441244713076739316164544386868441597522776008428807275641651599308008833148823616192320471190721259456044399446883666258338764220361871497046407025436964955711365915512697298796754497441831068569604138569378275065343600453485681753201422106785751340136488148155528410479684948348445004723767952498846402632735667032336550581622544521994626509445008192704666036021685030674280945647189208189762180940073003313672742308927615079269864776869365522301706285840242352123004367119067980226330851518530077057428825277003338359391124292917972202970404168091718195266586687494865505174346465122194582375141379203674725487283852447117788215707631852298643573240924855698907179614818873968314988515004264490912949518378728003524589213735579753922526972028412884792674896230567343480508392071084007650669866160360074881307302606802933963173733550271813105401028133236158151633588410944656410394023453693533120226169627240594489957383445076203288882310688206176981594805680291886301349482603043129404664213265979917110263857073440403549293291447181974520695678529171379393052983975253195738041345906217100296715509636946033377479611805398916320394882571110247442700940824449082417769332085335641473550588429864349599665829414116034352665005211324827446114506991844296924478950935910384903422736275884602518923249274371085292216833440390384504413705852504402612534400044409559849637104962894812399735368489453566509073019039842873946181615041797098205866162395704109156166902704981484869660757185782747133343664474503845747389945480423531613901835616464126600525909397455085774489669299518278879273293786384415312590035254707765994954052508265477658835655322131015500099730286725303453636080239375591344272447886625468381601044289548440322501791595216438736301297214662224325229669980978387166830246992686046119977970664123969161630924589667814879346350757148815186036078149623745049305237071568667315181113724262949634335747102124245534344846275015909030803330017517083258156906168290210774084345929530858822210270863029815100207883081217779091086071979344150770866951644842802194632090533932777745518662568054784599620921305212973450002362963888444841254423607848826304848880290400531523969010951584776738086943217188539005650738838293656227595802285042168506922364719298587292896508358864181395047018829997700299386689784984412318012386415444623607688086501181805705657718775359478143495519437574109859755608778794486506410813944131782065645493233108027440785526286527369310916832028446382840361256144003135216541374823308046530971347687538074842603020920448941304212328620678707722194101560802852210986575969595379790568736271720569937820097829301137773646674637071710676519985281872686530139142461962348507940690645518795209423793551182739098547046355279145520244191423844051741851426385649577209789559755097927072324902576806959373803026367616151519486132703738443454760899203472407436987471272088383512070308355144662852399977463601699785418506049094111939269622170878275691007982568016491723849570940382554152672499160847617518142554937928370362774588891572241795132603312456986349285582630969926920230699845722359717764911221970450508174278601169192461066813254385922442588611677282191004768217495309699696227033054433475942268940531995725840582975531809128138992903363378359187237011962736579132779062506823251811917944225668596643455839312546136376784553587079136438701112560938)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [44786095939414070378605580794204672,45110614493072497105388736814780929,20771099043283620086169228716380674,20771099043283620086169229522375171,20771118853951321331077884498940420,170156843362579415745898321648043168261,170161792300235686138410081366589772294,170161305522405198498319906632558711303,170156843362579415745898339242377220616,170156843362579415745898348038470373897,201927866375067649294135216790579706925030710542730757231324971879803095832560032159371787,201927866375059507221041093913774171601877780223471108575107091420954647681480014168592908,22718210241905592385379408646771213,4991683760158820860556136419855,4991683760158784831759117455890,4991683760158820886944415486483,4040897443361007893925282976277,4040897443361007893925283369494,4734189810298395324043813130775,3763492480381300689683561189913,4318229862084260642467617575452,4040897443361007893924746105373,3783299521305050712456902414878,2990996125904086208418188562977,4892646137688395506226247963171,3387146614605033934805225116196,3387146614605051960198850875941,3387117599499919468166973690406,3387146614605051960202072101415,2773092081736095763897082188328,2773092081736095763896545317419,3367337155829644687171580989996,3367337155239348876812875338285,3367308141019678125712682390062,3367337155829698736964179202607,3367337155829698736967938871860,3387146614605051960202073674293,3307908780684068547398021354038,3723878398533908730527935631930,3723878398533908756916214698555,3723878398533872701730916667965,2990996125904086208419262304831,319035409274728764623614601508596748866,200729086443508504259230918422594785859,3723878398533854687332407185988,33103031856013376667035917302731333,24016036887874255690620872673104454,3723878398533908730527130325575,249914984615789220062894583661262017096,32453885830527166342785339377586761,81324764308477452123701102869095411808648748390930708640548672652104821599629306024850195008598833972102673470031,32291636424574613711617968346075728,35374939035030409237403622839521876,10691886244383378458579215884379815318271153956802494206549,2177945402285968901788788544664274152723030,22717497184816186673604562641916505,272547765945260970982988162160544097034346295971952445676952024369779298170053995656647259,33103031893493618976058963810030173,102823137886,339724980652056590427460196,542084126345752457227544482360773192776187260469645558438230751883663095850412986516793631059180379443814,329669071140206929202052464347744572008,18824324472458768444223765541556843,329669233399483758415451884722773824108,249905248999732954981413646400721425008,38133455720958694374519808792924787,264535763185106448378442290108093796980,40891873363221060489675871934517877,11330123519617044201834305408301704567724249726,16815698448429446380224534760488753492738019973,291120891374731728843041253739219063430,15659525655501925509137795014300298,16815698448429446380224534760488786478623724176,2582556511175930774418373992984974059844226501636967691603660765169378365614936399222209005181151712723319633489980560021,291121621571191648023484453335724659350,40891873363221060489675871935500957,3138748439698822351143627207897035612669799578315847209631,620620080684078300964013975561025403934606801651428591991863100573862109767875664645257413775660209622451351563276962,34238985495088146722386423364817572,8044242950790060960489398422842553816710281939897299897745925773858527144044951828424792365077160,33103031893493619390405524838421161,2052698894058695823760063298294706249765550,7224068506856297135,65898438301761042820356817951252388323862574672916451006008234744073687663010401999056176241881649840,32535520577498810541148374779826866,36835133924361464179372770690437811,2700651024622628278235387434921247276274356,168832401381554651715684046042964955830,175755920610967310222256269048404811150533945987771,40891873363220617767842298336121533,198446603720202761301836207185663406526891913980163799659323412041380714405969839964820160,41216391921714747845126165756547777,34076706411218009645000869032334023,303084186705935610504063659309661426379,149091008780065036875210723805539438836380535886540,30506011848043777960030401059361485,264537061606031335744268153004509729488,354244615838900884223001227105633669860,346269247864191388985578384743951602406,871577492225659059372849992425,40242836246230734011422724123431658,22717170368644487329783666496934636,21419521989665897448954030291260144,2052663662457508831772698555000228262548215,36601366995458328400634,4398191103798946300411423279070282039406582734122307656339204912750145068457667396662696700844723596422895473268883985154,435151576504346858896851264723003155959189924029700709498604387945767900812036,2177955374092244187550528059554800274510599,369546153927249896139770590396387693320,167496683272188095479549585862881055498,981119208092403932371816454555919191535815086139490556020844113193977139159844928836838187946197656277772,16815698448433340652427142258928121605387293453,30506011840789485172573072236778254,319035247015451934377179498607323124495,149839958798979201536464408837418697947035497980000993296953181780603681604141392974633027293992719122,30506011848043777960028201499235091,24340595100350540825506837190480660,274537908927117900054727049194344469572706925627104633607470059741306369337789037423366936,2613538739339776394350457057030856751715098,65898438285464755009680929260331827225747006240312010834551902593996065327238774381519338073317970716,272547765945260970982988162160544047979522846121831199601711871951662505178370422558167838,3763624253738522689211404784417,334986226591500880541125431511255585570,319035247015451933934385583244255957795,30992789678530975436446945351537444,348278099692785807195385091746758464294,380176407275923842260080016913644009504578146004177706,30992779767755925355850484384502577,30830530399283615123786943664919347,30992789678531418158304720286847796,30992789678531418158289324976575285,319035490404372015081094682800634729270,30830530399284353119650688324735800,40891873363218994148061856455693113,319035490404367178935094366514906665786,249910522426246831590897836140957569851,2482857681396932593296603055000183994848060,329669071140206928759258548984677405501,329669071140206931710809658372243591998,303082807175253092602046849529982227264,40891873363220765341790485939491649,353595011656118440685056017081438376771,329669314529118549048597859022709199684,2613538739664294948008883855871606810219333,265862476152228425857607645679952597831,329669314529129430118718006656287380296,3763633938869511260075741549386,319035490404374433523083748017005663051,38944752108731390824156412240728908,329669314647975301553089130066223829838,4991682551232749009157282829135,329668097535028354859142040314178966355,184166245466987527707668448957139101836551691113301,319035490404374433523065733618496181078,66172378716537701298692912724608836116709407606440535170464086913280971713135288384921524313382196056,291120890849837898482719613321364575066,24502408681282565147809607997395805,319035490681676628510171963126449181535,542084126345752457227544482360773192776187260469645558438230751921777379807197856329470803184604005536622,1022711928802361819669268670075566292353803446118766514901023591341734799267193436649824981914,39665940691315771930608419274467341441213609851584936991141814258480715486642310555995733892199293685726401706376468147737504,337644682622688422830533511101596701601,2177966009133472012568690941952080027849634,265865153628345960063431576791345009571,8444805714625615796279171784084969578533843993835387770814115358926588618030783666540764702708645,456862593236343645538770824412132138681678046154508315256002684947251612619687,8544930106934408456390533469553716208514886683337527090741037914211187042169097709665762876593064,272548615981478753486105520201757186212305101023915242737708203833733731349738903921234860,38944762012252738395109109116441518,3387146614605033941402294883248,239227109105803456707183218467144763229206413351916143382827779974736686626534365111784373,1365003079071577317457758001240426142844150403746632631,319035490404372015081022607610384225209,22717170368644487167647482841928638,319035490404372015081094592636654719935,2853011780385303424781479387309118018884544,1197407569992621785689112292567490223501408153194992578,319035247015451933934385583242376909763,539841373900184116998177808351795205912087656540428810916433788450845904830282574126828668767005491860422,30506011840789337310394512240808904,22717170371062338806867940534883273,30506011848043778176203183173145546,30506011848043778176200975827375051,69726661152455751629191394249514455112625962017341743492599591896545577916346606900012264124154647500,42920034939440992859838513854649294,3774540646489700454881276798432494819502846387959027299866612064162767,291121621571191648023484479724003726288,41378651200962255659681165497799633,33103121008251486048833949443691475,4040937340422406845862823629781,41216362200273177183299364751840214,30505982130228837183121280275846103,319035490642062547843209503895595258840,65898538462829945894651362792831855511159561120827803154539317267715724938897565400246899954376250329,41216362200273177273371357299479514,38944762012252443229196128323900379,38944752108731390950257203954586588,30830530399283615249887734573470685,319035490404374432932787937660447495134,319035490562834385624363287459046364128,4991683760158784831758849020898,329669071140206928759114396404884706277,30506011840789780320482652052034535,249905167909729171452120005061897884648,369545018587740310148280724233217184746,2858456298256038507907365901228752038335467,22717497184816186835749546953446380,40891873363220765341737707232859118,33103031893494947573991031412364272,6791441433288086513,3683332814102621252196943410769381730320781321753055880090996699541335123849384946,3031191767518056439571391623200451433291164768116168223420771586408768377717265395,3386905065655091791912601689147140686216410161009016036149985284481077511971148788,3253512578853703534784446752907488757620418907854089848989289797674563642977686517,2060145019929749903983484867574,1339513580434639072724848902932259241923575,359067793765890657222759416,4991675295168948024369145943033,23690844888787910067430565584409594,22554891247294107817265478655644667,23690844888787910139488159622337532,21743495796512383939867094728938493,4991680133381109779898933351422,3723874771756197643273661879295]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10758769213444798853869506330719889348731179370367632292483452917373434400181090221277168270438698809845682096552552252251867868194014682338318446578892658050045942837861335234183101596147615024070266006700598045349674564859542901284900343313256017674638362406506931586216543109854999710911354879105931703930980601452281781007812281524258656385797410833365065247501533436581945812552529020212059946874794308151031227942312890551737296305514570169840708468069918170152739200284716944996482410806795736208514446525221630947489609473764403751681543371981589169785032698049890191794884301258781768451604172060811954828026600278548385599445005490447060046170719924645917031986292477691139342515931115771300414661881699433509620027768171342438717527208407114835496470309010598356157949346416983378706461186763996197146625042396307235482554482696273383270738232611755396767349021583999844576464938572067632090375633309908920125405338879226288952500301172534736278361464764993926794518422908681552548094959323807662911941239060651827933986908408815178678890911770953061888692318724530736371773811176942117424099557772645920397636153020026698736987703646932459204015521914188676448715924458111054431020938077836776410696584147572198114381377194758952060637123554946989505421989925061801734899665692446610023385504100098361042046963463988649234408905372855139713858083494562215850967734417173543963065163519850114637860689105944123765938015729653101928181935404155430979459601358686959017206091485573643511377729989963620642550177182595310955998343695889583962600139208067084746475395660525637773240720489960326873842683846123057809933354605950626921847473050804023955149289043944041583466608751429577080796200871274507758436394390039961656162499876545899534678174848152573743178843709895897110894306923592605360566395547637194000484143588725011437320467535176314782720479475848116915226676337539634707372550911285736866582067436404783747361236873127447743599660927649082351834477754166752988073837906479771986768214583076370672078204405241637079832472265839996253803017300756300416661122673877824795705088999906092606520531432557335655353800880564201498594032534731906284775111828027339019896931450414303369564156793622735530319960592938313324764069279205730183059533044737447523766696380569895233540502299895910929822082066455932361009976209346113668185250437607142385000135965012661960418604896486093846958281244329571713045715049764538357151960559730508683646022657650143279730684522889122807102183592405142509707987029428224860220267388550543924656109003754997501313813798687145883532593614180044048214075294954694875634094133560177504098896914939243749184136363115854093812360035744264722787580236030590905772485102674145681785726484729370464946558725542078996149047045979837586753356003310194173882793015822886145513409134821669348904580260603112034903079820513315760910080329469566559724093257460065640679749778185317100537589795865649688925914361273559663176339087897264491415086486993246511857444016494257877355412461581087602398867699559752144827385763026437390072854193595767261469287435970038279521024447253915497895470776450728843442757849503516380223059067726231659182879048980189581823616454370144389925052878241461368955379601214665388021146363225444120405410052453021704753811238445594828463171533152777622988588598426823381563892036799746466666398690593770811032894520882056283845599835055141612226845008639008270993852861974037749213967945642042977688252123516355765749889466643680088810229372970333950534782262064039216328834089441930179283979701815467254146996299421368702737132559726205461607675371471333751267399351170994325434289367367150563566194723288774225613506586995543162145854894972011611844651939179870308373831846070774773309822580136474476084521425151002863679340982448532984233203536302900323481742256848152099865594868604457993513944166389128470633011980080460336205157073407780124806716591962)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [38944613459448024149449728915936257,30506001942105612235917321215677442,5120204632899912386988392813571,5278660957928441062175480714244,33103031893494947573977835125314565,2052697564505547653836002778307406487196678,2052697564505547653836002778340392372900871,981963250828864863340991018413397682703891838366369616424062718028957759356972445053871461384,250569294733582621066003219586406781961,2052697564506023028860735139029302324073483,40891804032532165248837301326058508,38944762012251410031368622331401230,3723878398533854649948206535695,33103121008252814646752820758975504,36997412981633019471709303847785490,1043082288444141657274235042670131373109727378337100474941315736501334640008124265608004506643,149091008780065037605456717042326952270141921432596,38483090865253370619093983763486504600908141597806971677479456991991866794597515482720261222788279746960715944981,536888562475457312061941318245884038006086365396638298456789617922964476622132496217346252603517383240467446040630294,449625587659011383324797637849089144440848672112905780003536585946757042017305,370018526308356498971092585655616207791725557655277892226409496941316765389850,413440559772350072254931705033874173236701801904893103741206090944284189004827,397157297223352482273492035267027436194835710311287399423157368193171405149212,38944692687610538143571344817656861,38944732301691795347797735627559966,2232711298623577875197706541194983900389654851100440273127272660099477269913896007490599392287,329669071140214182314032084179932943392,591068425803471497735561724008099183710993398789102581910525254385951344219179896566077338669665548405062250271347745,56245038603079082110803134756218856797307037154313600128619554,30506001942105611731507565880415275,2613538737392645261733671389052576612750380,319035490404370806155329021205692814381,186107578291811276926149517202466018351,2858440342732628243109852648782449954886704,4734152332860045432391905285169,27585275527173273434983012195537971,30505982130228837129034101865354292,319032975355870601331167012330057798711,296511451345732801234615198457784995784463913389499192858550139035841863635329752280598111021345354081881548655131285564827374651,303082807343625028236126541080311370813,36997413005813602061590875504645183,30505982130228837165106881766364224,30505982130226771129770626296583235,45110337235604518355628173731927110,265865153390661472520638568408759669831,40891873363220765503867293818197064,32453885800301659398955601280635977,319034922496905530538442114549614122071,348268039597815355338288729511734613080,36835223056044292726752563427382375,10740991951839832450881472812393968471676833959819859399805,41216391921713271979514879836820626,269066503290380703912031195487478690868604619294916779013846576574052436531119841591432339,22718210291474945911071304816268437,24016036964042337908667289121854616,38944732301690909904082197569082523,291120890879548459426307418228157781166,2582556511175930781137608219518386691516553343342300525968597256873326970314903702113584618721634548865952113304801907887,353584951580955029456525739244800513201,186107578301714797240432559398437688510,460780046495515937448811467706386234152558466625567563798007616703,42185199317174813712763308650823349887249151716975618123296845932198696130,329669314667782341887047811617607128259,40242836246231619887547615263855813,319034273459790960130052846059988718790,2177954044864535649456533536978813642347719,348265037206904216298512341443081999561,366887697935680064393962976275827004618,2613538737392575932254439693493984985879755,351586159847331052477193612985072981197,225978414859321791358193230327942091990,3723877189607836876930057803032,2613538072778617655087867055298523621791060,68633035741175382234977476159562048036558246696197334524264043372290399290691888137409267820409230724,319035247173919140771102373584718271879,3114405128404368115794575498863585692045426717101557880201,7486552923144029253914982712973237913843936529867847313658057247822717873823246008845933307351335583726704022,249910522485671580254054933223639651737,82372728044082649441350644849860637588928814247763386780708825798172628842942398071972118515843138709093276456349,30992789678530975148183583850993054,168832401401367738744595938026693498272,273045878509485656086470556929170722893587898851397645724095061477449588423015131819546018,329669314667782341739419815840186897828,21156363461032637978193079915264253590072481806025664849213776720801078470542039783929066887786660003840779847744102379034025,4040897444689551778397968143788,329669314529127012709926735964586644909,24502408677655787688965722352326064,383148002892922650286087305649073687243541895312414129,2836676896652537974977358559933889470600626,249905005630645305594903428385948308918,2700651024622568841392742291916763598099898,96426091393335332662711664700949236243355867500698652025296315,3026383171597285266888215269193431675477151988874480425080678757762592634016837392937592198734894485590122403951569638846,1513660381019859336289918784786454227817919,30992779767755925229732102632576448,319035490404372014933574755810274186690,149555026402185488368925382456721806787,11770763109538093678408134901956680582491259438317898831301,1197407569992621795658484658882890735245172730359190983,383165542741449534703494916543023989431546056927090121,37731410423494065574339538867448150271974231290786252716043007387842036847121335568426557584590107710683114214858,2783027041501647588781717525964,163513461821063028370805020468688131535,272548494564672989157182704638090091150092655313778772024101603570519603085124772443985361,319035247015450725451359883978148419026,41216362200273177273371357299250643,1633469684808157361949505861260407424292308,41378641286560870842080990091744725,1043089251940934057893699770848273348194082774796703483935291106245327188475400157623803712982,32291963299983678378700678363190744,1604468656207568808488523078358324660762511776003724769,33512928335829821784024297997356511612853135643281784544830391615455834280260125857252,83086567492511345271116615760311260645,4040908328268771496990140012007,38782482925963864054634773283182056,110288580177369587211488980321342921419691874428782945764447722,13633846671764555065050944947489259058713172084624448361963,329669233399487385192874699813278979564,3733778287938067680007212078577,2079921483087446323399183704788848981841394,291786316768047163652061110978120521204,13630809339458529109255876914550263,2941425327463852643915156002297,1520660311892272555344859048983446135221118973433878011,319035490404372013900286766138627429884,581529036347038422503888383]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 66020671641988830935133782133427359827703923719678318351605169904586534036690279216335162243621811223054982107103838218080753620642390695412366011653397048070836900502544749825204144086786826676862342683306944206509272584957366620729552408426734107232577700590856761619480690638342971138703890357393449452473888054141285302007428934810368401896609776700349069887783236890382209017960963320555790987574022876876509672372883006982452686104196370701963482395784915220831687044771185027744777474856980782622151589530447228770800071450107559518583931466348580766570564380514813922755777284231379440952420195903587465429044883951470484368593550916701779377440153703906105832756632961756099732636340727931200634199803703110116634800376293303379383105939086224646996176891672785718843616789167867213344415960563726539297347705567677617737781110627417790710816623685207851646581008559069198741626534370242801934294160869838736650728636699797182796967137167716634683293521984829780996635451735248549463298525206807694007933846972840658029163120095545305768165909929628800576588444584689155845018663419205224547727744593952268689699671202381304222705478381415002724941391925133201390501649104443439959785116818494712242837847215764083868024139599789865517157299462330755772096747406526846232553334954021152905548739923334269836179435208590085550510787632073712885847796200832767445756902751325266418017905754169735047439194256179990919327929650003265210249272544876434510871043414375217223727938565516686988795930528676184498180886046507708886011119847641223660440510279944804975393486476029491428605359358525288381817532432533712704167680553152971818252644613020448068759530027366085203514300083840025588019072099195164206706699496038262539954289679933928482259425236377246393975700922705314573483838169416743825134435322736751854377947748681903159925890180822706360171534795360786815913440247916422992558746121061493208434197296044459307341239494976498174769313617976713287830656957921496314727454943930515716789199209953443451807540061298081519790940361362986662351461257138566036367560617024437580695669273049053704594013326099576744532207751792188314349005619966850499262374320847803984834230610614485695000448876657947591454490062723771845980485499892167791021350579666844576832968646575812748057747857527131086902441134720564323070468181605333494025767723613558929477089695513868691019920618744264086952086452781514850231098774291609456838883351750465658008609030144675245033582089272861495740800028181645178804535358611463369004910853127695921850680706180112735715219200618334363013181576181845364356100920931083796586130815387780300354058335051697349970655375592048062835520384195740029966841493943251996699665609715556977831290351811556780079006642875613368006387656080066269833708563131996661753350445072062057832583360012182651217764039100164564369506613131439577459306545243231188121655169283584585692630840262584939070913052773231924278072653269651581141304315250487607372047905309288922438793113409010795698869673414287858613934044319854976048072654259896370930355981401616267295506398949650930643760274833286236496037262092918911273511693322932020151505222432059746989787853940607320966666846999614931284388958134065944167030805954829463812249824993459976331764240222102855309778857291151199679792437387201823188709180089177911269793116121576755283877733622005103323647010651025407300682202142131689227408857746787710)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [369431539501621736680690340477713827572894529891904348765133297914446968160111820449811988928695620578490305636046338,3564761714723609468083005560610841853617743750671037604669071397089278581872793091,38944732301689286518546119238096391,269066503290380703912031195487478690868604619294960335156812456697375748480871107922499080,205706752453403501239032384862340174566998175649765005967738639884,329669233399483758415199645759977297423,46773137541680851404235218095199780574912060593680,33103121026386701940972257842304529,30830530399281401352353120112776732,319035247253147302252349043048648283678,343615741612568149783125404800753407527,345588330622496736121295956613641338128826677867580134915590033944062770615850,319035490642062548138483509866661942827,1568460177171815787977549467101376294105667460831450668,329669314529125799799556358218620343860,5350289552529528377,7063966806840012286771105485233333423582390656615651495130644424693314,16999783185762657391238988991676223937353138161350903794572759879221847016146183919173,1140836137842832911147031234358725059430676956331153692167396341791760536574738448840097109579,40891873363220027454017541120988748,1674895592385646786065106972164125582271610881854921918422887068151016941505102177504735210111712092380359996291248431889043752588881,329669314529129430119150407204417836626,329668097554835395487708124712564954707,291121621541481087080635359723494512221,373555047669622945851860222816623304046009183432728557936474953312,56249648666955820897957345071326153670418166626716090779145826,22717170368645815765566354157213283,460759356236423840652011501259381715320174253231333663155507271268,460772412608033444948000279701381987266319746130658148347294094949,55662369397211082918007820992583748854783695896694203731605430501442492009,30587131580516086306458065924101742,1393966067137508821426279114047013356574320,1663917155695621229155599881844,38944692687610242995666165464831606,3723874771756449844852794627704,3026383171597285266888215269193431675477151988874480425080678757762592634016837392937592198734894484704678688415390209657,319035490404365969123614758008416900730,65898605212424818969504126996068750720042472674283599760253682071184956495688190527019967707867518587,329669233399487388734703631553883805308,8511555316461883743797777618348932508865473879070037047436470961565525593588303754429499406030462,160053876860715713872646019303946942531250876520063,1436860731144786825977555520103561075094091675292145280,4422369333805272783129502127318890995434152062663755968388931906398684892635488670312706905062656895286253185,10055264653818682793133623638899003611929786893833022635935604271555004629193887799832250507260897729821808259,41965219629051380779548741829809582200277178336269690130262556359927109253,2582547891986983564221334076627930310300904252495321898203208110774423251651952183723877746340491170505247796935191434887,639558359078122089521190537,696941492394576843570261842038076074989194,9809162813379557760933311439404984716616546980250998281867,111557831206892853670415275130925612087755778583666077621102805679901323733546665149039422496485938828,2431234336037795592499978197118062615536160133799088286006147783752568933062796105033884862971156335007870796157724137101,315254382208476036462084649730686151833419496473072924078660467711515208474666392031685511083308433658541442203129486,196739374135937421156496326039563245200,13634565030145194585845972088277159835375220777737631831697,135891496207251550999336978872035830202742160635124371392447395979700558291144518013756094553805821589,30993730512961275047298244552398486,6794696479046873177252178602487230022393698938550680371170499952055959,460610477334201814514505371,1619481206735886925697465799583976506983322694540400284,329668746621658108987289276138883913373,1393924860663941769688060285601387438675615,4697625005554234482241745495885869840578053703534271629860674469581559335801994222624160305622979979795502754,319035490404372013900430986895120406180,40891843652658051479079243971466917,160190229651566581018175602009865459366,25513206811895526584827490859283180378419394505133579835872936,24502240283960079206180949076448938,1023761444536105039069858449225432672931068746129315503,87990206069471907437621025279131389719976624141161860976809649,30506001942105611731507565879400114,227087666156044320245122151035514885828178431479905452332701143086383415531376,4605885061461677926555119490655291781246854405616368577521152309477086353939411460447458067149748862982395884,449625587659011383324797637849089144440855983272530789113870965364533609633774,303082807343625027203054713208815491055,73347281122118034298864,5619022902116945126294315828739343468746943348427637249994013432968313321632184152815776951718376646862540925065002227711]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8477654994682790489498220672072467031909141409439818113489813882306772122668071969790656592482941401870335716877346395614331914420523305034869312553854559557317956147012006644962620667553648225462555787990696902745995790149945720073134385883510683334667789514019468502314577928300619140524752821879623503773631165170283114318557073723341291760265757418320005604212062453496361308251101372013890600548665487425038726760219198279870702685092236053820418646049240648286484338976436156757923585529090453510528961104271912943372603194797876280943149968721759748191590671630141761209723544542111284675244671580275591403427582882319802504911722725148708263220696745834719738530731720169575220652738107714435598077204618488461581687134237010685295279892855105111692792104876546509875967065030686136024581703650717266214772957822469853523135062233970381790439547988096452759825709656417863512261402902403785793932196065698471729454762896522091673106831474304518920911421290686780645356188578383467308558067578375760801821157099524081400398294598985563725615340886907389613188378285058289760470551637486772015135234119345747580408636117469668035623076932715828565689672680746400231497895900587505103715054206209965352001881037310474207111419360576420499414906030235652517025832443502511562429891186645703867857876360894002448761948710220740268087171381689335324445106047875947637642724327556148220148848341322546230444574493883953194413000535302546610685156683827376163906358681346917594029447402785470274102099142150277292631587993680198518359995553186043732975132838889647865469270369584139554812240073963327390369283638879455014679831686257098707237239094185486482221329270670752148880288466507089268348526419618735460808369507728236314687860657940754580935065589851670708079201243239914524065453871174879110377934396091668669283259055673455867530679055869975411642123343976521291313252014501959360945779485445507410579317505257329891245538884189810417244792159464194109612790970001136126092975850658716452173720506798992416561118480607376568082164917836769566919680344613962504587288026872937691572200200980477728651622339853329796553582847415450345051537335223147294911027729134289981955215025566374920615551435648307029832329573236999573776754458213060579929883318267778337033890651347218447948129518360223176836985948939066845926821386254338024532111984990585942192009026131868907397812989719978037268479684086126865290120537716790900274907523696981563986708615044196095537976554701196590744040034288494502544026925208506360095747640400607743311304212667978304850638318602733652820500995504983369316783028160532971478802641433217762811456832056908838874425728683659325347141306670854613685170208070402364730323618252447573553015468886904456248541551051263591752201542405060960281136086286542721061924519734271669797767241476958110387813570264116121712439087176175507188319863302593084115368696133981041714518601178261355851604411980375332418942940937714692253822633110860488884604357179692620457269484364974008007755012879824643472023694287394732159595286194894274170724843977250837986417741378966367304819716424582567231462889172335610643304007306430011831899393612854835149539362106997432362045179002573871853255290613377842815003226822482)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [74707048357931548990635153942165887458546957370081454816035032374806249382482652001660508085321266074071513274513,74707048357931548990635153942165887458546957370081452003697289506031726902800769022857639290067579835844854388882,23690844888787910139488164185741459,562241828791708731268935484699132297515485156935248564422771043305802951557324756885238669558224737376404,24016680694080989285038015455172757,303084186705946492017031811689645086880,21410109347354536209678390002103266839872149666,369546153927247477845391477975114848428,44284853604861357026015551647042628607288673241982115360073380979687299252,319034273459795795980652983019463776441,27747505066844585657968777547192508,266530741340423424796183561041568340169,3971619957828740174686186477774,319035490404367177754430598042698651868,197397416435037008300387537135266273506,186107578301714797240720796375417264359,362781520731024236757119399092573213550903494773300366084277777358598762404075,329669314529118546244638725419421931834,25714123107284477103893032665637072096400211885629309822212422,3971604241645385117933263690219,493794121558991811694446060793792108645177456964310914810845098992551441851222379306104047163537221823716244515297779,493794121558991811694446060793792108645177456964310914810443315441629386573893421315913887703012795275618636431202814,40891873363221060705848654049221119]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 115475777018915409668404259291707847378158996621535550952639855694669880729017058507858627099361002352191565773890093151641990142244238114889928596734100447298319472345790880471695140103238598692827944475347540961550691659257337415856709024557729540337347037974472570266601244744827025980334062745552186727684714635469226611869741046939422409184904994414343604231419475474546083701581008429627974812740200926422824119353939124433423894799327685485131957022569402839573073316102283913932926973075325855033616130083002394941936508794073423889035583044705017228321124511584082479993781945640435714946552617235517770828248804978951352695039172083109857950257927851218191082605784043475911802822744743043180574834985520621905616250354281293597079543856000714128474502578234762519639906415105718465617062893213647052308323947027725876815230173233303248808498363754073479808944437724157442746382525889062499093205357019194451014472994172856662475570585657471869199807331067346439107073077206458401708909919549167735571504819701497392581365406308020927182768792502409155455272376435350393054945442248731234911274703752058831495529807785485059132825652822859578928196818505885388369811849102340713001060453351281796385376729064824013085034518724493848780017583633608155497657577115238470749503781164348193587641516690953898530111962382164778684542461179665422651257558201478448212599271945361807252412395803231555449803809126597696613523119202710041203141332125127774076745164650353551388376552839568020853518251436625716972957928495773648519855125343533601500174700774767830231642114325897667875212658392870268888706527046828899482581384495961816375698268469753623635246762826818977140393217569546726622127303552716765468236674757729146622656719475484271411326658569693758291567072316369739629485393460446803429611594739869968548954425953729657479087430970324425468138635730283391836623471539568793314232283069357552504494608158004430221605641695569522930545743844108917064584451132946121295687613660074837211659419553302857207421695696751927497111773555843949840537319949361491361211627438407705845621343145123791322508046462662738667374222852391134579207708067121900278877327153304281221991848659615275496564434589195286420079882997731295490051881503747633897806245886605314503296593728549740541840972306318862199405006549509037093920507942581461082347391973680168669386135552664649648370563710137916115581407757504155589155697221827477434203177879157317368778231302936088724473909899721064759508838156177569749181867584982562805352368840412840674618407881595046050431051292474583840334139526511014906028939285317562630567851966248081025827225628741339262491976988593359738307652965062140060372356012666650060486039787863275901387697458362370287852305232739244602139817839621594280206750932868967675601369452079219005733657595946211071304793570372690649300230260178049535189506849989668562846360421988)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [22717170368645815495356973584652810,329668746621658106478532082114384894476,4991675296496933422904813263374,7358105801924941117978782367613794038372895970408781093514610326004255434550172606865242393486358589275740687,38944613459447729001544549563111952,44284853604861357026015551647042628607286888201750763604910647116172892689,898206274649040663815769331984105717574816402637790660829420205811066337225362867048979784330338478692882,898207368608208067687571754747084474966839543629380783298207887968510464564136901369821750395637977946813,17886591608646533166635421320141224239601031873,233349987627828101474687682,8444805714625615796279171784084967933029286672629345615844932801576083635294918032960901354101443,30921036974397719368673511164451676255514367273271839813983961349976332996,319034922496905530538388071350059145928,186107578707761550929876153157898476244,15166031280432335234830746230989778681010953116,4660951429520617020324456994738539795996135543146882492008186778446632530702476155494487495601773355422817181,364892720602487060701889076130604981151,303082807343626236719224161600209689505,41649058155728906151360088440002011623853079204373405880292991379506314679621826999511148456967739195886776671103835596495778,4715995396304378736603116696225789882575253102886921238977888910591918679728599790888167940876416371900128163,36997581385003233618575237218311102,591067824356340682250093705315651422531900940863688532859373215218571272124309197692793177339932389273198283941059561,4715995396304378736603116696225789882575253102886921238977888910591918679728599790888167940876416371900128234,309096917010061385877629046474574433055604239395490481526474360753194238515276264865773713024139958659231705095838699,36835223056044292600528628558699500,37731410450371549960666634139528056571452390376392375163941061685482801307567717727340061743073854367589992602605,7504891955827578533827048679860607877806495335782165664749520003991497898403459022877770185676997184339418094,6863499027326016495,38944692687610538269672136531516401,2991016684284153768426137394162,4991675296940123655035088051187,30506001937269170583242117917481973,40891843652659379212289391423429622,40242836246230291235576752327105527,1662341225249906951464370766300407945631670502965985753003525350580519489813366675368256740344,124970879459973759652082329018492621436661373443065,1664287923442523240705803540253514760372867783187766266,3833336258499407460381845433334440552701366620856860015465847422148073078497822484262055583926970894562719555501678500859,38483200953183109919688067594077899393727965878060659677521809037436213109927585858657394518261281101192372952060,68547206471086552042569382227382261533926906156395855249652776688835918882763805734061484387680615732155251170301,1663911104720699050871014661118,319034273459794587054833357395172793343]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5321863503269972895620715916141722423530879821823620885728586568945345807407586397151713510897947889802361867132176805526273183940509162378840857044320672958527538538869312931501559366546952994133204551507346513859950595271859440637337412117904385531278465903185669496081032105097449259030326487639407869952508757808598206649718469817593637910601637912793279692442015524275318964510851729630250228743847612466011952082433769006911746456762963097957790097040108089185219654820261659356946890813838877539331433301900303383339839367902500362252261014552649151143868495725627840040900389333258861410239594755908383900703434861755049271040902204689473518920963522369843500572244574097782072165114310477065018058348180529378613712404860837470383850250051271469462442762232404695856295561409958539397375037826333411056525260680894141014984930230547806154138924738032563624940479386002150938208466249004463849666431709023468776431145221586068293731975474415481440683854103923291030644533986828017618690037088130376718703867264594445268636281839364882782049691070915860429145425753303496183418918693755205401086147107320350973484154969597411156524430103816364430120938989430472482642224135413360466481345173914417993911988389874107393548374494178825219310555277371429988596070787234268090932701522669988932926176861726789998559367355554738154970895446567731277154626785659953854311057476119488186831083746187846557374441544627432833478773883703176935336728176464514503747603851738966079014432015435515793852813713964643253994521574374112132286615879709292255863496090186650776113865505884836135972951576793564190978878732558634915392554467004024917823067314733948933140948971527723657794676484087597921049404442856079055730392086830836676585923653870290727247902989374201932905836985909112928835321886661354272525616747666939211799228546504130607343155654902049661309752665368249717641081808465263878270890210573017069039844110219637859867249875542885866485817966916837387881216081586517127784945585910797602166552411584064738663055825433924034710412230535949363590459080826382451271050130016157110763527660842254181827540646045293867933375703326828379523480006313191314584714000376650339110198335504133821963965678261763544572400645025475648703740873084772643608449779051165388679300074369386103053202059366091891381396305109071521155381980506995724387147245333144527589216761903541237588354142467001660983890367956437489371192900181477756115019032843591407802230879396071237971570127545054161479486023154328675819227900987351753119662578785827909821005210267581141827306771243370996980439674361263101112673369131381263350718364831600039907233041534117981697336435192555277539546180189203098464622154093020439548863961181605277966995674487639915177213055897347055554111809707354127856539227315799199655673736898557518295735622763537272184647753379338709738036228867795882638637268215280290824050105387917693903408864682642139005823497207800296340488663621164764439031732569229106331151060814622805274878972442107695140042117067836920)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3723877189608053049712171588608,8367578914927557622383957791406263021883248110719461738851079232147544961727622130731532304717396581875719169,2177967336576298782891137241784042115308550,369546153927247477697781496588419472394,2232711298623600118134348471902898547027611188289929435297666030760055351337925699532325657614,22717160465125501212314774391659535,38633471004904601628774408426418591549375696327467278769636540185829505582232773446367951052779852519819196865552,329669071140206932301159511926477691922,296512277786750296369974273022900565169225873012680047373779605449977531823771300512457503149953138523267095118837128772154661908,4642603440592696448231570427576123100469763023233536243018286067731537147693768277029927347176892349930380309,5003418234507666400273125832958748890300866562927988017780169852654474204448658997487929085059471295701916543882774027286,5003418234507666400273125832966899023984906302323835862404963264558247436817426785918199494724071058374396565122562759703,46773717453588222958269092213709175269722423401498,2387030105123574411029583272991,20743062246510146978395914731878826790302901921190356246294153278510730600735892047946778674464501233489660060644515728432160,309095714189263387919186440169189134588008852151058429939502115378419319281110127558373167146167630870292600836955169,20743062246510146978395914731878822716230949252218183709402776456942242400417217879654110007034133565366267395025260962225186,20743062246510146978402635059997757642070497496222270110831408732811753432366862642272838589583067754981779153915572723489827,1392043343244583936814776399862031960597267560076974170534143176013160531722516504180887118789627294606046100701603032241593764650021,309095714189263388192592780767065503680708778932104273574363784380024628217033362293323543889810198882200259250986022,2532112090638445676073720060043802098425647207176557091568295575959890888560153868063576453835887753736051214732415310887,40242836246227191659959081292307499,37731410423494065574339538868055286183793264870355755272230699914704023800156158168837114086336529864696283634742,87990206069471907437621027273054562561829978044975772895747254,319034273459798213832436400037683010744,2532112090638445676073720060043801601102410797389915003589206110442050420070918718622624559266959018098223852975347047610,1392043343492510190777730273390685062201333309233917467078271476410120151449288657072793870144921297805974546073279665529405130775775,296780633265461246156322657884165128520467510405383355880465657305728315092909100526601106767694741113381830833741026,562241828791708731268935484699132297515485156935248564422771043305802951313935839221943419561533799243013,45516262685145087701931323194088711,309095714189263385184989502403627520308903067714182881184540508365157251511416636490192738844356320318760165757263112,37731410423494066175159231984445283409696141856939405811202036113745176850951100320933069037744301484007076502793,37731410423494066175102192987329216004229519978033438501054060327933612398601567385434166477451006399678785887498,37731410423494066175142935696634607521005994291432130785913624366595849360946011197338233987346194790357609323787,309096616286518377769968121047893147513180805556463873040509523804970116778726834738150508231517309317952439773666572,37731410450371549960739969424454799865608828483046268676998481906448879056018344631384001707338761163427650051341,4892628003063159413461057772814,4605889544778917881612112833713045161862793010242865867842205446388538671341383078813244003307184166088580367,4642603440592696448231570427576123100469763023233536243018286067731537147693768277029927347176892349930380560,38032207389818686543868081936046658192428914624933758212360297616495917073327081299643027425849482023659179711761,38032207385337556621468886255988494254621687852666452340817828637368619543444690092533306003145309402233198189842,4605885063648995482416432775549107354636020742936994325373226319091008788950175969091821299134562740107058451,309096616323218835115293547506802469994107087720948749491433273585290419982422561347600318878873649963393733596650772,37731410450372643652860103946850764135911889394281086355692650709887154747169144414125385351144443455058460384533,37731447150828895286166428333777310434665837720868748034920424450856493188861028485179043164820912630482660859158,2606479439639489379128658394639005299499136852087752635656762808946925754633049314576608867938238422822722279728274793616224964156695,32890066559407309960953566157130166576835770859985534143494020072053355185656911907692332971376831978501220327337935868370200,11017902190490795492643027323592070645302664473,1463413796145230790177398463977999554229509333011010204129236474484667993737609786092754092557117662722495390146645156121173400195790440503549210,4842027617127142868992767734086509029299097678477412764912773213025055438262517574598188885117439549389486065300818468123,6394106314968284888654957480097362653624668858005125482305452021887827847558865393601051108652233123712065078395839590238412823252037808516461862172,5003418234507721455439180685629024977899107689159593368578368279501679804331847909221986821185892732787037326053002550557,173312598944797438870427445584301064313761396134661293619431482943931429034205999966499179952511635301028423499295190567044095262,1392043344236188066287542075036671784320405010371741319565385285248455073738845663537867436411923456955269252991358440590823814962463,5568285395339085909835682151796446555446639044159606080133798003264325909187479975079341999917121568414472390965140233504,610768827454555840361317089193728948974896705690214330758541776105523726402771408569854309677203014783591889569422625,7358105801924941117978782367613794038372895970408781093523591253565653832982534289784829314059281162811055394,21156343299520997433354295930907381778223124287422971809742808200372500300635767296266260018962764028063406144024380690242851,40988052626433342944293668860276935914498801692150700424278401090179122771306096982820826182042853102552777684939979230387492,36195346405821478956438392698714631637245553907516944288825927016730375216518791925737939527277232786553315897372446457699621,4842027617127142868994134999425304671238079465893576464328424889158810198861283011241161294220909412310845361741795269926,610768827454555840361317076969523312266185136974140563213524269421894669024612390187180223386935100005367152874986791,4256986629123297821998207041165585900429807728134567724023367381051515830553275674414132659637442300206115611102490500393,456862593236343645538770824412132138681685357314133324366337064365028180237611,24461602957329836606872301831216206765594626751377603032618595984547885173521159937377020392590319114013163395329312673602862,309095714189263388192592780767065503680708778932077310333272702193981560993816106901066623034715431981293129355599152,429101211292582387492892453029233385681172203758229189264948980920699775368630350363084902541079876950837827213037255522096879186553970741592917679041256754,40891873363220617767815903882943796,65898438301765518972369992414894954459932447054818541051362696150647498222886535300414960516142210358,319035490404367177754430670610466086199,4418377246804379755424608483729813432220228175933142826920780943662700514045913021107106995497164866344217966054111026490,591067824356340682250093705315651422531900940863688541088904674379925220743582563094972155506764471183326091728231739,96427464940358704184798752240799692157618844577001920717659455,33055330561455674273240760658213842797263496797329692102025390014425581037708847633336139738862278249765656170174493092846914,33139223424215365358719197131416030197224453516980716772798481373616471097989675025333020022457012492251800334225421788880195,24502240283960522180240297238437188,2201201310637694946723490874180928436178535994388874493155359003967145526556106120,2750745587822747115615956222434588328290903322095603498252090730646064149863141942360439489173439979371065906910863667863046129294731,2582558973801097853041924514058995927909013999381037968762474418771844919329425294420741641102056728638903568317011828108,186107578291811276926653926958338153869,5449914953968481556836530675855155183290873618488719112337893067485943431226352455486712257989318120556305808,365737902217671595558268753954400619228835378402693756015797830364907041481380918890867617798491486792673586955001235,12383761323326509145981638241215526060431379279300268662170,364891909147624824809251189903245712795,1647139110906708824028448673031563118944104959813532110099802686576148093948673715337670200708692259894881149588575188873752579513823,893355972039690918860866423987399383801203881355718897354464234831678731644681551914588301120157132431392768813735397451144118816733400930484808054483295743]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1148633067289881510103726983234941278257250097370905693629114117876140815431616165810909915758407995165518002792613368581660957402828283240116927095987450555327407172075662258883977464214270391249060428754275261389731121196017554798422873370350705348228708383810842366317044387610941565088862887229418337353199647912595686774870285516357564077311076960688710851915568023162634614095756247155928111146051231459042864896104764764487630421015961308459965933892754824122407622248457784429324865325984243266544850097920682730529037365342679403743635521391623602690138634652997626991730398092561750061904016307953232210403597692022546774490581539351310490160275642990436001180406834084183663048375777823666640461172145459017637281894155253908675638877628815851888103893434600696757925344949452141319529255928513259533471207609437017816135168223599570403527802120119381384680126401090990247529929470424622113460404010272723582223363848881429204839208707353147419643613278181518130107217298133443648119199944693087859220632936403705483059861222063934462074614645452175587920750622862536167439997393337764787891300417202481742243720524093125394161740754343448229687457447074861884309778608390098908765998163445774859934343466973190816170526416418289722311655912231617447999504418118036778064802244366739405578461221429389733236443800475753273447542852525068335927829074710365990164966973996894485621680380494784610288075850707715172142235588466489934208494243003745490889421716489633878713549063634663751674305856771067022504208041737287751068627027298212965857150730332855947290188181705836782758889627141744207719292494794798946442618930216270575241617280176371010853206190323729317834619208478303186487195666102782597004862703912363248323156492244685571697798952699409630185921642916236584962190883247601797088307325494461195133502886001163178430683010405243964896037469761493228175095604670319606838697700927260431082332684153580362879811354368186587159524463231265475358235804272194373317537724309963640308485671936575294064921065862018985186841641037494013604399321055502169458579428574904716451525063948941649608472794070737398290763427115422383221927085248435515332291764903298777486210162599763548753869820659817029785370194977708961733534324629894697220329919828423166692116246534734974438135487915804878467242809049237812448075731548072352277588601403433152793453082623176951225973052080761237582506305157868318840228554907742725377759381308258157661405731394109711118557426662390503154258985262919767254537210612682573310081272634155295270781866117846135397058842051512960083944826728507101785878027013062590279140527902303718678089293863162213943379591248183150145614081474749186936218414358995691922822612533106719603410228817990942568181420884260909339840918582701943072763410469150197788162300900099339568528059242800716141921593588802060365701659011411279364890857514626143627648806410583846976994377130660367413078446158706777499987643415542710140094369758782485327499963119379293665172446346320265224064720706463095209229121197317767785710263459415924731073478439989948303162623520016777100760947159347610137813606985641192194111518678610558067906394200023323718688608868742730758778019409878)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [38032207385335369303913024942703600439048298686329131715069976563359273246292926548531384526544718007524816690919,435151576504346858896851264723003155959197235189325718608938767363544468430667,2236912686296205965764559388652374385768417649026682402573959480167771255448459422826725121868,37731410423494065941478610933479675742274020865732093546468512129343001635336488553169799304794084404424819711821,8044271478743538979397062721014830202308055571388257639239750547720157586827662259742422908542799,2750795679586577304781456445474189364594574400683803664543866264509146248670570780215522089472596044232694628415007105152918241779560,413440559772350072254931705033874173236709113064518112851540470362060756623262,16054259533576334898910655940938471553026679716774698137595177530923325820711608014408505165881248,296512277786750296369974273022900765454677635616711294098147272126376498649555429743387105264474991200204270027228856860989824930,247184280940243041806022778878169564437125735683508473273272281440519982510683927582613414,303082807343626236719224181391418990503,2482854357758986143294029142626666480410538,5449914953421201620318579382722457703630153899420771198564933853426634556537797268351375207089458798636670928,45948917774819835036602935391869507559855821965347178811092414732632215638243666914473239259388048938498924554171408391348178,169927744488603069700569032238932564019318358904535152851140902403259156292473291473193752680296013038114172300218286822484189141,58660104773191749374289055485092143400702071839401478140829656,610788367512355768187124927084474303539540059863948743940775150079289889397120169642455615909021242708071056045875182,5013665220247495439667270836953874465366721295227423338477372622944945499342134069254236457830119298004889790964396302329,1131195776135375236754736615588643083072414102851873686620751915463437967215377736401277841508455141613567]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 51123175404527776476417225041188051132628055921780577819202063184724674462936124416596806030997150385596361478923067631647038392031440633041377759365352166192259661071678170627528615918022429460640370711220528223721353443509882463558381764400365422255777768031502797688059505138500210968391416123716583472502240660133229495478092777707590603254131664902855940916778816572786811826160059290171313874930952266824045303337971955754605456699673227161399833363168400761471769131106504186179967585694973168048722824052915819805370467367621220289308928989709117509838873948706507435039345508994352791932986387142806651713529688131672809118594114406874700421959804406951907572842615290026064734857844005078206027224908710997578567052919326088069523694069782215146938746140955314983082768891270102992646125284097462031649298892121304927118207900078286246699151120570062212268240995087320693599945882168865080682365405496168470505293303211166803169207158469912252371712814049198755945893524000848523966923533171607836684755275331374470661429147555509747581770430640908356670519257635172919227572916049758929315458930184264059060965922315452365119924109900557453323672629383136772083007168450929095269716863259099572624302650487249322950153992723853626791907201246229295587854075778340307066937330705224109663334090894100442612459618322457932764573105897971863823303478924225399826315833565986558149808432184348058330617661636781575949398020189121429397493805354017935604612994089832808025064134574411755920850360021339248360206034487359515570381361438578884043774404653956394688802728974358721173133001814465200013641944118400354722827311134680750515280968680402522397967796093585540191428099221539522742673874269562098429775370512312667646456669685940824331892858234547759458198607577884678563646078802711954738797551934242157945181887087968677639527679506978161874056013247802313164463230923635767177371655048311071043580235979248165410567098073084723552030876006136639461431302607636318797057874385696514653057044195224970114793286711578078244073231843345047995978086527919000714977522061385235760492620263648076302231470540602193630145836751746068615294477478065519645632885097558426711834669716240874104756573325921794280626046719170369346233114159597479602788020398475883999652165395463985701262724018266286345432949089338665448522891161324588142171699456636996652878586679918772991578996040649747067573787651554625647076991728378475786167517099318818037529255802264882786070270739094420854203437352623928045209007499497704396406419624637618170339535919121858439461538480129686592180657021403928387507870720502937435809614088507711830768712461725929659211123446380067801397298443240253346606357018698359017037081901738951468318120102762004861333627175704335865256122058913583894516312135156544538513089476705004720977393847183482982588791201854000203436)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [20743062253898323918802374986119453273872605954311912123807961353084660503744237750477681330441911169250684384248154852270086,91605277188718248451595604002610404414655221313923486396719243,265865153628366514163548266922137624750,6991146025554247656226261260777534277844381315224681100659462094873283558765278995909296668096957464688304303,20743062246510146776559075358132567602409322079829353157349867499296066558047264763980240024538732828760845994269249238048949,169927165983935069542829055886290561219564387977723184117572143897287814642071980235337068208079203273184735592939473163515961526,20743062246510146776559075358132567602409322079829353157349862562782394594429138299072692352649566297529395091110718427209911,45615444405500954425535197358422707165651187538733299245641806211307694771315430863299801003385155859873082838478209671078146,5608998751809061894116569261702820747052712642253742121787511293988510644432352056246412297792225129617130871343966331183,20743062246510146776559075358132567602409322079829353157349867499296066558047264763980240024701081245736991991850308473037157,469167867686245262186771660731202350017002619920270033681646421624019861133300135501159661244969615733053412931117503,257927762949956647713414848312123544016086989236370833072101101238004798741765849101835608697570226619275507079948928590303830493,33056641865148644380187559587749259929564221202347207920446904945167834962909422435796606874724188588437501575284945785561587,31485322625727129847828960975601018556651243803267923958996718106829147782499304903993350985581710547002556295279474089501183]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 67448883965122594216355139588016888481193979877433638938945665468637402414611874051580037638565926719301751762546079479312760526740071950282461759066571110957584348668573756741081057196176150604825599722977913904031171068241047543858619611192168730327754629291657703413435867575473357151058235704999251788822634796655510633700588435032442912238490466551589545713544415296796766779991103652312097543978830195964604844614173498818939873033983126694502862414961367117909120162229262027096521898460681491341031857953580824924367796387098311977007795443475730264640956151502131856412508326515191288516819447006228945566064763697068973363918511443746706765929946583758773210332632020478257052012235969567367093516890822016533088380875581996118090949285514400607417684182638267609907145267268558145463335985748272826353736795079276431665762939345254721986026760701447129072715141611716357180384422401398251103000423667418997248250424770927330607221952518253445648777748908983061181483327004284342917617823521921573758227673688239859475704971601345895582509272203000188618880219680317497603136407169619219664397656430358823747167986954294676252054959573224155131862038860555947412976839044659454395964977418259500110304244011365833634380384962314191136310429305587865579340516705782401409802037847336198207170865179693871858220570423538551212326831194917696020268881066057595736146866024821136368261263048093424414953559080644769677501777059056459820947666628195974709611159718704563179008943303709918942204547467609013176825830738184584825798815234483464682880808060484408011380635417214651624522349581959009663996239680322388246449601039583043761613284088833043422797174385430757825398387257983522636907343985248643784066930409489196144853130603037564813835296619238909388339341339601278894268321144018495061254301330495733296440043460277568623609456997227110310554138592856060323113097232817599151658134464276798922606233966144846391656670794793287687916730718730008997768155237936607641237676544736923434518584310329729643229389996788993279100179650988861857952370015606649267005682212296977962830518175630014436726934679987972167207188936193736840246872094364054156280666635144226849728388522935341061782350454065027480359330780817338137809098213626061178202744457437641243816488373875515241700197942253251246691762231311312777049955467968818987733480613928491107727714442294444932022564783595933878421300168603718723606019855631897693809296186563653749159378982176766315264647891096169545476107339398848345342264231167942648321018991679930243343313787153428607686816501703811886234909755586593446197326289466025053960331319858409424027890694661307552994328072046121453047806135652821192230755941533701175593892454403627364122037897639957355302124066808265904932571297659892990484403516220383570768777404098282517113299335096345604638505665968454310902157918902786013826958098745)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2582558973801262989426413291494296804385417048932365126815147241612760218263950786807539517156202138756066293528890810927,303082807343625028236126404740601094704,311559842900680784353588797269273982771844333937909362745352886376600214944398102665353371838602427801150960464667214,4842027617127142868993861359448900535261283929590971575603677722261619139439074191304703699432603547230014166904281866833,319035247173919140918676326174394688082,265862475864986438501787129623377093204,2482857681396803834233300215789814867567189,30506001937267399695855024682574515,6394106314968284888654956736369041490910559771896825910601700510803097719084350917478857702680030082116648214711720546081941760680689893470304838324,2532112090638445651435434003678291943653481699197919086590559997472664374761628999509306643620450782694774073438169572021,4605885061461677926555119490655291781246854405617975564629217869996439672920380925286213441076900050539487974,101031632342183960543217971448179860215,169927165923411122393571945333821993798937166477962065589574419774499828090196523555692533836473371303401506261535636679156671224,6269205881919887578278314700024987264742927969166277628047892446983382257767985764245782779954854258336969620303257105430984700696961618326400901881,22533420229974369438085298149197543959716550261237173455836300209702308306403932973817833425845772339219691261376412352505485502053458682,169927165923411122844565531103348636241982648890370263054273313304021004544009200907983269339048011400613296685783389609104876290,37731410423494065574339538868055271357882272242342592860845784704766849844039814512709097686931290398579352511260,8044255183450921129718183934671857362202094863382299877460108010557224687739950095429170687910688,41070634173185584225906436237102167289323431631139632337804480304647255767836678665499078663076946172456599445609682938471202,37731557238762462809598985653180270113451573579515213895328273759582809443157504412796514276469926705842060632868,4418377246804379755424608483729813432098774313081534291395401290484124231496980115201365946150041416304269478683092296486,296526407908520220595100153550569645269542416107887855953968218221424715726412923852272038970317253119251184401311999136786129703,309095714189263387919186440169189013134146000542374639665934279568314800256768131565078043446523635243233172091151144,4605885061461677926555119490684939079661858891790184784331394310833854482451792752582686713852022348042052393,37731410423494065574339538867691020940589948041545198172518596265263927410781960052843564530852977877558361170730,296512277736298489759897997711752637588893829003455020320054566710668242679981241170964279633591462550060014369206009759380120363,309096917010061386971321199201672450371651922751532730894203631736508489676847982304685982958685889772712841879593773,309095714189263385184989502402135247028012903176156317177397313226706801217023674422686347023563323044540600853570350,309096616323218835115293547506802469979281176728320736329021888670080482808466445003944190862474244723927616665527087,37731410423494065574339538868055315826568109623301783706402853155322665137828693455160388988807253692664510522160,37731410423494065574339538868055271357882603580108528522390769261170381649228983855438658578118800178326041371441,45284865974222667473886751809789215642246523969690083461747413062228866553742028543254750322725750513538761717570579871146803,341189497591895372875970303115620730742349799274546288092915144666315569335352297731478738805616277533409393067575784470715933492,765283921132798785445609752636896737375720552363762158969806050463827503619983120885195941884932026005049040975265710162689526965644391956456245,296512277786750296369974273022900565193670802051930290195642960783809452208086473172691370988840992944514066519545557640072504118,51357334606029658774040745582949232217281664133132132131754382682255485527682165267971262439019691087036922936078033854933838356734987135189403125785399,1392043343244583936814776399862031960597267559082024126053765611331440310713328921779758110670217464604821069620050396851077078164280,296512277786750296369974273022900565169224878062635566996656581571120467325374209887476972714449949503413513140110475271222698809,52380518935273982765418459718261933553549118913615267525005816542774183751106931226472248615870864909480685929393513747505972569879887874570097155744570,2429153810484966224117171315099778343357589399336550045960307081413025740584830191834308921429564629035410483617046471799994033742651,5659073775682371105878430429682565256953210219335385420723298158107570835596936946479791187328958240335786878878464713532,4418377246804379755424608483729813432098774313081534143107467098368999330617622290680610488620833413002952933296492880701,620619329150451810056204521305624403061988823142719219336576503984574268055022623410446614765217242262317313755816766,45945972389896078725011155012439092685565268426355302565578849074256259336917924729359012546007093335289613835867839757656895,931954771153437256247727577779411225722516935942016868244796744153336989538278578367989754855918817588361934314490787390627120270292983449952825413174666048,734128841623854502951026835865076331934858339061515468946559767372606731025780270107421303208953484912341993138795145853909518498395745794642952089013166913,37731410423494065574339538867448150271974231290822456227177063855758402686054283868663848929034428109724573606722,5084113544400501239179698295853866278294317341806298229747318405918777715163255224146643857846109672952661489970650915651,5568285395339085909830760704133899970836682658002296071354440627408731392607925641166721517302704454419107342689679549252,311559842900667345337655500330627894796683662838475663331566771411299483597362140157815055927145190415578441738986309,2756206988555034767859814365016626731667241981614091858052161048386330343238308577893580585895930795106968390097085010303953148158790,4741158481264373002209333291289448802040328375022944917697582702382454753085758396508567925534931179410954025763382338375,296512277786750296369974273022900765454677635495257431246538588306484652471680069622165353012979935210448178730913961632065495880,765283921178237301132385107149727584776403568629400875699746426937282698867383122413327850001853569961388574982804779422530075562161318781887305,14136488677255578924309464902566533930723814284229874423301717830653813578,561514816476666667017706434540987428980122699139582644796130116000054037175817578867007336260500416100703646295532365,22533420229974369438085298149197543959716550261237173455836300209702294826430599398497936092338228829404354442804201082219244950248334158,91605277188717517923827951332857501565724270106880457574720337,20447125212251384746016666298655572,2528848073637127949374384456985499758156089510673807550945204929686355142200152026860292272898918990272470018494727596946328031175510,20446788380123513772234119324672855,84415795508103301034608657880075510617,3141207361458162550290451130028362595904090899011226136165683137094500,20743062246510146776559075358132567602409322079849257241930459441273544755573513907088891959271876612442346685634491080352616,1238086334658776081172139451241,7339735415003119842780491046500144287310849852847250411551943896840949575602492335825742861200904549990671211,12388561709456246467183860416174436132605130643958513483611765553024595312496539365928262408783658222016182639482536421126487208146107382651806655346,101481502951095366482445732318903846709014170024135092165594319767812140423799514371406295686478395644277933167861521173994341894466590585341981011059576,2025012704403487663488351964979728815397575191838797738781199213040080618400709466881127883648,3733810924949907868757052728203,42594318065882007304180127646884748,448744707056250947868010315786305451563308741291016131203848271704322742690707,265865153390661472520890776584693752724,9244527986612133538216342785881846193830730264064775267224,19898602124321246641052297622786288682171006003053045565600250293874197972225718781828207783526954958518223618840930252304328787071443870,1128483151170235842136918090746246296408691574833259423,12848825784180769315349635791608085257400074605368103478178,3774540646288784102621278218316855011578319207369169770806459404231588,173312764309684632267224748497520106866137162164224143466753168344452489087777293018009792847082656490927991759860286402634818470,167500090717001508960180809001096455081,178639288501956209052921403749439577051262342084708075989348348378522660174048063025047246756511690646009436751385101707130756897400737080242,2552298233042266893006073858708503714174432565972240453887569813784778159039640283361741339166543524692652440996464927667,163016389880307963116460763601498879165899084063454856408854078905445048106008762686072196938637966242196396910309289848144023960914357232565,30659588936211788104243082880746033422819193481918068962375349168494557823495205036984,13350900941238933112940162155586146955739320195008405659807610532201075217571263953413475452593096,20825694248766243256950708266778422943036453759780305765968695709188494905647826607935667413076720325233542766732031738520525,164841634725438930769290882655584003023,123349155658245250209029306062217401558505195384834099493218878903238325971595496970626002,249915309995951564126715246749879673811,2495986956859019018728628855766,754365772247147763696605427670907305269611734179292127,2495986961581385501598274069482,2661932834100470868264978387646438661609245873910551236427000930961586504715954951510274922483484536056741292425296899743025243202554,13887049811768941328634022052126551147243313191275379363475749230702683636236176089791064101750682475325181088378995696934664854832303072822283052031]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1510600996699365419605869911172451312417089823705542540552302163998620294287372425898841547054754299357110977360703954095897825400466105167151409957530804649219236735735693540253189962054823379407785146312723318700689010102106626750921294753791163057085677697744058431856925503967842261492378764413270149554589449775467433417529097126722888766329383752014350815471477734151377110231183034958760521692422241322150078880971851064347207016120865707457726471076204849613628049586711875598529705130740320352960438931782691221197647638112397195211402114578635947149675167484631555177419739794107591606317580261740380225842195477125435803701950309445268079010048229146881643656889598810619236385019444402275003513321793103637732149712112549764472825495479981834879611697077093666668836555851026759240609707983803909119542027196541088406291033360993548530256133305233637595861534361582353749311045301873545570136011835816707972463767811844256425750628969717910817465332454495344719012394991705424655510254950066368405770226965113804738653976113009063810087110334511031315198956446437084640633807804402405119832947753131995988623914893620667741866769564665121888992566532442831817807889311793979268501113959676417146868309849792840066248715807419129720896683423510980418379585453299381454179725685658705981209674144228284801490806170553232083713529927662672999551723764278850095448338481208475861127102959307616898934177129503727109212663945506784981376387609419677371602315856199031205528797098051546652989197486307888468611272221521194102420435809104607825289420232808808142943999971497929830910560528782863799302849636986505462915947564269474110533924572179172975504463166455833310612985855990385895811806279055682918055853724592109088729189568035304886143528618520494945833101248945886632062456439855239569531081823269549657414328556058601494305319237993187835522088636740991128132199548631164113024220496030790375524681346986409764941955043707036007079328587193699807128921100928794788378282522731559583077512886377093821862944546899985433676389956930702745752315004323370380664420850987634324796558910797721132960150366337167050558580518647263306494697193449743855511158028969904140956879629570432394315115771938923131332942230180599394671635777402321477176101602885473415561985912819183559902528019559216368488159142979779857532701784576643703030373171641241268781667488723005992434416234401734881119136520068063196280568228595581007132281852915464769615892236252167110512920056247712893969996581219784327313649805327437796980388376254589040070513206795735123314981999021336308982690329707110306054623165717859630437915508102977506443066710617824826376970001045958983168998482087195096529171721370854433903138519043277721099669780052005298918754678081503694383517728831401000813127338895270084573817491315410281055446335473191562367818641249542759144284117091943391055669319452936718970702701893678584424063990698827571297083724558835467233024097674785013022797429238970827316627730980425803722732824074763740467005234467631754770086038807011100980511438305745596202458186635753401400216683259074310150811979426332258984730035854774526493072801148812441144997997514773752149917284693225861364430889215944676188931676989259511139465224763857471934356)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [780530556026401963947551564608928406014292479998154436251062775935174991667360180972220358596691887110850350791862340332024956909766658217845856,324942972912655135286252240106257422579113975602712025341016830827106161031852903767689913913668838393667030646319994581492540629,2750661649166793144297521746728215815395086701811178400370642115442171370018618322825444074967097288150509480412755762590476058862844,324942972912655135286252240106257422579113975602712025341016830827106763903362661324265710733934392280396616370334791431903880492,324942972912655135286252240106257422579113975602712025341016830827106161228036278241349717296949107041205829730512645019777738145,324942972912655135286252240106257422579113975602712025341016830836980795583567559446117739555586208536919607941007384857517598198,98207987442770642230347098364357021388989989432160880152318235847946412119258326672757400266339105823452314106305441466368060744297240746823630178067967]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 16772169884676173277381906572540690825849501961684540997529139724857713011234052481810552176198044410845850480449173790014462335903190583036090194511968676518217454831777377618770622398256598414388752592802074399340286698088859191872985509212776754349363633259845559560005178053678227328013174363146669737972504502628467377806721172882629446000803929346898965009194262963325340817467297541339290494014485897598432820418941569837854932756901055401594617486816744507343476819321075746650706509287589065834784837096287249074517295236348225174858872084895628466453380182454817195503338258355898517306229340836660555278131049268872246618527712692807478208005486178628610463165228201029573798777852009580048292361029941055617327787244253904300053372968706435921605949121502154348677208063043839562877443142530832212756205244188371121716255700664369856387340286488973548140194719866730297234601097552073901835903127579692063102055483115508496193703286181957790259306629257233470129563177862925388048543137521971125112885325569023400209168360086719510309291867458950112528751431110751630248810156875696171383833487316893967531962327789447209014436524725009688198215702840573255649222123989171537004657180444448043833368066927686475222873971269512659044888795933228056550105553111679790425568122484548415205020244218355790110879514923546570080408443154550830725226857797847215439030958330910833427771806378791381528893843972284068911267544421910636350675772587312478038293866845143663387436757613215541714155230324774964739879849316901377779221401583275918714925952117365139888259295690319719108625202051380037856826066115545592941193805212721408367395054720351773741391768674542897789746360617591554823900853375141901555340448930658002698113216073211871369046055365708561155925639462192444505283911108025378040539128558566542250679986441806609525774999312827566946532841871138252141549392046648192875758076919910289332253753393013985980856275231500224596823464282640189167054739004905198862274606728914014622883045411206140051497742586754338460359315774333320923700663452067111261150447399407873194729111391802433104891303508416985529732491453855094384455835618545089681017745750077963709389663617196728845157940285818939395848508720743097929641739301018685183942601401939378299378802862208365637964851636139943783158885057126975449804104018312736051746566062880127911793929358205366516854348488310054701045630478185934493371817460837308580849842992593015607065718687027897054734959611091274959139417753565169494650331887574045059371518334072606989135537704534277165051449154622559370915914850013413329279986926130225321775932507171657004800281275204964485500911792168024098665491281073507131804148453235962638907408340457778603636130122797155897459859138130431884636158941980315214641450965157825825)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4605885061461677926555119490655291781246854405616368577521152309477086353939411500067583953379990805627905993,2750813279540690376360154941269589353480363011437640111303575860991089396508372388792249623003095484403771974581385687356515752716248,831336472175373242224195439151044197985326301422662696467054513525837248270049415011941597581127130024234230488117870259629132855101437090735699021711648767]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 14297456020593132654697975486637058291078813402089625322719527578724248327905374384824167520612882096136664785474746838395001507599001376844493425153788110700331620618005385441182356166429486894915904992976942458054306938680155566917156163961622638002551737132195335203328919378966793803761664869440031472479723026558051657041903602457603028011598899131573633527414904450450765737070967201219710171449480226814125148566250336820698932424287300781183661315785854114723650334967590798265179830708258856489090435362905128358047259132522484379621293039958122429356730857726768903634116544436180073802894086500445825534772220319893707819136917397424313637151931640210317365616834675476133640876389106503856074128762173044174164925283168628081577442176871107351656009114879432258951906040283356330549618646118526428270298348461251350504013633702759522669919543751810335623356983144245010077572459383666876565259016058806864704493450633301376899822995373898660705226716646023639060820798706331334198206792558819948828461798666605294795049867997470086066727897870311881477361096079729384297170387150811968354361580697607834251466315519350654384416142062770021658508990924055451608947990756628216411919328959509519381884918867886242210385832199029775272626273419541199646338421644712496905505251441352861992609611237852279651066303791248909828411205998507780580177857670551440312914942099258816993012617596181684472212174685649605348043082461864705957922438289422926158109059016672980976845353837381641755530373082738572608041149407821484848728745035766236121902418424543233253619595443000038452220520032542927562595100615074291357978083021588798025090213676022824917669570740530754004158940921564962774277759853867824708722098079286132653951335091248775777444349489488739630487828823861462133152382562288931378288740164573949352713643385060607828260129994351896060549344299568316391447233052979839131381057083436926929276776190658683117499401958034147897009197265099315011237787557646024305570253605459215709609632886624429906252370653719504484057530505225973952999086742576261282098568479558992771313519912655801177983021898857937166592919184395153689881341329334926255140113667540199585178585424515367581196197963151363924088826445781524563892876511377447889188922102170878244294074769571728910361710201888136825211595820440620439977158083145056700433236444932228749339060036044426640722477770273568702077992123323164979763470859895951367482473505746656730851286809875070557741139525261825214099471382778232407277804658506187872150702954740964547957254795099128226813664528430984063105156393283780584188995556310581041364436473717551743773761920384665881292320650558698360286771578441963164019044628055642114968554480123471788384087453223861448007833993896253092896196616428842842388524581751156728239514656261052376)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [562241828791708731268935484699132297515485156935248564422771043305802951557364377011124899800167382886735]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 336 s12 10240 (Replay.Compact.unpack 336 10240 1671264946893831548143841653522900914347185068070856492553202194972785141723065323854303594595684870119238435204552620951621824491047273523885234986252118748178325960124195356583945988518971738628811973777527501958317836943020458743784117499029911413388413143627044739561272637314520689808157168523947306565699823976228978019458922788066840564958751933473591996380055088264447223526951204886894876853419942132135497808206480767135662241150328652900581498986749620265643068228667101342560475152386165486149564425472947358060995565232720759833832082486851856934649883461470523773524371236600794436786281629944263863545926799552919906970879412261493588210285816006532875035679897919015586670871823940144884498795808019830644367708814097653639424894357767795867647112375544628232911554688382333064400937122904776089262522199821537313720323980871962092524815728587579916507956513457286713170339519772491251521317207518312256820119461368049068705522716560094979450588358981220413428662318968859892933061547323397724194503987025087724266225134129813297838418989243970764643102950862419499095207551693695643828899394422014988847052624580711044517819618314901492494335448682541903157739352809587504661327444874321277331153049740635958948913367930110460394681977542846534279403197628360827503588476187732360614387318124831799275047345197788955870143793612122846340970693355982796077892025852661191754936196649085458226707874682320119343430191766044462004142881030137916315009871806348811423799466761736695797061211422309240265283916550583512929035334996157373611242741370830375871307765120008717758970117015501562487249247248540326565284743839302885192609393747493329031117097680114936636144709279790041979860326256336080804803708704951267362863852978782999351422820161156701715732560363421545716681737)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3622036752395209195603033232189697270784719952627774724191330135545443581960 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))) 10575
  rw [show get s13 10575 = 3622036752395209195603033232189697270784719952627774724191330135545443581960 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3622036752395209195603033232189697270784719952627774724191330135545443581960)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = false)
    (b32 : f 32 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b42 : f 42 = true)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = false)
    (b88 : f 88 = false)
    (b90 : f 90 = true)
    (b96 : f 96 = true)
    (b100 : f 100 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 252 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3622036752395209195603033232189697270784719952627774724191330135545443581960 < 2^252 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 252, (3622036752395209195603033232189697270784719952627774724191330135545443581960 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=54 ∨ z.val=65 ∨ z.val=72 ∨ z.val=76 ∨ z.val=79 ∨ z.val=85 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=131 ∨ z.val=155 ∨ z.val=168 ∨ z.val=172 ∨ z.val=176 ∨ z.val=181 ∨ z.val=193 ∨ z.val=201 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b36,b38,b39,b42,b48,b49,b56,b61,b65,b77,b84,b86,b88,b90,b96,b100,b102,b112,b113,b120,b125] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j14.mp (eq.mp z))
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
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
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
  have b90 : total t p u 90 = true := by
    have eq : total t p u 90 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b100 : total t p u 100 = true := by
    have eq : total t p u 100 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j15.mpr trivial)
  have b102 : total t p u 102 = true := by
    have eq : total t p u 102 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b36 b38 b39 b42 b48 b49 b56 b61 b65 b77 b84 b86 b88 b90 b96 b100 b102 b112 b113 b120 b125
