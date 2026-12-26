import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018749874179) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852209157) (.fork (leaf 40133852274697) (leaf 653673446877058986332691415044)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143619719177) (leaf 44535120011273)) (.fork (leaf 4227337) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 17043571204103))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (leaf 4374799)))) (.fork (.fork (.fork (leaf 18143082831885) (leaf 26940249612303)) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 683387635040142857783157604356) (leaf 683387635040034771392100712452)) (.fork (leaf 31339638366229) (leaf 4325653))) (.fork (.fork (leaf 4342037) (leaf 47830433718279)) (.fork (leaf 30238650327047) (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374807) (leaf 84114854322197)) (.fork (leaf 84116465000473) (leaf 53332286906393))) (.fork (.fork (leaf 85214231765019) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4374811) (leaf 18143888236565))) (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (.fork (leaf 4325661) (leaf 4342045)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 17044242358287) (leaf 52228882915343))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4325663)) (.fork (leaf 53328528793617) (leaf 53328528777233)))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 56628540203047) (leaf 727958917284696616160911966214)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4358439)) (.fork (leaf 4374823) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4374827) (leaf 95111044505643)))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4358445)) (.fork (leaf 61026049777679) (leaf 61027123585039)))) (.fork (.fork (.fork (leaf 96211495673871) (leaf 96214716899343)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826437963823) (leaf 4358447)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 98410250559539)))) (.fork (.fork (.fork (leaf 98414008655923) (leaf 31339772813363)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 66528305684533) (leaf 4243765)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 66528439902263) (leaf 66524279136309))) (.fork (.fork (leaf 66524279136281) (leaf 772530197463219540782976663576)) (.fork (leaf 4325689) (leaf 67624059232283)))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 33539064504365) (leaf 68723570860077))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 69823216705591) (leaf 69823216705583)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 12, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4227397) (leaf 4391237))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 47833655336967)))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 47834057990151)) (.fork (leaf 56630151012359) (leaf 807196751205662006868798095366))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (.fork (leaf 48934106505287) (leaf 4260167)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 4342087)) (.fork (leaf 4391239) (leaf 57729259986953))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (leaf 66527500640329))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 50033081294923) (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523156043) (leaf 4243787)) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688581) (leaf 42336231399437)))) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (.fork (leaf 4227405) (leaf 4243789)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 52232104534087) (leaf 61029271330891))) (.fork (.fork (leaf 61028197556239) (leaf 61028197523471)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)) (.fork (leaf 4211023) (leaf 44535523156041))) (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62127843434569)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (leaf 62127843385361))) (.fork (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4391251) (leaf 64327672045637))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (leaf 53332555800661)))) (.fork (.fork (.fork (leaf 66528305946709) (leaf 4391253)) (.fork (leaf 65427317907539) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 53332287348821)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 53332287348809)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 48934106505241) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 51133398278171) (.fork (leaf 51133398212635) (leaf 67626206978075)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232909905947) (leaf 52232909840411)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 861672762837914890463374573596) (.fork (leaf 70926889394269) (leaf 4391261)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 69825498701915) (leaf 53332690001999))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 70927023611999) (leaf 53332555800609))) (.fork (.fork (leaf 70925010313249) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 64328477483107) (leaf 57731139264581)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 61029942616163) (leaf 57731273482311))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 886434585716887172541300916262) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 66527500755017)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 891386950115555052973120356392) (.fork (leaf 891386950410734484999266664488) (leaf 70926621089897)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 61030076801099) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 69826438324303))) (.fork (.fork (leaf 69826438324271) (leaf 61030076637231)) (.fork (leaf 69826438291535) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 65428660183123) (leaf 67627683438675))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4243829)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 69827109511271)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 69826975031351) (leaf 66528440295513)) (.fork (leaf 66528306077785) (leaf 66527500640313)))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (leaf 69827243630683)))) (.fork (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 70927023841403) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 69827243728991)) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (.fork (leaf 69827243532351) (leaf 69826975227999)) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (.fork (leaf 70926889590881) (leaf 70926621089889)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (.fork (leaf 4571525) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109412615250051)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 92919001325703)) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 92919001325701) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 101716168220809) (leaf 128106594902153))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 112711552868493)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 113811198697607) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 131405532487823) (leaf 4489615)) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 119311307055253) (leaf 134704470073493))) (.fork (.fork (leaf 100615985504407) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 119311441272983) (leaf 119307817394313)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119307280392217) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1015176725534081272640691126410) (leaf 4489627)))) (.fork (.fork (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (leaf 105014032031887))) (.fork (.fork (leaf 122608365592731) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 4456871) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (.fork (leaf 4473257) (leaf 4555177)) (.fork (leaf 4571561) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 95119232573485)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (.fork (leaf 4424109) (leaf 105015105904807)) (.fork (leaf 105015105675311) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064700371882249584611865968782)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 132503030849709)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030833297) (leaf 133602945179827)) (.fork (leaf 1074605100974805312646807699506) (leaf 4555187)))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 101717107875993) (leaf 136901614297257)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614182553))) (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 103916399665325)))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 105015911309487)) (.fork (leaf 105015642808479) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4489663)) (.fork (leaf 4522431) (.fork (leaf 4596271) (leaf 124807791796355)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 1119166711812874212685653246020) (leaf 114912724066501))) (.fork (.fork (leaf 119311307448517) (leaf 4424133)) (.fork (leaf 4506053) (.fork (leaf 4587973) (leaf 118211393167559)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 119311441666247) (leaf 4587975)) (.fork (leaf 114912455614661) (leaf 128106595147973)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 4424137) (leaf 4538825)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 114912858317003) (leaf 4538827)) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 113813078204559) (leaf 131406606491851)) (.fork (leaf 122609439694991) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))) (.fork (.fork (leaf 114912858317001) (leaf 132505178595533)) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 1148876064014398190837610709072))) (.fork (.fork (leaf 4489681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 117112149942421)) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 4473301) (leaf 135804116164807)) (.fork (leaf 118211661586583) (leaf 135804116066455))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399)) (.fork (leaf 119311441764553) (leaf 119311441764505))) (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (leaf 138003676356763))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 139103053766869) (.fork (leaf 139103053766861) (leaf 139103053717709)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 122610245099727) (leaf 1183547452611514839355532492894))) (.fork (.fork (leaf 4587999) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 131407143526567)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 128108608430249) (leaf 132506789388457)) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127393965)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 132507191861423) (leaf 141303419363537)) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 4530727))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 133605898215603) (.fork (leaf 139104933028083) (leaf 139104664576181)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641074869))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)))) (.fork (.fork (.fork (leaf 141304224751861) (leaf 4522485)) (.fork (leaf 136905775538359) (leaf 136905775440087))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 135805995245751) (.fork (leaf 1242968575345848894931856703606) (leaf 1242968575382764907675556167798)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4555255)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408)) (.fork (leaf 4424185) (leaf 4497955)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163867))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768245) (leaf 141304224768221)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224768189) (leaf 1257824460501553204927940493436)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 1267728283084202655529647472768) (leaf 1267728283084220674326203465856)))) (.fork (.fork (.fork (leaf 4489729) (leaf 4588033)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 94] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1564735)))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 96217535471641)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 22 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98418035154991) (leaf 117110135758901)) (.fork (leaf 138000991215671) (leaf 138003004481621))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 16107044875) (leaf 16643981323)))) (.fork (.fork (.fork (leaf 12886106176) (leaf 12080021539)) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (.fork (leaf 16107044899) (leaf 16643981347)) (.fork (leaf 105564793733166) (.fork (leaf 117659421818926) (leaf 105565196386356)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117659824472116) (leaf 138550545711156)) (.fork (leaf 105565330604086) (leaf 117659958689846))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (leaf 112163071557696)))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 123158187999296))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13423370312) (leaf 16107044931)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552827412566))) (.fork (.fork (leaf 131956428636256) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 2236427)))) (.fork (.fork (.fork (leaf 2482187) (leaf 2727947)) (.fork (leaf 2891787) (leaf 2891915))) (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3481739) (.fork (leaf 3743883) (leaf 4137099)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 47 0 55 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2482211)) (.fork (leaf 2531363) (leaf 2727971))) (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3088419) (leaf 3481763)))) (.fork (.fork (.fork (leaf 3743907) (leaf 4137123)) (.fork (leaf 30670176302) (leaf 23690903604))) (.fork (.fork (leaf 30670225460) (leaf 30670241846)) (.fork (leaf 17516986432) (.fork (leaf 18322292800) (leaf 20335558720)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 1 0 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 22080389184) (leaf 22348824640))) (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 23019913280) (leaf 23691001920)))) (.fork (.fork (.fork (leaf 23959437376) (leaf 24093655104)) (.fork (leaf 24764743744) (leaf 25301614656))) (.fork (.fork (leaf 25570050112) (leaf 25704267840)) (.fork (leaf 26241138752) (.fork (leaf 27449098304) (leaf 28522840128)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩,⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 49 0 (by decide)),(endpointC h 31 0 50 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 62 0 (by decide))⟩,⟨(endpointC h 31 0 2 1 (by decide)),⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 29462364224) (leaf 30670323776))) (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 31475630144) (leaf 31609847872)))) (.fork (.fork (.fork (leaf 32549371968) (leaf 33354678336)) (.fork (leaf 33891549248) (leaf 34159984704))) (.fork (.fork (leaf 2236483) (leaf 2482243)) (.fork (leaf 2728003) (.fork (leaf 2891843) (leaf 3022915)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩,⟨(endpointC h 31 0 26 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 41 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 49 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088451) (leaf 3481795)) (.fork (leaf 3743939) (leaf 4137155))) (.fork (.fork (leaf 33891614792) (leaf 23691165780)) (.fork (leaf 20335738966) (leaf 23691182166)))) (.fork (.fork (.fork (leaf 25570230358) (leaf 28523020374)) (.fork (leaf 33354858582) (leaf 20335951984))) (.fork (.fork (leaf 22080782448) (leaf 22349217904)) (.fork (leaf 23691395184) (.fork (leaf 25302007920) (leaf 25570443376)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 42 0 22 0 (by decide)),(endpointC h 42 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩,⟨(endpointC h 55 0 47 0 (by decide)),⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 29328539760)) (.fork (leaf 24765202552) (leaf 31476088952))) (.fork (.fork (leaf 25302106236) (leaf 28523331708)) (.fork (leaf 46843117578) (leaf 8176315)))) (.fork (.fork (.fork (leaf 46977351692) (leaf 69532967613)) (.fork (leaf 8782861) (leaf 9077809))) (.fork (.fork (leaf 47380054034) (leaf 76915843779)) (.fork (leaf 47514288148) (.fork (leaf 79466291909) (leaf 9995425)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(missingC h 4 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide))⟩⟩⟩,⟨⟨⟨(missingC h 5 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 2 (by decide) (by decide))⟩⟩,⟨⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide))⟩,⟨(missingC h 9 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10290373) (leaf 10585321)) (.fork (leaf 10880269) (leaf 11175217))) (.fork (.fork (leaf 11470165) (leaf 48453926946)) (.fork (leaf 96514024147) (leaf 12076447)))) (.fork (.fork (.fork (leaf 48722395174) (leaf 101480686295)) (.fork (leaf 12682729) (leaf 48990863402))) (.fork (.fork (leaf 106447348443) (leaf 13289011)) (.fork (leaf 13583959) (.fork (leaf 13878907) (leaf 14173855)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 4 (by decide) (by decide)),(missingC h 16 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 5 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨(missingC h 18 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 6 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 6 (by decide) (by decide)),(missingC h 20 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 7 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 7 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14468803) (leaf 14763751)) (.fork (leaf 15058699) (leaf 50064736314))) (.fork (.fork (leaf 125911294699) (leaf 50198970428)) (.fork (leaf 128461742829) (leaf 15976315)))) (.fork (.fork (.fork (leaf 50467438656) (leaf 133428404977)) (.fork (leaf 50601672770) (leaf 135978853107))) (.fork (.fork (leaf 16893931) (leaf 50870140998)) (.fork (leaf 140945515255) (.fork (leaf 17500213) (leaf 17795161)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 7 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide) (by decide)),(missingC h 28 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide)),(missingC h 29 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨(missingC h 31 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 10 (by decide))⟩,⟨(missingC h 32 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 11 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 11 (by decide) (by decide)),(missingC h 34 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 12 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18090109) (leaf 18385057)) (.fork (leaf 18680005) (leaf 18974953))) (.fork (.fork (leaf 19269901) (leaf 19564849)) (.fork (leaf 19859797) (leaf 52212482138)))) (.fork (.fork (.fork (leaf 165241889547) (leaf 20466079)) (.fork (leaf 20761027) (leaf 21055975))) (.fork (.fork (leaf 21350923) (leaf 52883652708)) (.fork (leaf 177457193749) (.fork (leaf 21957205) (leaf 53152120936)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide) (by decide)),(missingC h 44 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 13 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 13 (by decide) (by decide)),(missingC h 49 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide) (by decide)),(missingC h 51 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 182423855897) (leaf 53286355050)) (.fork (leaf 184974304027) (leaf 53420589164))) (.fork (.fork (leaf 187524752157) (leaf 23186155)) (.fork (leaf 23481103) (leaf 53823291506)))) (.fork (.fork (.fork (leaf 194907628323) (leaf 24087385)) (.fork (leaf 24382333) (leaf 24677281))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide)),(missingC h 52 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide)),(missingC h 53 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide)),(missingC h 56 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018749874179) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852209157) (.fork (leaf 40133852274697) (leaf 653673446877058986332691415044))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18143619719177) (leaf 44535120011273)) (.fork (leaf 4227337) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 17043571204103))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (leaf 4374799)))) (.fork (.fork (.fork (leaf 18143082831885) (leaf 26940249612303)) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 683387635040142857783157604356) (leaf 683387635040034771392100712452)) (.fork (leaf 31339638366229) (leaf 4325653))) (.fork (.fork (leaf 4342037) (leaf 47830433718279)) (.fork (leaf 30238650327047) (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423)))))) (.fork (.fork (.fork (.fork (leaf 4374807) (leaf 84114854322197)) (.fork (leaf 84116465000473) (leaf 53332286906393))) (.fork (.fork (leaf 85214231765019) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4374811) (leaf 18143888236565))) (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (.fork (leaf 4325661) (leaf 4342045))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 17044242358287) (leaf 52228882915343))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4325663)) (.fork (leaf 53328528793617) (leaf 53328528777233)))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 56628540203047) (leaf 727958917284696616160911966214)))))) (.fork (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4358439)) (.fork (leaf 4374823) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4374827) (leaf 95111044505643)))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4358445)) (.fork (leaf 61026049777679) (leaf 61027123585039)))) (.fork (.fork (.fork (leaf 96211495673871) (leaf 96214716899343)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)))))) (.fork (.fork (.fork (.fork (leaf 69826437963823) (leaf 4358447)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 98410250559539)))) (.fork (.fork (.fork (leaf 98414008655923) (leaf 31339772813363)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 66528305684533) (leaf 4243765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 66528439902263) (leaf 66524279136309))) (.fork (.fork (leaf 66524279136281) (leaf 772530197463219540782976663576)) (.fork (leaf 4325689) (leaf 67624059232283)))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 33539064504365) (leaf 68723570860077))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 69823216705591) (leaf 69823216705583)))))) (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4227397) (leaf 4391237))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 47833655336967)))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 47834057990151)) (.fork (leaf 56630151012359) (leaf 807196751205662006868798095366))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (.fork (leaf 48934106505287) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 4342087)) (.fork (leaf 4391239) (leaf 57729259986953))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (leaf 66527500640329))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 50033081294923) (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523156043) (leaf 4243787)) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688581) (leaf 42336231399437)))) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (.fork (leaf 4227405) (leaf 4243789)))))) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 52232104534087) (leaf 61029271330891))) (.fork (.fork (leaf 61028197556239) (leaf 61028197523471)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)) (.fork (leaf 4211023) (leaf 44535523156041))) (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62127843434569)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (leaf 62127843385361))) (.fork (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603))))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4391251) (leaf 64327672045637))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (leaf 53332555800661)))) (.fork (.fork (.fork (leaf 66528305946709) (leaf 4391253)) (.fork (leaf 65427317907539) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 53332287348821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 53332287348809)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 48934106505241) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 51133398278171) (.fork (leaf 51133398212635) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 52232909905947) (leaf 52232909840411)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 861672762837914890463374573596) (.fork (leaf 70926889394269) (leaf 4391261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 69825498701915) (leaf 53332690001999))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 70927023611999) (leaf 53332555800609))) (.fork (.fork (leaf 70925010313249) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))) (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 64328477483107) (leaf 57731139264581))))))) (.fork (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 61029942616163) (leaf 57731273482311))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 886434585716887172541300916262) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 66527500755017)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 891386950115555052973120356392) (.fork (leaf 891386950410734484999266664488) (leaf 70926621089897)))))) (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 61030076801099) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 69826438324303))) (.fork (.fork (leaf 69826438324271) (leaf 61030076637231)) (.fork (leaf 69826438291535) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 65428660183123) (leaf 67627683438675))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4243829)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 69827109511271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 69826975031351) (leaf 66528440295513)) (.fork (leaf 66528306077785) (leaf 66527500640313)))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (leaf 69827243630683)))) (.fork (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 70927023841403) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 69827243728991)) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (.fork (leaf 69827243532351) (leaf 69826975227999)) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (.fork (leaf 70926889590881) (leaf 70926621089889)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (.fork (leaf 4571525) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109412615250051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 92919001325703)) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 92919001325701) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 101716168220809) (leaf 128106594902153))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 113811198697607) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 131405532487823) (leaf 4489615)) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 119311307055253) (leaf 134704470073493))) (.fork (.fork (leaf 100615985504407) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 119311441272983) (leaf 119307817394313))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307280392217) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1015176725534081272640691126410) (leaf 4489627)))) (.fork (.fork (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (leaf 105014032031887))) (.fork (.fork (leaf 122608365592731) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 4456871) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (.fork (leaf 4473257) (leaf 4555177)) (.fork (leaf 4571561) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 95119232573485)))))) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (.fork (leaf 4424109) (leaf 105015105904807)) (.fork (leaf 105015105675311) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064700371882249584611865968782)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 132503030849709)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030833297) (leaf 133602945179827)) (.fork (leaf 1074605100974805312646807699506) (leaf 4555187)))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 101717107875993) (leaf 136901614297257)))))) (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614182553))) (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 103916399665325)))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 105015911309487)) (.fork (leaf 105015642808479) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4489663)) (.fork (leaf 4522431) (.fork (leaf 4596271) (leaf 124807791796355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 1119166711812874212685653246020) (leaf 114912724066501))) (.fork (.fork (leaf 119311307448517) (leaf 4424133)) (.fork (leaf 4506053) (.fork (leaf 4587973) (leaf 118211393167559)))))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 119311441666247) (leaf 4587975)) (.fork (leaf 114912455614661) (leaf 128106595147973)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 4424137) (leaf 4538825))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 114912858317003) (leaf 4538827)) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 113813078204559) (leaf 131406606491851)) (.fork (leaf 122609439694991) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))) (.fork (.fork (leaf 114912858317001) (leaf 132505178595533)) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 1148876064014398190837610709072))) (.fork (.fork (leaf 4489681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 117112149942421)) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 4473301) (leaf 135804116164807)) (.fork (leaf 118211661586583) (leaf 135804116066455))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399)) (.fork (leaf 119311441764553) (leaf 119311441764505))) (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (leaf 138003676356763))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 139103053766869) (.fork (leaf 139103053766861) (leaf 139103053717709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 122610245099727) (leaf 1183547452611514839355532492894))) (.fork (.fork (leaf 4587999) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 128108608430249) (leaf 132506789388457)) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127393965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 132507191861423) (leaf 141303419363537)) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 4530727))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 133605898215603) (.fork (leaf 139104933028083) (leaf 139104664576181)))))) (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641074869))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)))) (.fork (.fork (.fork (leaf 141304224751861) (leaf 4522485)) (.fork (leaf 136905775538359) (leaf 136905775440087))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 135805995245751) (.fork (leaf 1242968575345848894931856703606) (leaf 1242968575382764907675556167798)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4555255)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408)) (.fork (leaf 4424185) (leaf 4497955)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163867))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768245) (leaf 141304224768221)))))) (.fork (.fork (.fork (.fork (leaf 141304224768189) (leaf 1257824460501553204927940493436)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 1267728283084202655529647472768) (leaf 1267728283084220674326203465856)))) (.fork (.fork (.fork (leaf 4489729) (leaf 4588033)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1564735)))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 96217535471641)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98418035154991) (leaf 117110135758901)) (.fork (leaf 138000991215671) (leaf 138003004481621))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 16107044875) (leaf 16643981323)))) (.fork (.fork (.fork (leaf 12886106176) (leaf 12080021539)) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (.fork (leaf 16107044899) (leaf 16643981347)) (.fork (leaf 105564793733166) (.fork (leaf 117659421818926) (leaf 105565196386356)))))) (.fork (.fork (.fork (.fork (leaf 117659824472116) (leaf 138550545711156)) (.fork (leaf 105565330604086) (leaf 117659958689846))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (leaf 112163071557696)))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 123158187999296))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13423370312) (leaf 16107044931))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552827412566))) (.fork (.fork (leaf 131956428636256) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 2236427)))) (.fork (.fork (.fork (leaf 2482187) (leaf 2727947)) (.fork (leaf 2891787) (leaf 2891915))) (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3481739) (.fork (leaf 3743883) (leaf 4137099)))))) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2482211)) (.fork (leaf 2531363) (leaf 2727971))) (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3088419) (leaf 3481763)))) (.fork (.fork (.fork (leaf 3743907) (leaf 4137123)) (.fork (leaf 30670176302) (leaf 23690903604))) (.fork (.fork (leaf 30670225460) (leaf 30670241846)) (.fork (leaf 17516986432) (.fork (leaf 18322292800) (leaf 20335558720))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 22080389184) (leaf 22348824640))) (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 23019913280) (leaf 23691001920)))) (.fork (.fork (.fork (leaf 23959437376) (leaf 24093655104)) (.fork (leaf 24764743744) (leaf 25301614656))) (.fork (.fork (leaf 25570050112) (leaf 25704267840)) (.fork (leaf 26241138752) (.fork (leaf 27449098304) (leaf 28522840128)))))) (.fork (.fork (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 29462364224) (leaf 30670323776))) (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 31475630144) (leaf 31609847872)))) (.fork (.fork (.fork (leaf 32549371968) (leaf 33354678336)) (.fork (leaf 33891549248) (leaf 34159984704))) (.fork (.fork (leaf 2236483) (leaf 2482243)) (.fork (leaf 2728003) (.fork (leaf 2891843) (leaf 3022915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3088451) (leaf 3481795)) (.fork (leaf 3743939) (leaf 4137155))) (.fork (.fork (leaf 33891614792) (leaf 23691165780)) (.fork (leaf 20335738966) (leaf 23691182166)))) (.fork (.fork (.fork (leaf 25570230358) (leaf 28523020374)) (.fork (leaf 33354858582) (leaf 20335951984))) (.fork (.fork (leaf 22080782448) (leaf 22349217904)) (.fork (leaf 23691395184) (.fork (leaf 25302007920) (leaf 25570443376)))))) (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 29328539760)) (.fork (leaf 24765202552) (leaf 31476088952))) (.fork (.fork (leaf 25302106236) (leaf 28523331708)) (.fork (leaf 46843117578) (leaf 8176315)))) (.fork (.fork (.fork (leaf 46977351692) (leaf 69532967613)) (.fork (leaf 8782861) (leaf 9077809))) (.fork (.fork (leaf 47380054034) (leaf 76915843779)) (.fork (leaf 47514288148) (.fork (leaf 79466291909) (leaf 9995425)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10290373) (leaf 10585321)) (.fork (leaf 10880269) (leaf 11175217))) (.fork (.fork (leaf 11470165) (leaf 48453926946)) (.fork (leaf 96514024147) (leaf 12076447)))) (.fork (.fork (.fork (leaf 48722395174) (leaf 101480686295)) (.fork (leaf 12682729) (leaf 48990863402))) (.fork (.fork (leaf 106447348443) (leaf 13289011)) (.fork (leaf 13583959) (.fork (leaf 13878907) (leaf 14173855)))))) (.fork (.fork (.fork (.fork (leaf 14468803) (leaf 14763751)) (.fork (leaf 15058699) (leaf 50064736314))) (.fork (.fork (leaf 125911294699) (leaf 50198970428)) (.fork (leaf 128461742829) (leaf 15976315)))) (.fork (.fork (.fork (leaf 50467438656) (leaf 133428404977)) (.fork (leaf 50601672770) (leaf 135978853107))) (.fork (.fork (leaf 16893931) (leaf 50870140998)) (.fork (leaf 140945515255) (.fork (leaf 17500213) (leaf 17795161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18090109) (leaf 18385057)) (.fork (leaf 18680005) (leaf 18974953))) (.fork (.fork (leaf 19269901) (leaf 19564849)) (.fork (leaf 19859797) (leaf 52212482138)))) (.fork (.fork (.fork (leaf 165241889547) (leaf 20466079)) (.fork (leaf 20761027) (leaf 21055975))) (.fork (.fork (leaf 21350923) (leaf 52883652708)) (.fork (leaf 177457193749) (.fork (leaf 21957205) (leaf 53152120936)))))) (.fork (.fork (.fork (.fork (leaf 182423855897) (leaf 53286355050)) (.fork (leaf 184974304027) (leaf 53420589164))) (.fork (.fork (leaf 187524752157) (leaf 23186155)) (.fork (leaf 23481103) (leaf 53823291506)))) (.fork (.fork (.fork (leaf 194907628323) (leaf 24087385)) (.fork (leaf 24382333) (leaf 24677281))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [31584645172782617628680,43893531317140859200334999466348554,26611551472501694385986224773140496,2795589178279578608743152335584827031729545696354209435672,43567507215594198805125342282715162,42512821916204311943080085215842331,180786690887057399296261342489443831837,24502874215652749248897149037776929,2341300876828104719811335405163223560130594,180786690887057399296261375476134842404,32886730854116157514563312765433374896712696565801,25151990491887668129870123727786028,1644360050102290287785534671779975079858225,233962301564917945434038904101108486195,204715716399240931661029344854877540405,43567269502090665129625028923592760,180786691055414826935007800800579948605,180786691055417244786286724495748370495,233962301555033768375663631139632320577,101211738180,3644650234838908657026756776007,299849024472097771527082057,281815159004971260743622292214492958795,3644650234838908665822849798220,24989711405599679413259709092335697,29856974738307892383682901658996821,139865002074,149533528155,232141061592007722554888284,3347527697054309484932488564829,281811264772426257750606996552715341919,142013272161,3644632100508856551023087980642,1287211731688800043706501192404475069912759643485245540,3288099320137791868688260272229,3288099321908733349556975439974,3723878398533872701730916634731,30506011848043778176203174583111789,3268289863133344097525284802670,26854801702185222375792807223038064,233962301564951795799709967101868380283,233962301564954213651349200758264303740,2206991148294064896001969964121238533673771585601999573120,34401264525765547754731697400451205,26936109646286007343011323707789446,43162096766047774152942870219264135,24990355211791360284353322327609481,2308641084901010426155525582032168899842186,751328401830199965595201289394025873053751355124289675,43242750948432238402841872903016592,180786690857339584946068513693184037009,3723878398533908730527130325154,37889938074459964754846613085687973,22068687928586473165191941049421990,4575694797429831507103958143150,724429103592760930810885179347523987185035580486455472,4912455596463784758257670164658,2911758289621937579575088451763,233962301564954213651421275946368667829,652578758403213733504426509669478600073641563648954551,180786691213871151963536491380830638264,289791500822561956476607493682885169337,149533593786,311059879228909325849004238567654428859,4952060006904763897976056320192,41657524977320113908159717963498964063937754140869,42594189297145527381072347183255751,281815565128544398711162796566763540681,4912455596463820795857493037260,244587769029903480873579303445681705167,29856974723800339286011030179057874,370205737877623270992700598608283570388,44542568424457712653901311507501271,200727545010123037155373195676716568792,2753282619418823563321563877593,41945152189828673927506035142103258,38133366589275718217158620500136160,30830976061325863755319075577106662,30830976061325863755319076650914025,180789044280418483373714350468254404845,3268289863133308068728265838830,40242687689799242288995239051301105,34400779250852148744550678072135923,364888825894483607501085370367162192117,2911758290802529200292499755254,233962301564954213651421278145123487992,30506011848043777671793419247849721,2373977959347879584934389398718513078210812,1916619174420104918231852760711298420084989,26611551472501694331934218119287038,4476666848432088471460024291583,200727545178486508832921899181491556609,253903155380969617994779963607809233154,249905249059177049409469909313230999814,688496622642236233526815528912448569580897717842022666,22392612138036380899976930207600908,1481023850745307100354381416260042962178317,180786690877146625427060612515202601234,180786690887057403723516010550748516627,30506011848043778158188776342065433,297460470046,346857443616,375853191457,464447705381,493442273574,592775516457,612105228586,631434940715,650764652844,699624689966,42837340469862738669863241236418872,43486615319706200879726026239840571,364226159007942117296540336013489213759,44461359499843887198057040104984897,45110475893359959425771834543509826,45434994447018386152554990564086083,6225499801588036,50986810552303882565,37834773508040888646,3332195208840690381024923976,138790015305,138792112458,41944676733798531495709248820711755,41944914447302065171209562179834188,139867361613,139865723215,139865788752,139867099473,42269195287456958222492404841288018,359571913911343944009470142126040813907,44218049870799285927118155486925141,152889137202164522094935,45005300166602592601,48284320920245506394,140939333980,140939399517,140939727198,140940448095,42593713841115384949275560861864288,142013206881,42918232394773811676058716882440546,42918707850803954107855503203832163,143087669604,143085179237,143086817639,143086948712,143087014249,144158789994,144158724459,144158986604,144159510893,5318318563466990818758951768430,147386437999,147384996208,148459655537,367547281886053439246892984487722881394,150606221683,372864193869193102738508212728844259701,372866140980544070470415081905311453558,11727108779181939756539386073463,27889532496541585784,36501545289544438137,42269848960903835281478738002481530,42594367514562262008261894023057787,127616597381139409817474135336864092540,42837994143311386508185462827782525,42270086674409139736314939791774078,43243642335384419916664407853502847,42838013952770161861408697499455872,43162037289307330768059620097659265,43163225779453746131677400647471490,151547569558994949788781544544769544579,152876797574589324141926698456850829700,44217594224227918884573400583508357,45515668438861625791706024665813382,131609150117448007902241212715644424583,44461220852975272587126889360789896,43812342201985809133755960339599753,45435014256477161523720047385776522,162184964378319169525456040610255344011,26556304278045135244,29871279061379387789,2314155410628328609527173519,35816835417926275472,2363081610904816286013417856264611632320913,26936753373896771997326899487871378,37159692081219635016118158491750803,2537306182768594302271188203159500588323220,36672854840490146402280107889758613,29857420399139886651724736125899158,3089975717721452691906410320279,2614616411533125862831633338776,4417277155666058993050818908569,4417277155666058993048671424922,30830500683885788332523516058833307,3723878398533908730527935631772,3723878398533872701730916667805,3723878398533908756916214698398,5070913132336810622118589895071,5070913132336882697304813867424,3763492480381300689683561189793,3723878398533908756920510714274,3644650234838872628229737812387,2674044787859293618926168248740,216680227991626147812073671582868935077,4516285764802221305012859179430,4516285765982939033117443494311,4516285765982939033116906623400,4912455596463784758257938600361,29856974740725743914825768683082154,3941850147122770305940413682091,3307908780684068547398021353900,3307908780684086572792720855469,216680227991626147811965585191812043182,4991683760158784831759117455791,4991683760158820860556136419760,3248480404358026903089242706353,3248480404358026903088705835442,216680227991626146631373964474400739763,3446574989898129970780940669364,3347527697054273456135469601205,3684254645279851767947855532470,5031297842006212819711761977783,4991675297235325671585865273784,4991683760158820886948710453689,3565412400770423373424913289658,4516285765982812925730270482875,4516285765982939033117445460412,4575714142308998702820923478461,4516266421989107470946063880638,215350837716757361801984392577199215039,3565402728330794740662689599936,3288099321908733349558586053057,3288099321908679299764377227714,4555885338949590164649665761731,4555904683533645479585176228292,215350837716757361802056450171237142981,4575714142308998702820921643462,4575714142308998702819847901639,4575714142308980677426222141896,4912455596463820795851050586569,4912437462133768681051288768970,4971874301531059630702224675275,4971874301383395579727426818508,4734189810446059357422129975757,4595504256057592763350442840526,2733473164185245202239662985679,3644650234838908665829293298128,3644650234838908665829292249553,3307908780684086572791647113682,3307908780684086572792722690515,4555904683533591429792578015700,4555904683533645479586786841045,4555904683533645479586788676054,3248480404358026903089244672471,3248461060364195340917863092696,3248480403177309174984658391513,3248480404357900795702069694938,4496476307207549781085215986139,4476666848432160529054062219740,28559851264043388645279596993843677,28559851265248772635984480359682526,3644649025913053013600563106271,220665883688486002845391156710414389728,26936159182022499016046890506031585,281816538773338265745710202053815701986,29856974723800339592255804840251875,29856974723799454148540266781774308,29856974740725743464459209144701413,40242836246231324739633639013781990,220668399459958907385740074008964403687,41216391921713714539212265485668840,34401264525766285732600836907078121,26936277996459205673996728802873834,220665883688486002845391156707193164267,30506011848043778176238358955201004,29858083935000943687647064321692141,40891873368057206489992163032306158,40891873368057206489992155247579631,30506001937269170889557269914817008,30506001937267399876005612752736753,30506011840789484866328297576567282,233962301555043439782256570371100021235,244597423605431251003163463579737821684,28559851265248772581947881634042357,83315719020552326620358491780189999010784900813302,181245115454917082018488752111769658049384592708087,1269232338501753784280145374108639786889889920920588792,30506011848043777960030392737829369,26611551472501989533895802172477946,5110351897358949323736796631547,2896650335649181557428597256690425469669884,29856964820279139505146324918505982,36997412994932974555177245632369151]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 403046878131256108781001161072488709411110308431364106578449522910455581488074831368905384624206679754760584626923474266396829933030976131550110449752248197475954415070985031118776094930817271488495868188688812740657026222715008391777533153817063884217283150629726519195846369897871411368988299432661101385626871874842627546227825159039882814245710453912774719063127187249178441156392239051529706579095274049303219378587768704469976143299387687714417026479999762831401744975755271917181533972318132686994743829721133855434896178121898276169660105631026279252774553746104618716831316204660834276158827326184468577156499300499176889457913876842476563664583260998967614242105669010349911261615143952697380428982044178312919157210637465694661977783481761488060385739691356889862686452709227594968122664142231043205116976039803806088171267832684100794201814704554246882841404891249437946893501357942106272757380378798172332998751354316343186737532599357350395637633044975465866837781545213166411571438288291500287747557647715208885623521878163472902510185219467292520283028670664455536723129874206893015422383514254446638501157489682579602145362497801217521356480359366611352297058203412648832601940943736037928629874820982034154941255890499756364454055386730120469205993832299721691069330553963318545600358876766364770757315083122857353480101195060840892455103255524160414608390452045010979286611296553550526656373322614173527021239630927165989123645426714894420302042699624356495531512448289772491699249519325102540949187221167388217399155245614157783907369459589158363115512402679559284674267452692939399590803305932391052393670151467525869182334657667630603339366807131701842157963754072721389540460203809140447903374974999277237547749548784772309272428443219078932329351084077348224245718607707711170100802073733067583045671970911135448171267282687876689480954947295963370367312800785076340694677339068576244166823593437968451070881873064776703111562255360911638999404495330596260944822223865167165945141171500516767866919786453759667920225602877419133644496003405263533119313639173100766924529446225644636344269731064103301053853865922510024492291358551125560400735345380933142872106449373098791609008563500196768107772623844370116015543504388617394931302990007683219000336334819698233705773015494007978537259719407015398313770167517090636422735800183338940457596420155800518802854562983405363134768425682110973225579402630008957306822314509922728506030568670201950648392706036853128381493601468267680241197448401423002013990617928373908354933860413140419327760125706259408241855108268101955242315068225656488135285908877663873826239825712044125741540122423346592637575774586551345758785791467068011578333120086532455696872608605765609058521966882356358742370092270594863703404784141176569034096809622685067416122754071273276758277969013856013728939765435439409539156078379176637988084291178960956549528863923723186103991746408253414862148467721164112020128173376485356463632908504794923013941913168472790899097644624236004502450887935332794189224893431102027618255380943835083641306510572146586779777701174205149472064537425772997009721408003613164083279306293459468310401434307980388297609035040674232513713014854994174550910773861977450779211180120415037439520957784705637988223755463315704023136412469320561493290551600634392749676348842911440038674620317214578302467991479302359121868076813159159095838772944613802050079410297054837662884581224221920279342167268095580507551499173582593328825201860494875850765736616295825784900801391924775643308425308487777185617703951696240826056305068751347091984670189444625697096703050138181091571462683466196044645972531917410711239671712749653521712195826605189100781090152562893665557235594452322343520465516094482268991381669922608896490574203295601355154126850906186476703195140950288018911032457150375010770755686649712882254105291918905081856668859499571198040969346790578490981337414682109672821456807569293396963712517591231521424946740763928612975097730727294569942636461504621806958968966015834596664254767236763844923338407619447601476919162900933950138891275287065368221334361465976919152390123506641420810875007916182794505413242773833872573921435101261539242955993859217950782463724023814414333381993564552882380421516269477809691521010011692376615517423830419402833221265580025141920435286347667771274789550169289590991696564222)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [28559851377683448706738262461387265,220660853759855111717377115745044271618,285803330275256584802972368094839116293,3308021226281116220164237922823,2945617771222271256450609009104409631658505,29856974723800339718400574065512975,30506011840787714159041206554366481,36997244631460116396829827500610068,2814898823222011153470953464510555282018837,37321812696675042628810070742700567,3308016377443467720003592458776,3479275619725248328983523385117586881175982618,353584951541336113086410922290035364382,26611719851689850257485671195480607,30506011848043777960030392469328417,40242836246231324721562065900442148,233962301564954213651421258353375973926,2983763960870201269144515635557336877109800,233962301564954217193286221088143970858,1677031144686099795064038543006562897465900,3644650234838800511252675727920,2548198542959277460316934557748587632661044,26936109651121710621469840138179130,3211666673355196804509224523548354820213674562,61873882743110768079272927116355900239228074247995471080002116,40891873368057206489985562741314117,22068687921332918247471179847045702,204715715834672574343773432228915319368,1916619174419807806578237947275339799302729,4516285765982921018718397141579,3288099320875715681430851162700,43486476661956663344217073532375629,24989711445502495691966087917867598,41216391921715633288841700593537616,233962301564951795799709984695933473365,2308629786381926529147720057935600102412888,281815159004974888111430989679873495641,233962301564954213651331188558778077786,36997581374121130480728698708562523,372204042546194121397460360335843201629,253903155390880391863926667978708062814,4991680133381362016668612301411,37322139518890485843187749662102118,27748455804794756830026510030836328,281815159173344405303593612030386639467,29856974740725743986881163159966321,253903155390880391863926667976828752498,253903155390880392306648525745857991283,35957838158070603951602345933139628638858858880046782633808501,27098388731364037204309181976842873,4575714142308980684023291908732,353595011675925481313622101479824364157,47489730822237565450709589855320293242477733425583309436134607643176473220,48615614190648504690371887937296483513860277547087775211197063,30506011845625926573037906215735945,29856905399157254167244872430817930,36997412993724048735567014504174220,4516285765835455165716335202961,3723878398533350242383841366675,1677031148742631301095789977472634523882137,2853011777545171869053897302618575758234266,29856974723799896564157659196330652,34401432955729326045929113350574752,18912295184120147033204779246008433098511094433,180786690877146625427060645501893612194,27098388734991847698855393933857444,180786690857339584945564070951157764773,221990000487349908961091957094718018214,22068687851214777970012093631697575,3248480403915305045320213467817,348928272010818129802198241841128772267,30830530399283615051696364278157998,40891843652659379770786331343196850,40242806545342526317202417183527606,26611393006504373730557868005102263,3723877189607836898926196953785,26449272401930183902095358774317754,3248480404358008888690196353724,88431287059663199562113333663126607758584455467709,99064255168,2989169261727679066308115019293094221714114,353583896776798888393265819896591225543,26611551472501694385977413647635145,11683460271360928952060639893885644,19797969284462789248712895581131469,52093929536524157817553,26449272401930184010181749831209682,236968727547448260767086522290024252662352056466834517009813836503,28559851264039846780347651235779289,233962301555014424824607943530302182108,289791500574969112473386983034631885534,446104400660633770826765023,2983740694593111372720779261350234558567137,180791640716103037802978328794078909155,180786690877151461277913056608269046503,2308629782487614741473922008970908514128617,285803329829580036330057194135986017003,40891873363220765341772897511543532,200727545634048443732645679314963469041,3644650234838908665820970750707,36997502145959059028320866741261044,40242687689799242252957645939315446,281815889340088927395115333149443494651,383588022409523337463253539447978416704227280040924545023863431207743984505600,1644360053834293268931615558167771929416451,22068687852419423748623281525494533,27098557110553816461373319265325831,291120891097433160043116065561255809802,353584464694173729691511836379152716556,353584464743682867896637870471059149581,3723878398533908730527935533839,353584951561122601090581810463697343249,35375028196935940409237765856301845,37321961263987309521768161523143452,309729758638744421663963403705993138973,350936555684355638941192705867319153439,27098557110553226165562959485932320,4991680133381109777697224823587,180789044280397931634582743388680098598,24502874167286566609022247913329448,40891804034951787901624815785349929,4555904683533627465186666746675,3054503476176499251293082943919993718313781,2308629782568744379888528384419723834823484,2308629782568744379888528690664498496017214,34401432877147376757435356195066688,354245183993957793293813470082250150722,5001520781139922482923904701255,233962301257901561250849151631009780557,220660610242190476886619678899851105103,4912455596463262281318677254992,34401432955729326045929121403638611,30506011840789780320504644432991062,2308629783948037364619671061099467362276186,29856964820279139865504664390112091,29856964820280025435358374872519516,271179956003212031039719917882912281440,29857420400348812579478538015904609,233962301564954213651421278145392120675,22068687851210498055109441380160357,233962301555048275485498989095393694566,233962301564954213651187057966533350247,233962301564954213651331188547771994985,26449272401929003310474641363014506,3723877189607710771739761480555,30994037522091017587401644041540464,233962301555033768375663628940072194931,28559851261621995177147189905331061,26286993318060046896767398479762294,233962301555043439782094429789128495991,2559086911815070201849981086213733035479928,253903155390880393487528398838243988346,233962301564954213651349200745378911099,233962301564954213651349202946281673597,252563623901301424001135972225541378942,28559851264043978941089957041673087,233962301564954217193286192484198159232,210879745457440408910311435083434408801446795126749260653453876444515304051730144405230468,281815158975264327168581900466495165318,29856974723800044570442618959860615,289792230989302851790598324310127547272,40242687687381390667784777257948041,27748455833809861944499745350947723,281811021314183953288591506789509632908,34401264523347253393620483181908878,2308629783948027463517798767140080752792464,4912451970867007538901256016788,34888101777375073651259213396513685,48615614190648504690301103221341329061909839631874112532517782,33103002145452433817909320525550488,4912451970867007552095396336538,30505942506474107620828778805760926,218001829662727834746766376423557010335,37321971167507623768772767603921824,1774997241655212254364048418374820850406305,271180037271470711399096520520044909475,200727545178482882498184913062997463972,36997581374121425610610668426498981,26936109651121710621469832621757352,4516285765982884989921915048874,22068687892318255800852101250421675,271182714549567408672370972777689912242,4536115777825355249546074100659,27422946905149826026989546490663861,21905774902143333542426947486847926,32291636405231357677767748917236663,23853123972656866553195402505589688,36672854840491326993900825301062585,26936753379942138965160792841163707,3288105366537777359709937374140,1807715529918199181233685576704838732256189,26936753379942138965160789619938238,3644649025912980896623501022143,3644650234838854561045811729345,3644650234838854558846250685379,36673023200336669877675805619884996,5159836853209985630387390550981,3644649025913052998207131882438,3723877189608053087104158897095,5268813058533514346204580942793,5199430377267353556949168985034,5546266388730122256313482351563,5278687557543279717963870376908,5159845313771883211573554451405,5229169955971864506967905407950,5427395123654208079483262866383,5397655544949697129464526443472,5556111869978225804651614344145,5229172374118651645804191093714,3248480405686318590380841636820,4516296646167723597784045884373,34400779244806634040597222914266070,29856974740725743968868964479964119,4991683760158784763576779051992,28559851264042208053658877703492569,3723877189607836898917606003674,281816538684205374286563181407927276507,29856964820279730161315023095763932,15577564092362419610404890259657693,15578039514540277747539672810263518,15578059323998757988886524611204063,16065570082696290027129054286582752,84046469850110801667176996604208202771188301173729,84046469741211138277124083515476416228747823289314,180786690887050145741343654714395562979,22068687872975737888951016173573092,16414829489969284127477428128339126327112668133,724429103592755476988986430860472597487111788793172966,13756425358559305945015820540031535847094758882712470426600,5308116408388396331776202835703656451886126057,1484759985806680734566151157740958848232116842340291562,16414992826172372935346372078371774988754129899,4728248039213607473803321072649480717419516908,890303138916322385283438928702860867893276887937885836279666709485,1287211731689061386545984753071077159515751818330379246,993848156205877428237179536917616913653569662451258351,6228801275882200743690447647271116376580246248950595589104,41657524977319448158416254658033963592196535981041,32886730854124797821054468377034102546341315056626,32887310717063413337113088666322112093838343508979,904032306555553959089378864881746533872071292051985396,137396854853381059034636891753295184823374985565173,246649203652294713418978294,513821809949334323628872695,55635704398676391728120,330041766593454182076879865,27422946905149825990960749471699962,26773830569670458164952863059579899,43567665721489318332967196431586300,3644641772358171295239509677053,219331625674938512720687923119402357758,10794834846150292915268020629002363706244436991]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 57783572321126944114682637072449221445400724675299625463450867581614404379908146398590944148260510353983058821676946328484442364689426555054632353793335084767648894310706893172659951540111850950628882518110134302388986159860477043867044262542776941142791712860859820170994389298575766513159972534129346797025538645492216231466781312964190179553792775066505689965427159467031714482052650064876445222858716009311059828971731431446385218849177857497503093743485685996401656388133977615716210996130345025541267703341299069995298318492996789946928348730058525920099218670181502966070343213475166993284917296762500357566144303685479167511218069325102997103760136504291474901782512592235166424362355391134196441370579860060697757401358798568153538351380852721355197115826383865613982487344476908844813182484035547825877112341537737275561039664804648063796847149889441463013271735292451439998199254082823224434953860557038020035897407693519667439118654164643793577118144602676288893311312048654321799829508681982642532502511719347922874233343721029788966669245361676591666465909992865336199759189809077889960053966345976137979667103241967609410878823632527533302802515415791760690948141546268439164545043670036310345647240343567595784475400516044697166466389488192194767534326547720489666291018295661543563660448566254198531804961320997880295540210001010655950197188147964942294463661602518482116768945930712068653559447445468450748632775388520452662396367689049079259048346093590601362527444918669755880902484788938293742042138900834476873187192622092290779658232598055229277256582225368839860370717940821603645209002355356600615109357035113463447295548709715684130405480498703332150467823555011559862877695422911988788492902814313483608031737885761850468246301267028042555285536559134292741988920430232465866937358812400616757744007089125787092094238629998665317653751386250036903615482949272432533081458604059315585313603281227776400645046719481491275626834747969096866464440319807003606046621205815715161771361975384538388217655875769364925004075152378994919765468747142183349706346455310013366762018427935471781761295881961478997702156051095696608123789532489924621379705597754867136680522622431113377296730323106200796926742995649671737968283946934430874510131361154315978139597212711580958274503453940073423987893240550737271840156116781890007156878029104339444769509206068059429484127764241579178505135597183101668938639455774374371349817047629519628601613483839232527955699056535512295585004124147456742563910261543731385925048414497019995251365050433506507795350562116367533490883006254323164975378727519997277438625190558438226158443573440523091142937103472434937587045364226793821479420673349198305662484529697862572262723081969598654219554493400306624823571760496544004823739168244174730944785629323661771370899127020613718580460473928206519318813091749350041861952042526903745482566522395633523125200423017645856378683793216198144555712828581130620030904901254709363432668550304202122581765423435645079256560598058831392769919354420067693253784705769345878610164786176088343925169405300904306817045590372137256525048667763592983066747152870443983563388097240474898357074681618121195900782956878864439167740421710675560017001425269636031407067288071133771645689552789638794348579615250299297912948662247309765704455253482687372381080570036020567937600528246574020853717507942763905735753578528552954395623880559647618142290953956215964368851937747908025940736380986478483819089247784723436282912078491521344046281057707566610037355942471704823960637694276396524975634183720291498468713803994670562375487737581592494184496644458244195170784419734245358918224993609222730073896071816974023451522403663166890949161304012695417021321596543258505413668478702971975973648858430093120285809900287008058522119898042576423105562636282952126423770379658494589953698040257424220736496299996459700081380164512400546688362356523724792497204021462512405289522166598353985861793148651646204356719218936846440910186671340772003345090910991437138372013843673355798769865807519732046496271026698667693872766600264623004008797979166)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4728297049179121278206568344148675895746466816,16772077008469367557939073700137227937635111937,233962301555014424824607952326395204610,26611363294734209913816903898600453,1053717844979177208324426795761812552790788022872183814,21905774932368840270103697900540935,26773880087272767395863820668867592,33103021952493062383989320865027082,28559851264042208053654481267594253,27098557094836009810795287969993746,200727544980378624075911516424575161365,29856905399157844589200000361731096,7293363314002684625731742794735875928896750557213199699935850006844444,305890850043512615075845149,26611551490636024402067829469484062,233962301564951795799818077685403882527,244591987919674398055284646012853326881,244591987919674398055284643804702348322,22554891214652225171886366141912100,257530865491645278407627815,244591987919657472651088220817162933289,40891873368057206489985558176896047,11525420147888172119303130349909813194060612425974048363569,40242806545342526425350395924059186,271179956122054274810954279288916677684,579284300149108410358093045416603361004299454171782445706459386934,2896563935017990779398043879188531699061815,13045727517036719166927110706241671148081301497456006075448,252696047728959893805208633,291381969212619597805524026,305890850151599006132737083,267204042845844429560878140,305890849665133280562779197,291386101013034349661000766,305893210848409899757474879,291381969104533206748632129,264785305961134982571234372,284128119074969049366533189,4595504256057592754539315237958,232139290200129495896167495,232139290488377464233923656,36672854840489556052283616873845835,2700641055169211538073311732757318437180494,1807707553008008659808745263439079777145935,2482865656764828064956886404589657759159377,2700641055169211530819756815069543388943443,12132650850421501818740385725944971008944641108,20874875131029300816727672950016243774485697623,307070978079090029669620314719448470616,329669314529091947514883468587975054425,36673023200336669751432079271695451,15700944319384876782061401810054916704232805468,303082807254476418970202764640230839389,2482860339852844916829585183924163457324126,281815159004974887521045105129060308065,180786691213895330036846605238414873699,1481004571746467187767210688394810408146020,281811021304280432974074240026029593701,2700641054682186101441566071052333628789862,30506011848043777960030401059263591,30830500683885788332490530710000744,26936278024267008336379222115619945,4516285765540217175348414256235,27422996422752135257797150006940782,66696020751470984332238641286424865389959195665997090630243439,40242687687381390649757184340431986,1287202231928277182200142455520274339261030427176408181,312388539307329073158672848823694070902,2700651024622568822049930024831996932396152,353584464634741726735062828236680893566,233962301564954213651421284744609404031,29856905399157844463046434237224066,233962301555014423791446169010584720516,1921986594551649649267268345641602916652167,233962301535236399153582381987590575242,146231956501879065492346047602095461518,19148773691801817583112870067967119,19148773684548262665425095019730064,19148773691802703026828408126444689,168164624139949416943463810123488564370,156202140085361329889019104879049708691,19148773690592891763498240893260948,156866754083246534270553305240978855061,291120647708510662520489239448689251485,291120647708517916223070978194240378014,48615516104947212299516651258820826480924079317211548965934243,19148644931530030835526295170847908,303081428020920063711404355173641884837,40288013329350044783782,2308629783948037376709519607059730924836009,2297891170954439507351533884590,19148773690592300530798420327142575,36997412991305311526497230684722352,44715231907040337171634,2700651024622568832932623638709862506960051,190364379786527528689797573576860951731489330009271,29856964834787577560138378168931513,307070978079090028782086772820416107707,252563623901301424001135972223662068924,369544369441680971505835721251974354109,40891804034950016671893775145669822,18824324433768419273541641257096383,2308629783948037367038113050142697527186624,281815159173334733749390673818695242946,244591987909763624186083913830461117635,37970849813664483375029323817424069,903467175374892033620678687607837542668172324459444509246907225287,20874875112419865367970481182321395421356397769,285803573664171828623017455461854549194,22068687843956943137421666868925644,2482854356785341333708744754586965487129805,204715715834702797636837746145348457678,44461082167422359932136099688846543,5486560503535783591158812091441884316251034832,350926332983410195683655685715863606482,3016268536164266604342102009509224348615480805237666944212,34401353679209778997006357381780695,18956896690471108601751508289162882881096258782,303083537391511588601630890823316935909,2248360270018290800717692245224,16414992826172373321601803240795493396128503021,25022492476839017750872310673385108557008999663,281815158995067740428888890052562916592,91801559109827431071125663990731657176453311804556031249356018,923236731531643793859318113549608367495993492469341506891855172851,303082807224773112024993073635566556404,2308629783217791385889254972650641752855797,253903155390880391863800549596955645174,5934523216631852802156903693408321458080642445409781814519,14693182632880731159976455882604712551061357537463550835709956976425462732030851683579,1279607931579280019289352285202046535505148,348268039251119611297962568813996479741,353584464723875827563219733036420633855,180786690877116401986188172019386979585,281815159173340778526134768148231230722,10705403158382752717891991577393853928930055430,290170532059437488627291399,233962301564946960096539601562290132232,2703769857682865580741826778385,426754503997075399563646226,2482854356947600610537958117978543497418003,227315350279731087573335632499870209300,253903155390880393044806541060623799574,1023778252741565632822899702773044171239086309555410414,2515527447320733064713412896067100556137968,1022704966094830531372374037491515584245895846397922074196177267588333639737600727435549644273,337644682622650940078728591506078176754,1022704966094749005597821507568659492148785448535369575748610519577171265554930753533253293555,26726716547044971094612523646527556373653705977095840217645805784187016695,1272175801818263343651369781733387448161010585473914366,41947519140855784463350039271511551]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1288369632661570773142858363219676335739908226269443305921978759269539686783575121640589818817042958642334846963667862769579176934467930855791313016525797487294560140430315827602579045782639099986967155099970390479381596824965655354956477618918871109779492506123698132418911203637656457808993867776529928428911498811977402731860735198382848018368542641164880885392080369142210916769098739750295308125976170867389484554239350101753460037106175243524090066369051795137242218839433514961149111492659637732000385237821663909199279537892906845011875060606780599014669362087654088756777706550966041126640202001745574868551357394296211116481243316638530342017773991883549401730001299295038925825489026481337899462584568361932813928674880670053720945298440616935770862309863124693889961469676565426564594882027699814144943523881227727764387530786526514600598867155031764872794967192171864880313426386232704821882875952470188197415955100426390539973832473320439371001571350852761287392597590307745038260730902670907904676580236696716162132691911069581220343300165415515232465363629587979146950189544886178638677287289166200584982613960110140975562230493041471525919792336229305507064197468399191662638809258278139904359785270892106708432566005793296305652372992880061645351918345044795960519780749899103268509064489402149864696486072268283431990699953052813226750248313630252372592907102873326081055593447763424018944843375773713413620258384102912044658611905788086637710757954579464938635081354883359635242186676825075520507915574156333157993734441155080237134654713554715852264621168682677010293203953152219582577987964209435739141947313071817082771988874866803635546011866329992498515524356827166957169576371007781956512810742505902755744169844689291013035872809168991018884264866665041076445626718993368273114316798302702449142688749998263245694961663871417123687989846976066547263282781915821786341962926429969143591237970254302119388404289306684067384906798978927562563751027672542743332754598582313396362627488928803151052352808501322812874573266632470375951698117704874414537040277105951602350210081877884419823749537343184755969142770229658431238047085349088220431002403223600607406947186032465003523698289661989233440979764378244258406770618787012443960375413745384549777464799621381256244270134304661271338759592207288120425544699618285237622125431749527481019246839120661196403663207357915393874580692268835248705900723339454190928762540936190095128360349116312716631420083785347979130619157099186532933609657528809311222514905526347980107428154017764279973232450720490738567462931112033477612668390541456995609341737530924501221230303705761633010802256756076216821087392768367405913381043955747144621510041586926011281616601006819393151089102128587238049175730964602625410586536748557398750020533664024769930458576997082745019806314801702234148516777742802053196207844058208063571756518205779751834834918378333612929012110432561969084197463070471891768245282151901969300990027534802725332005914222711420846279355054934588185882743507757890146901834858402164263146833876702853272010847552042282204078694009948415473341569924754765564288001613942504892854874822663293140287983629006359898109638009858106328471054532527244597148410824978753995115982427912910306973937590425887262189562075536372880225434250859570512619973796711429665227964927657601611985382098921345487951221565545017224892717598277481079846335847452281116041339347016892073526520151034043271544588735332871726051313797822025530417087571092958781274453665225270176125154758205559610347609283432634128998732664942159373085821939071121690330185024707184813620613042)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [426767639664309891006305793,3307929332865723853856846681607,28559851264043388645290593989170797,69453588510942876782680803064774480808522812281253896604082749380196979882082022665406137203379246705,2297891170954313393351990285939,3763488853013203693685460866676,34400759436557670040780546606634613,329669314529122170660337743947672589942,3644649027684030463883810870903,329668097495384045586110651960160949880,3248457433439234608620227499641,1916619179612401810617931395933926134388346,3288099322646693184499247093371,24502874143112625009266541457872508,29856974723800044570442618154555005,281815159173333524528423154010167711360,307071221596769172790912939762900801153,2548202528128057828306536492524949592512130,3016268536164266604342101360234427708220789828257075795593,3262538640996700573072817827945258346393254812095262092395072282695306,110281812590238058420995431133905467835026518504870970742019723,46606769944933240193172491968952815015626232996585140420613789,10397144241667968499956945437463353133148988622021223257759,146231875312814690492638425709305829025,28559851264043388645262002928752291,4421878878062363603966235601887848049759809906397408231802826718975653,348930787247542048227791371861170951846,426761587546799704031467176,204715715834671364975213941032007898793,26611719850481367213785215750379179,159524560086853817837866151363186267822,271179956122050645967460099145922778801,20527908200861723461599677814281907,271179956122053063819099328404272191156,127615705311688316764887603774697674423,19473014850163799940082901797344957,27098557126268228784850818619086528,227315350190570389196951915093632980674,343615579006593158382684746884321711815,42594189288681275468073293433640649,28559851264043388645290593990743756,128626952999588363535025632936630347485101756389070,154206026144849753721635833526206338768,220660610093619535775259639995359663825,27098339224645602340967028900697812,233962301564954213651403263746882574040,1170702951358234916975953432402840929703642,28559851264043388645261990043358941,253903155380969618437501821376838473438,189999762744103641826122243552342881194195961353955,28559851265248772635991076624144103,353595012795028115630153512276848645865,3288099321908715335158465959661,233962301535236399153582388585734084334,23853213104339695100575195242534639,233962301564954213651331181950702229234,233962301564954213651403263748223276787,40242836260739172444785331632641781,27499819995773938249026566444928867184547545380063176568491201787302516472,27098339224645602340964829340571406,3307908780684068553995091121935,233962301555043439782094423179441772305,233962301564954213651403263748224849687,1213337482574079236050416886912039377805979827977821617514705496151833,312388539069637331913352153700063975196,3723877189607836898926196856605,2308641084819890700932639740295612485343006,27098557094836157474870455781857056,27098388731364037204315770187912996,27423036036831769076487460338374438,25513157709174282682218376104739414928141933905928956340705068,3248480404210452950499029423926,281815158975264327168581900465689859895,447606166437974528901801482594923707482724822594568421091072644923,26936753373896624423361110571652926,244591987919674398055284643812219459394,27098388734991847698855394204129094,3307929331389984325761059297099,417973296122710521150444368894617245629709106669743218770074858143181804148557,233962301555033768375573552548135999310,3308064747610334083452219365199,244591987919674398055266631612733232977,36186334530543126292360011998664531,233962301564954213651403263746077136725,30994037522091017821628415673833302,353584464723875827563219691251489118039,220665883688493256400344882080453662552,225985959965222831388090661004582360923,233962301555033768375591555938642794334,5268819102129108300886286178144,180786691055414826935007816193742935906,181245115454922399173920214842192416816532108351332,180786690857339584946068480707029899109,22068687892321207279888501615794028,29856964820278696837386727805327214,855727453299151705431290333532192108031511412372274419098173151087,180786691055417248476049887996368328560,7171536714892235045580014709345341901808195542800452347035116464346994,253903155380969617552058105838779996019,904032306555553959090758237076506007704358698726201212,2983737371523092187778682365280833205442429,180786690887019920381739585985157633918,3268310416200443119517873313665,3248500954916242623680628397956,30506011840787566422932642013616008,289791501119667565757524826864502839177,13470597561009150869015588264451108081655453578,233962301564954213651331188545892685707,12283359695003922373087546697964693971963392960422878048601974188080539884730073310422714370070419,26936278010965872715395334322427796,34401432941222511394496344577283992,2700641054925822622829491687669951421749149,233962301535236399153384214796618799009,2308641082385991635302718449500093135722402,30994037522089836995798518816282532,993848156205877428237341806108847068824440280237316007,19447409623045987179269186199517670939242928042,291386101013034362545903531,506617338093538158148531531013125406384999411639945618031066224782021794731949,3186981883722842353924730014967062598204842367994117686347113141281914327141717941,2700646372324643044325654581691863984510902,252563623901301424001226044216209479607,348932166708926524136348511668171511737,61873882743110768079272929775055310440910392639517419519940538,923213230062746506126493716308128687481682083410447980348891731903,1400961865891750084465633453931906459156453945992714178,168164624130045896629180767924295571395,233962301555014424824553915727936788421,2482865656764828064956886512799194118363078,28559851264039846654222670534547400,236968727547448260767086522288694781277651896773849593785499097035,36997412993724048609446432386324428,1604408734238964923575778960157139717014373053010909138,877076629774086410166747934271788569830662515753605264844727097299,2308629783948027461099356543830505127417812,286543756564327973703915477,346278497435313939672508409063586043862,301058688161589705540900823,30506001937267399876005604162705368,34400779243598298606864944455751642,2559070961079120782859506240529009671346139,267204042845771861793445852,26611551472500956390102677898500062,318464911928144659463289567314833011530518640504919851617652335839692730767327,1782773906576925186282236254176,1069691426925276478632840239073,3644649025912854795834472437730,29857420399139886651762124353083363,3307908781126934531351048034276,28559851265248772581945684221499365,669741501052793603087434263608826733369318,1366734840804053956537292051786639048021991,204715716399246984997026656185748166632,28559851264043978941092154455791593,28559851264042208053661078337361898,28559851264043388645290591843031019,1677031144686099795063595677013812167088108,724429103592755464360590066445747950843391132462749677,35537188440980157873470171854346222,3479275619725248328994404160306048305324988399,1287211731688925273599216377685689891085294655686055920,128626952999588363778523494159233509417262179031025,66690577303360200516638482261790904947753847081882024176359411,5716005690453829319751669583890992020991286682318590011152874231764980,130276040052649486646787294716754238863030926033966109917351750566393178855413,2608810269265688781118967317738473670410922052903983815810412767734632664231155702,1434208612859531167074993327302208778993666859406889258293003780934612725970709372416987076599,194385427414638031679541371719454257294722452232184,35957838158070603951602345933139628634022860435648894715664377,233962301555048275485535035486210889722,1921986594145951935965295767297415696193535]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 74886752610733083150387236740779303560378120088304752537667903324397917390834360469435449053462492690736836845468299048132041991922706465140778950837002812255903467947093522028672495318879822733862475309121363036918132428700212750034375756539327822526940870031933102920017278774347147302892454947648216338344488024331748000828800360439833345341067637038040984895345484100268322964245423965913065348723048197811087292544502983418537419883157137563647196603106691133386715655862390559145409035588969908554540935079499495705277489815502126741609672849597135304144543471927854198407264093413625261671339699359288179528313593054286422418757749907875629783050325114654165054148415510153886397385609004314809965933751990481879522453889578607960761257912998812460860566269836978156805468558548214433836202262105256443946981507714463941843674476912179361253561086283896162830376188729728542089899916990342042461258186429595869848590608872359963878675785625097056734516288045358599745028450990212712545256162473220879328201887428479273650769200356451293979344442026751776174878937094422554975080386121986246079430322831188814373928214549527271983689079739060623957531454849622197387027271518399170128911333915358289086142423136599080826998841325329991085696823251417699943010875524482446307862352677477230705384423007676862278989115380244001026767198896802142803004999391073666599589184673054771833071788637448080127789600942448998031288999373448038745826667644686443358644208839192853878197968001196109041783502264484482996355739947734498994548308018489837375740458662268550819839574294182802538921976040063002780166569724317088726942542011415791089755500594479210111185404825218757705254066793984833000021769610413619586851488503387623790723162787826757112764021738494757187712128792880431244672015185556611694205073431042055988553017500048476848804938532201616448351187106394519110611776758290398755880888315851026345517392931175557655851018005483657442890835958304295764144693673377902521827707271673506147099557603729106556498717077034077924330495431630683321190661541788548765318089236483057799078716593776474936788784801706021271432144171411679996613520426786315117164829865491176965664102554026868242227343254819750820162617466457033421681239710815189246500518768715223244089977437997502712392345276239723984542870476331589223691570651408456191756563699469354288800875322236363205376918032151400012336402263060530356087973455551049448970276353980406754899950125600786793535840694234373992304742364378578614592308007055074375235687061296745414018400823984109513090575920253047380449836170392926039511783627697267461691457100536361838599603471976073358481544065313427933850707204992031357027803078296989451317018731354325574292319416056572136134111762505112650523057231244925115908622876167131395857368554709871059469758172855469694308384955148523974362969408609975985315472559813126801310352573610852161358680231724245119472761778421587418508041513009078104032276280803857333931066913999066266865903516207352273211468972725448664686966278149401590511535291781163784710216087817160945032601872146746284435972515293802828112187267640004237152895551133480403476937208909073084870415961885272883635085083146405246756566889763578986164056685771485427337503527902804327070067394512698014724485014485932767406186011616122663239962898365463865685572269899740240782249524517373654777981819757416551700754855135146513748534372455020964893594467418408869951801134016501150461512972036839934366107194587047362709284251392777622770956042471276988413107326003001018367364630576900352462185463244463303319905523273363579099362558949246374074384032779452882942598489918966849262974252375536739118888000876223155940195212555169090195872359582276038820588)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4991683760158784831758849021956,3288119874385482509203531798533,8656052683305351138320022340064064946265499619441109997578,233962301564951795799655930492403619851,1365044001697329082816079323645555614450884232020924428,281816538674301853677060103835632277517,1287211731689061386546633809990270787535718814485583886,1056647056067547746376955852058601678010925245440038927,301058688539916263495833616,310730685897046813864630290,334985658515640697337880434767216777235,253903155390880393487528398829653039125,112692219557851686024660994286396595935455516278207337626605590,30506011840787271275027462660724759,2700646372324583594189549212687568633600025,281815159004974888111431009471082797083,1916619179612401810617931395933926134159389,233962301564954213651295157563810945054,4536115777825301100790985234463,206045106109543777319895989802288388129,17282514667380675093099473704458277,127616192257893156857714943435504916520,232141652104034844913178665,296218262516648319196862506,1922010520655514317940745961476522332231727,348265605361961126402360251552511629362,233962301555048275485426942496471554100,27098388731364037204315770993219637,43794285031603054864314666610501721280823246364742031155140662,5070913132336810586925625677879,310730981117009587255384120,301058689080348218780293177,296220624078216311974402106,296220623699889754019469371,296222689735226009489250364,15577920648114447679479786546403389,15577920648114447679475388499892286,267204928667939315017324607,267204928289487399851923520,267200943162263530756905025,310730980684664023027816514,337644682533547066676301212077137074243,310730980162239869183072324,303472702877926287709575237,303475064547706016138008647,303476244652788439943485512,15577920648114447679479787621980233,15577762182116979522171844751005770,15577920638442008050847031838906443,159314874766326806001862073777240338452116034689102,2896611123423286101414937422181252855830607,343621014930105834648010499690402486352,356248680890062535440596666763065759825,353590224898492703694789052642505070674,351596382904815329885433342052084553811,2983762630992663256271987810177448757172308,356913294392691922606050689109035423829,351596382409552259114435460867914045526,354254838401122090860243074988474734680,343621014434842763877012618506231978073,346279470426412595622820232626792667226,299020659011981825546331,127615705311668973951863841690784897116,8141604124503294497733272947439158465394235192693024430173,2744207168237486078081227331230876355795038,6155076824353397887471304474659521892747512916005051766879,2896650340922647679339621075617169611495520,6155076824353397887471304474659521892747512916005051766881,334985658654310537018713534160428865635,2765985239720465762285292811821830568417380,303468718291134373899016293,15577920644487670220635899022284903,574718714466359465888078697083600104868980066109986920,127614325949359601052468195859638687849,15577920648114300105522798823479402,2896611122368521564190244277074461902051435,2896611122936488448169747649125036369975404,2896611122936438939031542523095341973182573,70157386708290399242112863257344384792876367845486,574718715135414496261975778239201437981683192579594351,2902055636912456039011993800460025372711024,303475064061167722532182132,2744207168237486078079899021474211471300725,20874826111759028752831737585915089826044975222,1559504094915288120381116894698105786006594999413741687,2548175942594497324028653079803494550640760,2896611122936468641129414230991999241099385,574718714466359457247772205927988504141330437491497082,7185141746371373060428551424122862270830460507361807133307738400069755,70155290247667659529111350364077145860488392972412,1422983468588194058851487002041616458231401135030320348216878268240151020319119485,21203378114823185985195763118093490761840507873525511443277137211132319870,315962388163380734376436290538080294901582597307565824902690871424,2700651024622568840186178502345658818631809,127615705301769080857869607343027918978,70155557856614029580635835543713903553973504284804,1592428805719204153171602186059306706268441290311014534,2896611122936468641129414230945816799942791,315972832843829630697705685395615208589534393189179175597368252554,58750253249662755584925128521846592655951129432298258284002569297315600523,2858499493946575915688681850708759041644684,15578088998287350862564418119800973,100625282621472132080807480518174295822372646723974497312495548433504608922371706321616869143099840655,2588391848774008862562489828368794886488150441654773559269032386992272,2858499497841293831123644567062983933499537,141579577377085086508440057587890657426,127614325949353555390262382590798436499,38875111319332705146619869568518607555712403926504927113471466513547499668,3298104387858676299240485001365,574727485349685641998288275092288814255006710187006102,23238421895481291421183783277277904724855724183,2373951370000701136611443180919648373315737,127615705400823629322535008833730156703,538812179050728020780813718901583553782514171460556962,1219686991570862150468904776200124986562724,36997412993724048609442018233653416,1897362868589593922630913904747553978667549932574155344195554526833044791365998770,23594858167529844208449983543747379276386769076,233962301564954213651421260540050708666,127617571055642630640154606049662605499,127617571055642630639884383474950609084,1045462421086218645688891640611600452556989,127617571055642630640154606050199607486,1045443142087973002353888005928890304567487,1045443143467157048361720602643088210663616,1045443141844524665988329836573904498596033,7405593202874837737726073169408100544481310025684118608066,389035874437375349621015308107505457180646232647476268610833660940032758126787,1045443142006823556898800332134279281055940,1045443142006783942817395625979906141460677,127617571382474519408567450404439464134,1045443142087913581232002307675695146571975,127617571045754828722980073016198961352,127617571045739110325871563850469611721,127617571224020612231732032278066600138,1045462420842829744954985624262349691295947,1045443142006783942817395626012892832471244,127617570986317988440173310655848650957,1045443142006694791791458582691280161249486,47410067309597378975998973019945962916945302011179003816450255,2608766843698530657988914819452500410870437064210643914281517181806823848198379728,6228139354794047167773485531659103206342839577892870533642336826824913,315965801852278044798653129324884207982263536985740522195217651922,1045443143467176866285042782543779520256211,1045443142087824430204146532758835744053460,7405593202874837737737372986576107243532012955716894857429,127617571382498697924959727594770700502,46825518550369552804336140593658529523204894509057018542150568794695080151,1045443143467157048361720602658481373649112,1045443141844524665988329836540918344456409,1434184739401514605090440798034835824769823130869244135661391375941878613747961047793170225370,127617571055642630640028505260633233627,220002810826845587696958561900159932636,15577920648114004957622017517164766,2297891170954205177217217206495,8564428153538303234638054953124020242597779681,281815889340080464324028177186423052514,307070978079091239185735739707865700579,574738445809019001941684916819150368152338925896177893,1045443142087824430206065264369474564430054,19148773672450738274151611945195751,86238409975851111227470726494824667353497387407593,2482865655223315409013978719951793667709162,303084186705931982693533090888628050156,307071221596769170576294593912572483821,233962301564954213651187057964654041326,29857420399141067405472844320512240,3308064748202521438640576895217,20771574425557479785592270289377524,2308641085631711959565514778303033161029878,20365926277005775883147629192812791,253903155390880391863980711172357200120,1366739493994257210059646530364841868138746,25742838225302346305547311499424060086898607040377496264067784665551726813631746709761,3356916557091545285032135404372611037057443694762155537614881139464455,233964979793759845842855070124351199500,15700944332682349036735242934979056769063229798,506646049547081826529355776292918577781310483241653278895092970596095568910727,124843250517356637803403183984960673637644382759867867081981975986088839184940587362130324,1219699619236940940949659747878494880176558,5715921765101679860089598570624418171796315050562748054220396527393233,522115065229805999294074497111564292073081190815456843324614802766718014417860404935067934179351299420469107739433471]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1311265779735281308904213064869353797359487157320336092237270448493338280691474266628040699420638246821962740210729759205807922950969763503172980096306079078938286318368648859740291791401982456412171196798876850697773320669934992961164192436227014754982315106330227334593532312700403339559309250876559628505047016129582374284683018739994490806070095451665545960487259572868851315698142732303973386644974230960850867027740738387247540446147376430021958147697869655865737191172009729429330942896530702894958077877177739826437589786809381922673808917983831816932691803613715789162056069996123946647367829163770907435812169274762976394713367184589263697688307939546041174695421781669338773090098992017660125757154770601357839866078229644942174073910428446171777069558579507645655202036374441506114951062542089372954450501974896394880788507794301653373446711660537598559856342234669489360321171001636637359383498062353730848954787248864035875011158703766563810420640953860625099268450787699431895609338028628210632003110376235127550685464965187357777689677983523645158498940697818795927067156300091378936946701992523730439616171925220090791526841841173651730126773562497667055533904248821744062844429867988679053295446683847988563801055229476029347652912438275102923599414672033873591484058389567703298878380084057419102052466256439832145826506228410862677669265565000118084328296589160212870218603786065272171328878011623435382849261440595473791422349593042788355398543091679270383561330924030059268869584684398661192714271688440199256718157284727520044576140563733784794630445651443411343017080537133870224227319311298125885507176580498898084561990601744306394505410857626723785936685141374936246651807789983707654723422651548924008700866471149894689173955808996161491713669756916372151433995491783202353412563477063126139131276846111102595147089574140509892904837989243820725449351465809258176914479149691487194140044023769787640125520483207909081513081193914680287793811903987796432321430763141434163705820881568713645099219126987829899212205716097939493213731634384237744503192494344165971259210666428809754845616875721491025872386870606135102528901604997572217282821215633759061657314241844974027670578471931876475368611019128424155731217209915787975104878548527270492538690680844914467648894255586266396064459389035971931164676099263026067657691388262328535099584437370673153719461049868865330165150442722298461946616784402779131090714698934136419495514151171230187107647385975702294058085315603630670466082259613383600765412897124871652027587668446739862195456890398353250033672422522439921981604201384004512306794878809340562139808905236465460461188773517034040922034052247840143490124548599752936489379922360531520763456939641313050504879145819876465304348642052439350088786409771241228388342407084950695338910598583670227476763482251508240737949681092434885730506513892102451930223098171998651396399117491082170276634093205472833277512278320278276482577167986730734750608628788154975734090792299447890875509253817900666435993986422631289228987413755005459549448928877223408876985776741487374583087525490150410982913401998205640149743271242314132103292646994356197950458366649399084549823984793847724500190590673961235783300058399934751499257967426596415745809398204323756800062010564403403550364776112218607707043000880659729894924906236773288926877974892537995977906923467310438032531603870151785677315333478005471650199561285804052008105374746117484729383934344369987750224702490474347380633492938576881747430906615073095021967982996405526894682332862421550723634319406633656290611085690678443755175641834094781754820756397743539688)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [233962301555014424234258105368425568907,15421794641441647536488977266787723697539294998771395646893791883116987872358533536643,6228144291307719131392344041046318559458999194205045138253053841120135,2655870704080231492002749261337355555604832795708409321069267199826825,19554600181095743986198998014761866,20771574470294229428147611953535883,160191284643892027970848178805911067532,20771574432811034739317638449601421,160191122384615200085938595335224957838,19554540724909105966501010635496335,170160738001194140837617767146292517776,160191041254976784150803091438895635345,3644641772358009209633389452180,568963797081644046603721138706632546783418878208031920980645882998812195506257672023341381815993387555733,1434184739401596123626552430008357604240917091359275420028941926576784430626779809622888913820,14352890424468401878969496912893426664890984333572356499696816341944278880317599630910243835485085,127617571679583755614571570476590832542,19554540706772709878849844287642527,26349240444060796006734761145047086690015473919560091073623233703997746329375987571616,28559851264043388645290593988680610,291381968942152931512163235,6008083002593415429243155130594532087188770471789964827557,29856964829951874696118778789927847,949720403752561996097263573612288165606365958314834325424236967817487314154049860387145200741212394625969,383594647964627376573170706595176352519888474280641018436294406346234994826165,70157163771645064181573782694730475370731189377974,264784715466915551610149815,271179956122053063818973190203661622200,356521122745,2765985239314659080034503732020733313194939,233962301564917944548577176365174397885,19148773677294116515041899330935742,87787281343,315965802269170711999625871055042237393396556376974969794528910275,1045462420843394250450374211822861058350020,16772077008469367557939073700137227938171493318,69453588510942876236164370326389310037135970827351075310563628389849202555021561815172020349180156871,232138699976385526247726024,1499433556518247930328897202167506799582620920256794416691689631178194859344365779731141991374,1287211732179710479923003828034530023187665664093723599,38873817067462770621671503938816806140919881404311156745540271436476980179,579265014342408934558458901295951126065330571049526138426613832664,750417173711827043085635152350397351189415951134354000057911942106,38873817067465784096517834363656750365171288184792529944708328136468863963,1400963327393409186128874942944220377432424925767539677,1547507725215742118025555009304405632958984061685406687,291385510717215193788586977,742390593072343414032980463334308299319674837818153965,187014908108181039338493442385759183806667973387802144252252528381366620298548523242200063]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2533012887994380112283845273758175364825001350779999247753815807982346360966295338348393325627357978871115871246471316317678230516594364140990539044329193523868552472626374535903462755971919774596387410638264502520876108470976624623928270840040098136163716692340421962754677769025448897072897237352593041708525415779387388960268661455267347914349786154777853270135615685262187451561328078238508550059758554350335960241557807615266759370576511745140921718531638010731451836533408152467568621766396064873738837981174202133613576230169628686196070795598966735100538893326411275558648770514080215085768614198148068322015921850290836923085378763453864859414224403937811325028756948136554087882272349333643646083515255796059262770924249215316352852874707122067973366528966758161245472100384293462726754704842843327375749462048721940796193440071266323682324449531599040975820084916403040606477639977619192163019530668799276697401289026599738789762253938338623109143721163864703787072387149930120395078653820754720033408686548317361757845376833231633255424717621527144849260258269773181093486675712549638822002290772560132034589775917764337913594040351447461305365508563191265057634927476271182864126985655663577576526430922619875885067348819264410914101825006597736742515968881395144613838462371801744815623876559557642343259111145517335637934638880890964796668804767505807532699883728325364552910638243642477745371893473394763335132069341978224400629328129829952241697877719488822819865939794569821666470283270860155938790300127314982406930837659568185335099871113357906230924328610778016031961506180789919933365189535118949514654333728501339836041789955446934686079521983513363143330503007601330326401647439428362713766995829422095996549676125334588623002823998211207659075904454869144836928669274602272015753580580041164043667223955726716509047107296775949401935687039873889393200023680036030148044836435911809607013740656231975767412189535650504321598348920556381687872284825318186920935557250201999654830286151349204967409354064277442493833983692484101537004110259165473357375481076084351533479142988033931144145362972169795332985615946787990895617402921357415340238847032951258072375870600615485601450036645143015905145731542877962290033417719268154257633919865988475827885175795705984165538906668844906347899095631364775635819353334024318669129392730632872950181007585829518942452970453370759007236769825496200075332976363576151115205675003237185052805870418267222461957619338893557670785469130616918729751832413726401757956075351707662393094078969454007150673601949088117306055695624010931750680540110247312708295801398625708464489179832662990543122524484673025598474714732243221020360110897488351190889143458332980332809531609408130674573167973084618915515834289297222545768217946069675681810557649438241934312933396462607740133907448253787109637948307827774460511286449123846780355697717883699251537123861926865967646477211633318653900135245970686769)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [168827534078626006464205322455644609586,3142353079578720766383585817287765793480386913690981853284864657999548330519305274,4745338997493381859699027800180678830441236293151649204726196022287656,474111384990,6155190601164376926223397519812150539599341270032510360994,19960089889033437212155476648664488,1045443142087824430204146712913817028894126,126335341643391761837936263195770361691679966897160331871977556594850130727971724510469551,86378756196693043990584515247925907552228664217540986595974576,21204106025156680773799308467914837203351742971102587223476578085282880946,70158501810911127297410892601015142475539205594549,213874733812636165007494344009361068381234770023410862840457884365617084473842432130424247,19447616549285652096804522878309353310138277306,15421794634203095927482454003389930735592258268686044491883789156254633184381695532475,232138700120500714323582396,1094475710319525046759872543038331777752511,244596126165115664689885178812637289921,18912295190102971207304660846245098606092885443,15578089038187363272184987285757380,22554891214652225171886366141816261,1312262409839418228151105747196723535814086,1677039124679028469811878833404427866086855,289788985595779040968123038614819577288,26936753379943024444913925890678217,204716690024226550321908711221851987402,204716690024226550321908724415991520715,289791500614588029876609564280413101516,204716690024226550321908722216968265165,1677039124678463900236928696505000952733134,3307929332865723845060753661391,2373971973034705140748447482815547906334160,30994037522091017821628407082884561,28559851264042208053658880926195154,3307929332865723851657823100372,19447616548623877685774177747131945221422194133,4708365113719061300897622881164270313033681582601986481622,315965801852278044798653129324884208011977725148788375843512622551,171016031175953269709972969595536887968824969272792,1860292210599226612128049570121567924119884164275110572059172601627807735804337625,175071379321473950816704198978861795015847184601072725992926513785931338177638308776091098,66172011557097760844920656977255704152737503872889132367666032466944075446402177958731772273881095645,592774340062,1312262409839319188111816916421062482468319,24738649577349059277513476000986032345697208924712704025915667194811882976,13600105239003771187337081073654646079509548151403757458380155187987743325037411802593,1499433556519033492815606005760644314026424984991170425899260467790135874187524710917455584738,142242973400309470943661531412603575784,1034939117892725411596363340701560905451966738724342170869944957582339045740157339994444373489,67097265070496221268396886166529631770743065436870404401634802,301054556090855607991541235,262368634715282295048117748,232138699832265940125359605,301056917274132227186236918,291381968942152930438422008,252693831903644944221347322,259948421892646675131932156,281708053213840449195744765,303082807254472791897596015572280155646,307070978079091238595439929349160050175]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 82135841097684421719576680139442146571035269075999368079770395300581560692309877730225403165697992755641152473482535613206335126061693817555309287913233240712813657950948521300878143697560970402390153742549213079323370447746209109858794772033995356896766890742368983993835121816576259831425695464102130103586484279670515299664865773543711341450388121297662974004484080507983056680854969848477254294809863168676879981360820593078329404331226424531790474180953227073442059023565642608479252343033824840433127824182780560276712450141169958982835291768720644045220544307918335982585677441928105042501364469172381585429188824298148012744189829920902927370967943836675707242138748521409534700909906780006999979631502634942963042001027937410351660362578645668490701149793432407908576936550253328806050496129330838655098927261090323578694817411072901395986963366866623045911942361500596117857525832226343494423861595574726155992040300686868091486943826147248891228021195876055372390358344205722225277484006384666428404673628958512965307517544359828031463866915999660265923798833965366664062719873461023788320764843127221021528357097872803987410031514739664487111486574917323668521443720060352871432572938106660363373629774020786453875986396283564431712447885449474132682301849808299699959670137985626898885013369210735569411030073792337430600574042911658333030077159105962264307261452263260448679132060260511071881082202664528771163145570951413885557564289633443286717352290302480203594797858294076001878495242693487891737987740822683224407943762190725325202485031708510897004100072121187448839032608778028431677034041999670143034192707365982675029120943822606040246540907904904364056280867509583588299023681425765370233309201465595929556954605043886816021401526755296167890664403038402068414447848329297425478692222778640988078264011095052084621284222883234738980128031846136309668519510263052196969146977446865153389746592606454739064679748760656901985262705792527832399383910370538949945402214284579683359733527642242834370540858003490589662380484067664715063496339550171794404372698638132988349668243901894548169468844261684420368210484076707812542457565753957090650109687575172360664458712279406874098362015802979293189405224236023903383553017710688160483023811989568445791099446140209217284787350921081621228245902523175107702062796113288251850021399076515561572085331363277183160553108052156678743288174383171589051543227290635998910181342762092935554980085594653873122602581007324969069747329346669851003510046790804999585615308525309641880388548952370632240962397206910154434136228983409555247089538872260609562299134974266227752619817668721537207051745637386650076468754975688803731880270919019578079905364668260387098576005942978351978979638863720827516074489230501570481365513588074419706176535110243315776752936446851697803770427976525491049008173114551661336707145364707579997239016910630627285672071021022346345602742484379665214665558758177137313343399494447708285851862938661239064677926455327624192177007836580454797444681607555360564327555198355639603994925508884798196632279693)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [288966183536669001424838144,269620418745517005357456897,245441312057414063157681666,284127528580749618405449219,301054556469243738597629445,291386396160943927597211142,259948421892772019457498631,281711743103208092669582856,281709086736032681475186185,281713809012392981038112266,281713513864487801685286411,36672854840491326939714692990672397,257530275105633183708749326,269622780343197358037671440,291386396863542852862352913,307069679866220066933652590729095028242,160191284643873891722316465830730145299,83315719020550332372419487709108740962803154689556,303082807254470373454652042095345278489,84046469850106148800987145872167773717509594684954,303083537411307745503331138692603452956,1312256427583171410258633367822889729138205,2744202515696230780846984979434205152812574,156202140085343193197225174747322523167,307070978079079148450899206855855185440,18198578780964013773176221139228501685262097953,154929522148317561732564778225334388658472612011554,156866754083235651133550973088776068643,257530275105507839383182884,20874826111759028663646858478809210663747984933,303082807224774320508090940445801061926,291381968942148532391910951,303082807254472791306291266955648179752,2482854356785232384101560775286245264727596,154208866078382230209583328582810213933,303083537391500704874765049896170954286,2548175941864221605719532372542560325508656,154929522148317561894863672759926011916120742960689,2482854356785192742212647257655256394243635,18912295184120065943186492148852337786966253108,46606769944933239791655629896103349446686560891965285573336629,146230982847155077789276051891421617718,10397144241667477861778523943497107433827662691012843937335,3262538640996700573072817827885362665530246082777724788533074977627705,262368339567377115695291962,307071221596769171462639029376105061947,303081428020901920229749444034504433213,170160738001176004146346291942387621438,1366734840804053956536848591323131523079743,20964039983582978236696008138491030028507160128,2482865656764847852646436706561106517171778,154930280373653647322052592519067161203495981555267,154929522148316897118566870048705950618149025226308,86383317041111095860992611510738333828899888095807879987338821,141578360155147427233428803302402825800,2482854356947452019041860621046834404531786,20771574414674343431699299590741582,568963797081644042126658521713781227824217873017660008944137868315734137215089951944522680389497998384719,24738447346478643491353888468277594543159361804828547248448937008316915281,4745338997493112128504269806117629483463986755940728483276937656278610,750417173711827043085635152344414526737977606329988904632229240404,18912295184120552721016978164494109331441327701,1045449128238680159518307899295478302940758,213874733812636165007332581036742087311921065737905319745118597096144544102455006192737879,5345982059521857283241536451467354959781577692011795848792,233962301555043439782256559363097140825,233962301555043439782004355584941137498,15578148468979770443927650657148512,1053672537001172248988913083603671600055185937969585761,303082807254472791306291258158749851234,11206301877744728086817814082660155438204361175840519888485,270827720116710867017408102,165505762341692493243746606509438541416,5419484974800689570069462543217580436669033360617226903148,11230878688408931609036694902420962784629266744284901547630,69453588510942876236164370325726715391692894352529568615961055904374742928335669595363167642874650223,160191284643893236896667793447970676336,140913745642219922207949406258995175027,94016959348273628664357460661906636557543705459669671359061620,173699398854172511322591812333530873602773923600235232351118097620406068420215,85175122058656304367187370110038142071044774922606195346939514,168827533613153294595885497005356064379,18418250380649432011517205115313790,15578148459308954308956952320286335,127619924280691027370098519374015405696,23413311959031984179000620122459691248990731486105719163545811007473557121,70711061321094839172499390343681012415794896376210034692202115,748159508230828416878819349770411567050976486637603542804078492982589761873008127422771092624621049061153,1285060426521771567190122460118321450721060,233962301564954213651187066761820807017,568963797782527026419562270533972211274552411122556309822166958297242738256157774677395546738775415693250,302166186501365860591753861615474002134044865841966769861239805787056050905029,433098739427042422081572993167780342707152656148483052879623170733880714942068349512734781858342004289620335512835698443267629258857534512545228506939708056584499339224,490111017404518482127630180547457834404114455503390477657978915328894625102135547091036300906343714316981527429092936715167696119220614013002855772236014984843466641457432845734640111278874031367514374928479112150233204681451863627654542729215]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 161579571260710688699251177498430794361573112836535135776239547014821368134936011911900688578833273873986971176936927626230078470602387074216411947755946604220029538804451423457082111870818670972653170997697173091488185390089565793652659769905675117862829507987070970919080848003312413798448020673328636877316611342757098681206191124710720933724628353742712434202332914837746209577501420398350805625891417570205748174275390941792258285627988038827540292954820611771165064481204834049319066943823396639129432192015169494052379426690865243441297086904753048800897895942404362664443052758739727439658282680679453882899374475476063470991847565208593728690569177539127037796632068695786489758838650515794152374264096017014280044950289137793119264747638265659037362247952489034098471114204893599424343756118415555436941264258186697184204367760171904619772554402334261519183851027576720722841059277315855542302701539278638315833184552863863652351376377314490163298068791323311069471835603762533795399140938818500535269622931559759881447118119662147905620496034521828961992704908819629951724380160334706263639173322745361441443687594275460192513501419969629955329702495473197598963601812650067732795289567966748789321021471902511445673498011942866944542044604217766069619164777345374675040933524073368168816752237551899289399953225531052692445538612839019057288271233202818560351271863640801303872984652440278588000694953710031466072673890371097152683615505648608741562791952551676530832252587007893534910795276328581226729003738386286970681288570257357410241279391163533747686351385411837531815075804771397636951973581959669108509668859659442186623014748622547654621263404294594254687386145959000415279686162610630414721951151425206392513514213681553953876316133079860831112101084213890889196717836095652472746648882115413412709496754395754848742460474953757105966448494781278624629159421803051268048237281908861015916025044498047956921211589402406937908961384653894842421077326715285561519476742338170328953768934272160999378844064321435234844005978309178453111405490039496606830703511974580190797989886761083463437502361828350518597070558863560973447508578016482924994752894740550229185756407834321634795543052979767359729999747587545862323014191057951929162567871403601450943478188388527816862867762799261469963049367238519750982716354668640325522637324825929889457400127650610615722089574891459589644114758614540493437516612582186218788354463567649565860574647301318775207230697339307630218969134698932684314582983318289806312677201067641849360763513609456900956251839659745279949938200530543159453388022915628941858035158823322053978764674696531623947096667354491811174676542913958420150857914993890990688109370713627843742242309535166674688220916802689497920184682735675895600882400226635563668781445362755869125555146661497165303055871924934040513140914035289186668108305077329839283738247322638448402955421570691496452423017035462306490283711460436802727536807403349489272381594136281508638219669323424927847395651595562845783010194880367927928205756418772501508715080515672931693119670979019009781289002200451128256062233287641954889223701405049671776365299037654985082141278638)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2515512824190048000970805137665877405081757,506870847431563412106786617590649598837095471286500506502460678303,782293435651483919311846594358401191665369309905664634246346947581079667719248449926210887842,127615705311688316764977675767245086897,34401264517302033945717974477578419,1045462421086505858661142364686410251182322,233962301555048279027363934235290804468,126335341539639332470380523207816106813366123776517993430783659580134020694743351570833653,27499685172999319549075521256819673098511298944335220413004178491058692347,94017057416015622846597486194561088197500120796451864827666684,15578604088949898415480650702922039,69453588510942876236231070189176216364217635493687400989595901068963212893505176373857277818345464274,2482854355081242535185977863415530732397011,69453588531314729912028167716701267667500534969711935941930160734683494305052379494190385905207976416,69453588510942876236231070189176216364217635493687400989863591679113641396434836203034841780787978721,1408686130622419113027757639853032788884220477708361347669559005639793674280287475026326476420048758178149144381299155037831647306239]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 17092797078305057210533123176281532941636463685154302931641210741402629514838184745556598808693557789631580645731426522712569783732227404667091239050160760312479418858327862056711218310129396247185357923509122855112854620599990005649339883579752530795271123634300780799177589320788060557326777729146423165331247152026882172181218570513768019728791862984227079580346039546428774228248820391090340952857731108539363454364253871661097037083173176818450439337865878351289423601224430075554643942422674750087596252173574696880846936846192440841041600807839630196474847755476557564136140873860220723588494840880536043645297326381713156430412454797610929782309285031949016870931344314194848180094584401794638971120435899151862592609470252699577599667518142943234313716117648275073990234301549434913900318363565279092710166770745990469435676832525401363380908917498092041138657723491421114992908825570386132617421493845806367470109171204019570238165844004705625569585247521608986445990770749378166984329874644548012404716397001508201302815958308672675418281440833376935623611709204301552547085845345006511056363023162346240158448549858820628015138450787189155421798342979024739641443828824438807350751107342536029615242725604011872588423292709782285994543200597623635418163579806064432109273949695826890604359813788794540064080226748082618774933228860644715233204569214299847072897883225425200163499647039831514991925235842413421706678117874253089963518154618628435820175628183610272143053483889997784388965231530674224642940060982033167474752197264479505626838904809112442895426593441382933390722116538168382079029937883583511459150205017487455647632972088149827029249555039849326859326549318015202854231781945255102474626797488643221780680024529496727217706515654866867415466794578301010415471082028538830927750050502202522969278475285162207462773799850186264235732700419043653011904010318896362846994157629217005031045094543054885993746086975954371508174561756312749628354729832625328494648893824324989080772884711786923925056944930810444045102909403722103235781723430401117711786399902095104157306728826046537494826312770445436197265754391345389842346177973062522828432514272776460907132010484134095186046006976216061842008955653185130123504777378683145636682504160962464155043795666691136395993867552136363100710300115909712777388997748309859181264106923771834896541334805793158860093863853688274442887713337713224699216157117524134792120190200183188703428522897489553414241201765199879295856991837478713533672134733995643320969339070999095108193216191508611523651077797608776580914324942933769527004450850337875838032114833762167922163107991427763064479653643293138866233402756291002158516055277312669561924330959909647558369472784911831415788913888905870722224)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [154206026075505757196727593349861614123,3060316000312774799066394535225240304978680799290354954747410407400160,21987142289126816516913354548290309,50021439666327118765517045913796610394728895665269445055226815,126335341539639332470380523207816106813366123776517984787962060501986784413265051831608299,127620736111928142815987862678451528685,127612784337651527384057209231939642353,127620736032695139727207568027925357554,61249428959923638269011648914799187113247125789484475087120791382906349992389423580209794312258561014,745380460046913115322737298795633361975793386213352442,10348591241187788976277780927380332439357629436,69453588510942876236238482692580699422906992081866414449143157429908176723671929595576891442647376895]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5273986464596906667487892941877291458495170206509863860446850924141977868415296648240105044793252662404074229573689234844551370019810346352121265382848480916465318622746891945526120940338213313339541155530137231754838898878820853861029622292258927213758728818678041760039953290932956743467721783183392715455768917610224807410855445034222265822860591279862898232496344253068494052835432276820515178111836263633472406831997785886687372141338676542922392007312922356960960869855293256817754784792990614522434316382898078406002594290452082091621007966041060149879596678233763110746701364432003493425421144567348244800436006130694505887921834184957508479264893935590462922976339947906187281101135620664652764502344823194393787439179267009405284037384076682168592480628618321305789005333766477001523863106218798906908831329982122385174973527881252379894778857909064031478209284123515209716963774518090544072758373642592555302954349398633439261502336497201858749081012187291201893471766562548628893148194314738263938244849728572490132341979341717771713610804419037163136100647822340734833679235426435142164862554058004503980757872011705762491071707730916770660226220673140709883527884021329622032774550687245393491043523534453104764690521892551540028735819263216836788715855632460758619971095738466755888187322301809177105854553899890257649261482847410732122209759503709501651941777362131017599016712729947923274668522187710295136378922180575409727854857606227071628329503025057003949914960625872211710897235591171504286847559706745225507623120303096722640441089295009583518315000462901713149261897060057550745283008635745103696645342070796656828369725521956756342618964960202232415626918325848119358087482093432794786352151502573206536199507384141611984996471907454119722290426300021284422730140762421688725859322423143528170676524093844259896532436194880055664192177830546414259026919914303244306792741408496605709910045340264196862929666020364738612826424756105715023983958504976346244117976300997082600240197700025460063991931837226543665780155080775225901466093173519681257759945406652496110113692363676652988336291849852200545065864898914888560284758021067106851217569192760749952893423963555426959444022730530556705070446752991000685792236328153727173495177151068723926517250620806918969358420742433700883134806662332490391122317081965174280117202019026564100708559926665546006175078729078546734286058742885818342371666405208768569732999917594184294910952379147133338075781763972053776086197699948906311689136659183077227946606202113123818063638617605108444808586747932692298571727059527453255706529582022831481229427961959294744280076844672823350510500221878517322087383396297011705401023930495573254840042969527111262289919326498797810314661471821384173742570266677458623904391385013385184671766122332407087045303107387945781411734379227154249)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [249910441880928205523233778307801555968,70351841644121760884745468229122746203364624450719517246687488353103070231817580851306288120102476802812638143492,4961039955961491429560280190091055722465873175850140741970234664592397,15421794621538004451950747461891614601240981906313230564936762873625133527985163445262,8036988114226926354115863450983802203007562754088132330813823128898876691291191565903406189402136055885440015,8036988114226926354115863451028267270452529047406805438700260134870974505270641460585095384336551697392444432,69453588510942876236164370325726715391692894352523577553812891891851216209123870066496070246352397329,69453588531314729912183815807002531796357141555538051301513815325872451150716807706927071850458620947,8478221256264005116214375279412485923231667209434729552354890610532271262681253812233609293177876,707614770763309416370868365244567595939322422656973266608544031769,1727556712906311610436574315345417899769207643084402053439236206907225750470900035122947662882,312388295710432649036156140141184492582,15421794641440101504814716217363117298635252509510101621503184745229116956635144758311,618775200986283502188934162331932762246197630643887277376794633272,5715824667073891524010183846770065364655065628791195385169641342543030,312791155722771952282320479913358390925352181646211153720659410190989680907507591503130635592808391090810260738385152,61329749790774402015164539088918493679688275260689339988769315028137533373542586755675435189144617811599002707431,312791155594304672539198893283257446327041205256416303213592884008696450102825725279584521980569950413528305691108857,94416241851499905956637172035123132960721084047511118594713083,33269953900311499237589945268141854602899117052110102228536189408619398269300501390847]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 717928434286298595456523733282152934804714774193951508701768241768074276281462541948699486507189511972268818024084822312993039477018948841191744637026362640295336606025408474341851127169142639066471979224172274995307234297534726438816188471553922132162892038306436841556049780240593740322097909452225140359660048898371130516351718971838309876729704508295178500540771348293414622710044038435468608969914346274346652770639953927070543905548849208985475276470058611482869096570817943105047967459237173118870048966181684231138301855981256163108589090305773582965499758595184773468102291491744157883829723294122633820248117901860076563729917014686828160344615152906995219072953639437785942677818578561995670492518112886804625510593964019854702497081479114080821416060348793272837925288980432126925792072122627980869129570077751301715578471995233687229790730244155602178454967337800203596046154598947098134060952301312390172778632865463132215756987849836268050841637522462879273496415019638802708178034996047953091085034156823456281489383741050604262947695089357667334583488522703061991166851750170835565807329479259519722903267182284913946276764783333428071407616892928794937973072905128268980015928903237873652254827130128278470815894225427073194143598175440481909107790714304457272911267405683175421271740260034248895348593716934401706456531077602768547406174242097738988608868452321525967820728866975172640168879098450961565508245442271845151863166677201396063242788731714147689988161183163050960509872950188313510883269956687606640296834249712328641574965587982693779230289749754600407508937588660509608402677802564834416685896182132834832046715324615285571135698319733850596266080889695042689577876579862268164125081671367974340798796917852484141728264581992120772941503362101017197160997717825721343523562344173260692851351534528406386012447833695578560929263201103749868583890315279467955125058483898653776688779643717920681131181163183083659464252762928034980300298412740450105080295454930548887023438876815661320309100237911549096945408437677854450500985794915109289295509030065636003908792795483370537643503409020492312074007621788455558214783661958495697941326547457038148435349026478238671814353442110397105697791703741175240978185782879721555965163231851453486627163313313180720477882634501819198776919014432802196671367861254002609227254259742366301057288776601859947353374802301252316800727332155025099271043833943760436877520669356697557548605929038187158773200781768590481793865246117929610228722625107614666737125247078304170184569807423381649896567605363354955057833068233518350870512093144536005093163182532510427617256418708539381612489952741823907702088210097673625804212088507607930168943977240420639983143231029622972589186880837137674099938014961142765518358257389801139383267937746820910)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [126335341539639332470259196862983508966304533446352627003789021397762662505791491783370564,1034939119228332536032806270635934445857288974405976857333852335936808357535984638813133711200,69453588510942876236238480882887404600724744036727953727319766458435297430470882391228319007022098314,25742022991090560856251666200117795895756623290596619920019629193535931584024494516109,69453588510942876236238480882887404600724744036727953727319766458435297430470882391336407599249729526,69453588510942876236238480882887404600724744036727953727319799131525508164996526085532919228740511739,38841376061382014683050112795051735743579148908830207811093336817010908984581234056978385883998053992221711219822114108614655]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 228877310534728676104591940288739796287297398043633410207603312984188144486205739429958846037153175319060663789004531985701490635408013346896740666872894284807380446840241872959588112042141442960165099914951566471981877703378508479977144284029044036001868667348868207462773516057896224461243263602049293625522793224079101812127738631263747690096491006878688650821921979567952724489917693408198553665419953038772026894543933399477838586663503400487747956673740294741291340235835614073326094189633330800530045877614727972248875934978848168237098099323775375177776194600056565420372903149534710424584841317060202580521561881123991526236639926109127432092168027785990283987726942440085021905921656547130125875820136065014993701098918597813841593575883044382713120221124434542918975248132535386413574303759843060617071929820636868858564585902674235954669724049004941742007373278069938944643226055983151687844285867504192124648008449948529772455105123421560392887527740640108865552077137737907972415465463627577411834064089453037951508324134803380238933037696762418460877941837843661285514209712669715639963362732950117128501883625831902509996482742660854851286002058502048430008282790149504409263830359776709741529655993704530891726536889529895574712431420792109780004745330948143818430074451185951732279201396780904455629728938347120190941947113871233630713665191513234977561461114030756875902687428935865906906049617005480398229411197383343355410259865654045749245529869750640263221869147535801813366969042491512127590117751474708992111027012899466573721455657487035269408983398905513523359401329578663943136995256909340752818114957173369189808152389691232321175014805580099019151602368134868407336452090063479936000569763865171977395555663494417327010864065089260894211156533417351575365973504413681377780934632511284865219904238358313417507074894698194302330656659854408227092076316192770981007041931254094552163412800798962971900571069988907732834190635621274664130238420414533499047764834067839121008472096063654782110900684771138826755896118142438406288501336281693791247626932018992319922353396323046577668315274896687191291387912575997158342031138003793006340848360530318576584103216617345142254887676964406148275856948037360444204026776717574961637284563529304684135861072322456946435204857077107055748861271494089408930782870109481529056379327874546277706861112143495675620972172361963986838273208996126978628609078135392990747448109314867559808242622034651687712854150028480503624040787261668665739705136864225227373928037474490669779231937241120195611519830213811656394058260284702190575183986970635081897576382126041101944258143281917176854142938984871976513050474528908499810995199525441806886718420510453217663888839581810790940540318396957609063356205400692)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [15421794621538004451935937117063416621863346367962966920070394629116805897879445154089,15421794621538004451935937117063416621863346367962967406848225116756896072613476018534,15421794621538004451935937117063416621863346367976925923396735025556019962526522517932,15421794621538004451935937117063416621863346367971609011413595362064404734285401139665,3487480387065638399736184700859461251712779006726970489468636094270481712579541903095842504462497078632344225534379010713223959528534371258323213558679483043807591032531455]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 184372735765644204382988737998221559634014388594620733151356260477580706689703316814391787888692025056609433490910384832962646623564403381445620363628845758904589439547013930638398423637589692421208228542621645883365600362659636987394759066780600705412733595134048677102771629232285273796292518486192924598856189250262903550956935978819770419125885326431465267199744959293007203024668434227736632201782842633455368907604469122570586780492979265448914197249161291812607934808190383699448677489863811245182718603848679090921909461120828971867220821463817203987638248645066982359281790826295795985183177882833148560500056341259255544556372516361650769870152282835663212228238225141105094674915930968135938007521502561365095016945417351834057750521507539303172011793052000611099085226125026538674332347766243787114362396252345598353517509975233021059106860101459162406793221350608498680639633805124067417959852487168206289579735155147920475331580742570156418164826238815187048035142620512749825613395919487269496407037081808329768921570458422685366441249473008776159880113442242051185865120094917849765279614931386275863444424759022533040234660319957444395896255084337721566858778361063505039911698718435483055752728457902119927752336313671016948416680158894202696101334671047630403847888037763290783347314317283076247753049566269102120112440654163152321360877809475414341601259730092014562508748846021154434119375213361653612588541683227600197675882793788941867576210444734191748566973253298408713963453818828609804118111585840791190418214004351455458522076625879101473848517876655468453888135726700429434701654531965304701695182004848692122079143961378362364305296988769832146623965105746873779306381340399687106074104572085153599648823935020341629865384060309616161786627570378135529808655232660715512561706957623015720716941512032380406737995325061973371511136757321524896164484253146171879285948662688694640561603205728339072558089367995102033272808532428193237722708385909496046491725045803960352850989266930172411827802033624727734179391174325468914540376089893258708915667640395704710269512860762064869028270845368932126479873382969672350864686254129757557658851254891738234897519769512418027117814670479675636552004400011049186855223983059846192574927095335964458132308955024067512104610981390959677454750852609148235869012129928920900878086945761569159882715667384305716062555157073560514589861820234511732567788399354301139604112486585921159443130683859270448275109450897459830456102451849231229619118234865850281859580712743442861226170971643816925484230034447109606846910951519805746918051540131214775272378950666845859620387452343021007866235348896643826599688171334771981929889552344547786856791467930178718574422851088284472923185587686612)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1882543288761963434074211073860280349348553023432979271205502437150582427416111679]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 64 s13 10752 (Replay.Compact.unpack 64 10752 34942384452253407817928738253992325703723715486591178772429070927341516847448029247862532298296272674672963552326147363773767789742031431580068470523207942730640297481243753290423552705835936703341205562410846005983767058579506277799520825391139346315193033480271494244813392000570280187003791265639622358376647057761085507601191009)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699973512212142050631869534921056696571822924812268072610430984 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 10815
  rw [show get s14 10815 = 32566525340634699973512212142050631869534921056696571822924812268072610430984 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699973512212142050631869534921056696571822924812268072610430984)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b96 : f 96 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699973512212142050631869534921056696571822924812268072610430984 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699973512212142050631869534921056696571822924812268072610430984 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=192 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b32,b49,b61,b63,b65,b76,b77,b84,b86,b96,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
    exact eq.mpr (j8.mpr trivial)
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
  have b32 : total t p u 32 = false := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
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
    exact eq.mpr (j7.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b32 b49 b61 b63 b65 b76 b77 b84 b86 b96 b112 b113 b125 b127
