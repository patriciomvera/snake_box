import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4309253) (leaf 12644987756547))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (leaf 13745036271623)))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 18143619719177) (leaf 14844413698051))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)))) (.fork (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 31339638366229))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933971894293) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 693292364427837485998026162184)))) (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 53332286906393) (leaf 4227353))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (leaf 85214097530891)))) (.fork (.fork (.fork (leaf 85218258296859) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 30239321546759))) (.fork (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)) (.fork (leaf 34638307647527) (leaf 4260135))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95110776053773) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071037453)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941189365777) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 32439284441139)))) (.fork (.fork (.fork (leaf 757673105447744465411428859922) (leaf 31339772813363)) (.fork (leaf 4325683) (leaf 64324987412501))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)))) (.fork (.fork (.fork (leaf 4210999) (leaf 4358455)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 67623924949019)) (.fork (leaf 33539064504365) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 35738356211759))) (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 53332689952847)) (.fork (leaf 53331750412305) (leaf 62128917192721))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 831958574674831012416107118608) (.fork (leaf 4227409) (leaf 4309329))) (.fork (.fork (leaf 117105840791573) (leaf 841863304062557166928214392852)) (.fork (leaf 4243797) (leaf 4342101)))) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 53332690018391) (leaf 4260183))) (.fork (.fork (leaf 48934106603545) (leaf 53332287348761)) (.fork (leaf 53332287332377) (leaf 52233044189211))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52232909905947) (.fork (leaf 68725987057749) (leaf 68725987057693))) (.fork (.fork (leaf 70926889394269) (leaf 53332690034775)) (.fork (leaf 53332690001999) (leaf 53332690001951)))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 70925010214945)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 4227425))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 4211043) (leaf 4358499)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 57731273482279)) (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 891386950410734484999266664520) (.fork (leaf 4276585) (leaf 4309353))) (.fork (.fork (leaf 68727060930605) (leaf 4334095)) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4243829)) (.fork (leaf 65428660084791) (leaf 4301323))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002875) (leaf 137997098901611))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4358525)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70926889525345)) (.fork (leaf 70926889394241) (leaf 70926084087873))) (.fork (.fork (leaf 74225961426947) (leaf 80823031193603)) (.fork (leaf 107211310260227) (leaf 80823165411331))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (leaf 77524764762243))) (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4473221))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 91818415939715))) (.fork (.fork (leaf 109410601984131) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 4473225))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4571535))) (.fork (.fork (leaf 88520417992721) (leaf 114909770817673)) (.fork (leaf 88520417943569) (leaf 114909770817553)))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4489617))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 87421711769627) (leaf 86322065858587)) (.fork (leaf 120407060602907) (leaf 87421577486363))) (.fork (.fork (leaf 120406926319643) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4489627))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397517) (leaf 103914654638235))) (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 122606352326811)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936))) (.fork (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480)) (.fork (leaf 4424097) (leaf 4456865))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489633) (.fork (leaf 4522401) (leaf 4538785))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127004935774343) (leaf 100617059360903))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 101717107876007))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (leaf 4555175)))) (.fork (.fork (.fork (leaf 4571559) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473257) (.fork (leaf 4571561) (leaf 102816082665643))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 130303739125805)))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))) (.fork (.fork (leaf 96218744414351) (leaf 131404458746023)) (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686)))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)) (.fork (leaf 97318524526761) (leaf 106114751783085))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 134702322327605)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 1084509830362486425114991837238))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830362490931464203583542) (leaf 136905775063223))) (.fork (.fork (leaf 4407735) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (leaf 106115557187757))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 140200686117047) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551833775)) (.fork (leaf 140200551768223) (leaf 141304358510783))) (.fork (.fork (leaf 106115557171361) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4424129) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 112713432342661) (leaf 125908377215173))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 114912724066501))) (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630)) (.fork (leaf 114912858284231) (leaf 119311441666247))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538823) (.fork (leaf 4587975) (leaf 114912455598217))) (.fork (.fork (leaf 119311039013001) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4587977))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 131405666967751))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 131405532717199) (leaf 1143928535577249675705230409806)))) (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 114912858317001) (leaf 132505178595533))) (.fork (.fork (leaf 114912858316945) (leaf 132505178595529)) (.fork (leaf 114912858284177) (leaf 132505178595473))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)))) (.fork (.fork (.fork (leaf 121510599237781) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 136905641107669) (leaf 4473301)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163730740281207899548793618518))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 1168690358751333830316596068440) (leaf 4473305)))) (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003676356763) (leaf 138003407790235))) (.fork (.fork (leaf 121510733455565) (leaf 1178595087991454503741959667804)) (.fork (leaf 1178595087991454503742496538716) (leaf 4440541))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140202699612375) (.fork (leaf 140202699579599) (leaf 140202699579551))) (.fork (.fork (leaf 4563499) (leaf 127008828317795)) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4588003))) (.fork (.fork (leaf 131407143526567) (leaf 127008828350631)) (.fork (leaf 136905372803303) (leaf 132506789404873))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 132506789388489) (leaf 136904835899593))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 141303956250857) (leaf 131407411962059)) (.fork (leaf 132507057873069) (leaf 130307900154029))) (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 140203907735787) (leaf 140203907735783))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 135806129692899) (leaf 134706483716307)) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 136905641205973)) (.fork (leaf 136905641074869) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538391) (leaf 140204444672215)) (.fork (leaf 140204444672183) (leaf 136905775308983))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358969591) (.fork (leaf 141303956283609) (leaf 136905641238713))) (.fork (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4555257))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791547))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (leaf 140204578889919)))) (.fork (.fork (.fork (leaf 140204310388927) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))) (.fork (.fork (leaf 4432411) (leaf 141304358969585)) (.fork (leaf 141304358969537) (leaf 141304358904001))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (.fork (leaf 1237015) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (leaf 99515533533201)))) (.fork (.fork (.fork (leaf 137998441078801) (leaf 117110135758901)) (.fork (leaf 138000991215671) (leaf 138003004481621))) (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 12886040640) (leaf 13422911560))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 16644137080) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 10939924496)) (.fork (leaf 92368640737296) (leaf 95667175669776)))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (leaf 13087408144))) (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 113259361976336) (leaf 116557896908816))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 10201751576))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11275493416) (leaf 11678146606)))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (leaf 1204291))) (.fork (.fork (leaf 1597587) (leaf 13422977096)) (.fork (leaf 13691412556) (leaf 13825630286))))) :=
  ⟨⟨⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 16 1 (by decide))⟩,⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16644202616))) (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (.fork (leaf 105563317338136) (leaf 109961363914776)) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (.fork (leaf 116558433779736) (leaf 136349643374616)) (.fork (leaf 12886237248) (leaf 13690830883))))) :=
  ⟨⟨⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩,⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 35 0 (by decide))⟩,⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691543628) (.fork (leaf 16644333688) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (leaf 109962437656616)))) (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (leaf 136350717116456))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 109962840309806) (leaf 112161863598126))))) :=
  ⟨⟨⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩,⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 19 0 37 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 105565196386356) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 136351522422836)) (.fork (leaf 105565330604086) (leaf 109963377180726)))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 136351656640566)) (.fork (leaf 13087801408) (leaf 109964048269376))) (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 136352327729216))))) :=
  ⟨⟨⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (.fork (leaf 13825065027) (leaf 16643981379)) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 136352864600136) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 136353133035596)) (.fork (leaf 136353267253326) (leaf 2236427))))) :=
  ⟨⟨⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 38 0 59 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2433035))) (.fork (.fork (leaf 2433163) (leaf 2482187)) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776523) (leaf 3776651))))) :=
  ⟨⟨⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 18858770448))) (.fork (.fork (leaf 19932512272) (leaf 21543125008)) (.fork (leaf 23690608656) (leaf 28522446864)))) (.fork (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 33354285072) (leaf 33891155984))) (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2433171) (leaf 2531475))))) :=
  ⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3121299))) (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 4071571) (leaf 4137107))) (.fork (.fork (leaf 18321965080) (leaf 20335231000)) (.fork (leaf 21543190552) (leaf 23690674200))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28522512408) (.fork (leaf 33354350616) (leaf 33891221528))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (leaf 2433059)))) (.fork (.fork (.fork (leaf 2433187) (leaf 2482211)) (.fork (leaf 2531363) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 3285027) (leaf 3285155))))) :=
  ⟨⟨⟨(endpointC h 11 0 19 1 (by decide)),⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481763) (.fork (leaf 3678371) (leaf 3743907))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (.fork (leaf 18322096168) (leaf 19932708904)) (.fork (leaf 21543321640) (leaf 23690805288))) (.fork (.fork (leaf 26912030760) (leaf 30133256232)) (.fork (leaf 30938562600) (leaf 33354481704))))) :=
  ⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩,⟨(endpointC h 19 0 37 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891352616) (.fork (leaf 18322145326) (leaf 21543370798))) (.fork (.fork (leaf 26912079918) (leaf 33354530862)) (.fork (leaf 18322194484) (leaf 18859065396)))) (.fork (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 26912129076) (leaf 30938660916))) (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 19932823606) (leaf 21543436342))))) :=
  ⟨⟨⟨(endpointC h 19 0 59 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912145462) (leaf 33354596406)) (.fork (leaf 18322292800) (leaf 19932905536))) (.fork (.fork (leaf 21543518272) (leaf 22885695552)) (.fork (leaf 23691001920) (leaf 26912227392)))) (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 33354678336) (leaf 2236483))) (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2433091) (leaf 2433219))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2744387)) (.fork (leaf 2891843) (leaf 3285187)))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 18322358344) (leaf 19932971080))))) :=
  ⟨⟨⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 21543583816))) (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 30133518408) (leaf 30938824776)))) (.fork (.fork (.fork (leaf 33354743880) (leaf 18322391116)) (.fork (leaf 18859262028) (leaf 19933003852))) (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 21543616588) (leaf 23691100236))))) :=
  ⟨⟨⟨(endpointC h 35 0 22 0 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩,⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570148428) (.fork (leaf 26912325708) (leaf 28522938444))) (.fork (.fork (leaf 28925591628) (leaf 29462462540)) (.fork (leaf 30133551180) (leaf 30670422092)))) (.fork (.fork (.fork (leaf 33354776652) (leaf 33891647564)) (.fork (leaf 18322407502) (leaf 19933020238))) (.fork (.fork (leaf 21543632974) (leaf 30938873934)) (.fork (leaf 33354793038) (leaf 18322456660))))) :=
  ⟨⟨⟨(endpointC h 37 0 61 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 26912391252) (leaf 33354842196))) (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 33354858582)))) (.fork (.fork (.fork (leaf 18322751608) (leaf 19933364344)) (.fork (leaf 20336017528) (leaf 21543977080))) (.fork (.fork (leaf 26912686200) (leaf 30133911672)) (.fork (leaf 30939218040) (leaf 33355137144))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩,⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589))))) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4309253) (leaf 12644987756547))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (leaf 13745036271623)))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 18143619719177) (leaf 14844413698051)))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)))) (.fork (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 31339638366229))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933971894293) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 693292364427837485998026162184)))) (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 53332286906393) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (leaf 85214097530891)))) (.fork (.fork (.fork (leaf 85218258296859) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 30239321546759))) (.fork (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)) (.fork (leaf 34638307647527) (leaf 4260135))))) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95110776053773) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071037453)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 26941189365777) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 32439284441139)))) (.fork (.fork (.fork (leaf 757673105447744465411428859922) (leaf 31339772813363)) (.fork (leaf 4325683) (leaf 64324987412501))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)))) (.fork (.fork (.fork (leaf 4210999) (leaf 4358455)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033))))) (.fork (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 67623924949019)) (.fork (leaf 33539064504365) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 35738356211759))) (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 53332689952847)) (.fork (leaf 53331750412305) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 831958574674831012416107118608) (.fork (leaf 4227409) (leaf 4309329))) (.fork (.fork (leaf 117105840791573) (leaf 841863304062557166928214392852)) (.fork (leaf 4243797) (leaf 4342101)))) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 53332690018391) (leaf 4260183))) (.fork (.fork (leaf 48934106603545) (leaf 53332287348761)) (.fork (leaf 53332287332377) (leaf 52233044189211)))))) (.fork (.fork (.fork (.fork (leaf 52232909905947) (.fork (leaf 68725987057749) (leaf 68725987057693))) (.fork (.fork (leaf 70926889394269) (leaf 53332690034775)) (.fork (leaf 53332690001999) (leaf 53332690001951)))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 70925010214945)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 4227425))))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 4211043) (leaf 4358499)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 57731273482279)) (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 891386950410734484999266664520) (.fork (leaf 4276585) (leaf 4309353))) (.fork (.fork (leaf 68727060930605) (leaf 4334095)) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4243829)) (.fork (leaf 65428660084791) (leaf 4301323))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002875) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4358525)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70926889525345)) (.fork (leaf 70926889394241) (leaf 70926084087873))) (.fork (.fork (leaf 74225961426947) (leaf 80823031193603)) (.fork (leaf 107211310260227) (leaf 80823165411331)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (leaf 77524764762243))) (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 91818415939715))) (.fork (.fork (leaf 109410601984131) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 4473225))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))) (.fork (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4571535))) (.fork (.fork (leaf 88520417992721) (leaf 114909770817673)) (.fork (leaf 88520417943569) (leaf 114909770817553)))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 87421711769627) (leaf 86322065858587)) (.fork (leaf 120407060602907) (leaf 87421577486363))) (.fork (.fork (leaf 120406926319643) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4489627))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397517) (leaf 103914654638235))) (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 122606352326811)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936))) (.fork (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480)) (.fork (leaf 4424097) (leaf 4456865)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489633) (.fork (leaf 4522401) (leaf 4538785))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127004935774343) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 101717107876007))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (leaf 4555175)))) (.fork (.fork (.fork (leaf 4571559) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))))) (.fork (.fork (.fork (.fork (leaf 4473257) (.fork (leaf 4571561) (leaf 102816082665643))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 130303739125805)))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))))) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))) (.fork (.fork (leaf 96218744414351) (leaf 131404458746023)) (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686)))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)) (.fork (leaf 97318524526761) (leaf 106114751783085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 134702322327605)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 1084509830362486425114991837238))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830362490931464203583542) (leaf 136905775063223))) (.fork (.fork (leaf 4407735) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (leaf 106115557187757)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 140200686117047) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551833775)) (.fork (leaf 140200551768223) (leaf 141304358510783))) (.fork (.fork (leaf 106115557171361) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4424129) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 112713432342661) (leaf 125908377215173)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 114912724066501))) (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630)) (.fork (leaf 114912858284231) (leaf 119311441666247))))) (.fork (.fork (.fork (leaf 4538823) (.fork (leaf 4587975) (leaf 114912455598217))) (.fork (.fork (leaf 119311039013001) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4587977)))))) (.fork (.fork (.fork (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 131405666967751))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 131405532717199) (leaf 1143928535577249675705230409806)))) (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 114912858317001) (leaf 132505178595533))) (.fork (.fork (leaf 114912858316945) (leaf 132505178595529)) (.fork (leaf 114912858284177) (leaf 132505178595473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)))) (.fork (.fork (.fork (leaf 121510599237781) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 136905641107669) (leaf 4473301)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 1168690358751333830316596068440) (leaf 4473305)))) (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003676356763) (leaf 138003407790235))) (.fork (.fork (leaf 121510733455565) (leaf 1178595087991454503741959667804)) (.fork (leaf 1178595087991454503742496538716) (leaf 4440541)))))) (.fork (.fork (.fork (.fork (leaf 140202699612375) (.fork (leaf 140202699579599) (leaf 140202699579551))) (.fork (.fork (leaf 4563499) (leaf 127008828317795)) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4588003))) (.fork (.fork (leaf 131407143526567) (leaf 127008828350631)) (.fork (leaf 136905372803303) (leaf 132506789404873))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 132506789388489) (leaf 136904835899593))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 141303956250857) (leaf 131407411962059)) (.fork (leaf 132507057873069) (leaf 130307900154029))) (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 140203907735787) (leaf 140203907735783)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 135806129692899) (leaf 134706483716307)) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 136905641205973)) (.fork (leaf 136905641074869) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538391) (leaf 140204444672215)) (.fork (leaf 140204444672183) (leaf 136905775308983)))))) (.fork (.fork (.fork (.fork (leaf 141304358969591) (.fork (leaf 141303956283609) (leaf 136905641238713))) (.fork (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791547))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (leaf 140204578889919)))) (.fork (.fork (.fork (leaf 140204310388927) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))) (.fork (.fork (leaf 4432411) (leaf 141304358969585)) (.fork (leaf 141304358969537) (leaf 141304358904001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (.fork (leaf 1237015) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (leaf 99515533533201)))) (.fork (.fork (.fork (leaf 137998441078801) (leaf 117110135758901)) (.fork (leaf 138000991215671) (leaf 138003004481621))) (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 12886040640) (leaf 13422911560))))) (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 16644137080) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 10939924496)) (.fork (leaf 92368640737296) (leaf 95667175669776)))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (leaf 13087408144))) (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 113259361976336) (leaf 116557896908816))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 10201751576))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11275493416) (leaf 11678146606)))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (leaf 1204291))) (.fork (.fork (leaf 1597587) (leaf 13422977096)) (.fork (leaf 13691412556) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16644202616))) (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (.fork (leaf 105563317338136) (leaf 109961363914776)) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (.fork (leaf 116558433779736) (leaf 136349643374616)) (.fork (leaf 12886237248) (leaf 13690830883)))))) (.fork (.fork (.fork (.fork (leaf 13691543628) (.fork (leaf 16644333688) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (leaf 109962437656616)))) (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (leaf 136350717116456))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 105565196386356) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 136351522422836)) (.fork (leaf 105565330604086) (leaf 109963377180726)))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 136351656640566)) (.fork (leaf 13087801408) (leaf 109964048269376))) (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 136352327729216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (.fork (leaf 13825065027) (leaf 16643981379)) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 136352864600136) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 136353133035596)) (.fork (leaf 136353267253326) (leaf 2236427))))) (.fork (.fork (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2433035))) (.fork (.fork (leaf 2433163) (leaf 2482187)) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776523) (leaf 3776651)))))) (.fork (.fork (.fork (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 18858770448))) (.fork (.fork (leaf 19932512272) (leaf 21543125008)) (.fork (leaf 23690608656) (leaf 28522446864)))) (.fork (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 33354285072) (leaf 33891155984))) (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2433171) (leaf 2531475))))) (.fork (.fork (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3121299))) (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 4071571) (leaf 4137107))) (.fork (.fork (leaf 18321965080) (leaf 20335231000)) (.fork (leaf 21543190552) (leaf 23690674200)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 28522512408) (.fork (leaf 33354350616) (leaf 33891221528))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (leaf 2433059)))) (.fork (.fork (.fork (leaf 2433187) (leaf 2482211)) (.fork (leaf 2531363) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 3285027) (leaf 3285155))))) (.fork (.fork (.fork (leaf 3481763) (.fork (leaf 3678371) (leaf 3743907))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (.fork (leaf 18322096168) (leaf 19932708904)) (.fork (leaf 21543321640) (leaf 23690805288))) (.fork (.fork (leaf 26912030760) (leaf 30133256232)) (.fork (leaf 30938562600) (leaf 33354481704)))))) (.fork (.fork (.fork (.fork (leaf 33891352616) (.fork (leaf 18322145326) (leaf 21543370798))) (.fork (.fork (leaf 26912079918) (leaf 33354530862)) (.fork (leaf 18322194484) (leaf 18859065396)))) (.fork (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 26912129076) (leaf 30938660916))) (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 19932823606) (leaf 21543436342))))) (.fork (.fork (.fork (.fork (leaf 26912145462) (leaf 33354596406)) (.fork (leaf 18322292800) (leaf 19932905536))) (.fork (.fork (leaf 21543518272) (leaf 22885695552)) (.fork (leaf 23691001920) (leaf 26912227392)))) (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 33354678336) (leaf 2236483))) (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2433091) (leaf 2433219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2744387)) (.fork (leaf 2891843) (leaf 3285187)))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 18322358344) (leaf 19932971080))))) (.fork (.fork (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 21543583816))) (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 30133518408) (leaf 30938824776)))) (.fork (.fork (.fork (leaf 33354743880) (leaf 18322391116)) (.fork (leaf 18859262028) (leaf 19933003852))) (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 21543616588) (leaf 23691100236)))))) (.fork (.fork (.fork (.fork (leaf 25570148428) (.fork (leaf 26912325708) (leaf 28522938444))) (.fork (.fork (leaf 28925591628) (leaf 29462462540)) (.fork (leaf 30133551180) (leaf 30670422092)))) (.fork (.fork (.fork (leaf 33354776652) (leaf 33891647564)) (.fork (leaf 18322407502) (leaf 19933020238))) (.fork (.fork (leaf 21543632974) (leaf 30938873934)) (.fork (leaf 33354793038) (leaf 18322456660))))) (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 26912391252) (leaf 33354842196))) (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 33354858582)))) (.fork (.fork (.fork (leaf 18322751608) (leaf 19933364344)) (.fork (leaf 20336017528) (leaf 21543977080))) (.fork (.fork (leaf 26912686200) (leaf 30133911672)) (.fork (leaf 30939218040) (leaf 33355137144)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [256322381096642822933975040,43893531317140859200334999466348546,1862084285640941804983915515919,2416720113589386319141960028180,2416681423240792168138723168280,186104251986542214742887145169368649754,291121621571191648023484479724003725342,297767842154857184562459473043582357535,20771574467875787060727238515757095,186104251986542214890497141950568992835,186104251986539797038821883895200616516,43974660955555465882030788471492686,204715715923834479875035254791665914007,252573765106094788093570493781053444250,22717804197570936019325552790081721,3763488851832612090560235606212,180786690887057399296261375476134842566,4536095224758256227553485590727,32886730854116157514563312765433374896712696565963,329669314529127012267222960764056244429,20203270760225432405122441040761040,2177945403340812686520137377560824216293594,22717804196366732980586534314741982,281815159094122286975633414628268478700,334986226591506927531424742891830644985,170160738001191720624795248080247591176,233962301564951795799709984695933473047,230706168971701660998420008268901153466988127602666521463936630227589469933900,180781498580256658232740009300354928975,43567269502090665129625028923593041,1039012196048861465578387524729538556318007300997520885867518270091377340558178086844046086599,1355845137446244631239427649645437260960211,252573765581478272060221599536183153109,8511587910032273126003675707736553853380742051209818769455713940170394090524194089927107944747497,1355845138663466551970346481085564484751853,38332820853852205650100692113897574277013083373797585480865440139465990555699955772154698292157933593873310913023]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2896452776189173608288211021475474040976039156701794173523497666411807338701402343091843173655541261370889423595687541843950920972643859700913515552287014751612366297533355652498402549994059215136308435145313432956224081433064644500610337586690876556554802362345134604205727561785687110475583884052919103197633055320971680736402090750494412437518959691785419094869897118066267842503547107149524961882948213740011781967210216970714670468095588100825086662177080558772857330888896789702441160825393320662481295574874900277268779207905194992308123003610240767812707484524368969290516414034456891212607589011910042307559437303239469988822815351785683497157676003141803871880428695569866639273295723794317457167822249878037008132549166061694544429268881699717107805801623090015942958053878126515882665140019252705919639670802283392278984200171623777466995286892958990091121835617137667707281524665096068928569485504216928045006037676448459766381024661961034105465481845589491038337159890797631251757245359383826167239198994234847603419440479040641532045102192678421831125728489874542692706241887984106732574460854960131326811553628136033252332668940124417299296838501117905307241715351018726558979357848774861057449004714493356802848855350041594644248629441816621506614813321802489266932579600452972890843534677604477089344044733376015321611613064533330576226948316828628748606948322897522643023175496417243527994352745718995138391126394557487886563164275857777652224078061421189501524213077681924027211459268586824268435792232453607802243952502240263066526733621487010528627936319685080941461926953088198565863349563790565227509411919941779953873801962693101130211034278445784338300427508468105285146004348414852248010113597343758003587897071031249586540534085994151876371544909298749111201459622671332610935688925708473904055587361039586383905539500024207130217981014794364727492285400192084800309019910302778087913070974951329363559202155629668352623519772201836254727521462734871864362503117448241118595476985722845270998595180068330766652418127351489697973369925153108214489072514832557552952854969579168777611282827164957492664361206555595922232710994425556326108413617276200758149244753702236193895155127125529666945589695329475246782843258504123373379731705292454301427098301714535321263945137065022652059795508449551076383280811152730350831287942188020628383940515895941975020854420890886048760211987014692960166758428956582685023425614062343588863581736039917290566412655095609597067186886969187008930442015144301108978760528208953855146407333925788958209183209913640601954532051401971128738886344112692948759366142704215497333277152981121748746571969975799686553735829214138109051790210824747155393917463696111129275372883020507571949130791107032430605108495808009000236127936723281311075408603963816858235762177440889908835998589584742364274699446133360562339384475838696178228641352965157989771560367056616031774758680721606944407159598)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [196739373710084838569004015051107209755,22717804196366732980586532435137053,180786691055417244786286724495748370975,3169205089899514502266808701477,34400878286054996355003299541553704,145237709353,281815159004971260743622292214492959275,24989711405599679413259709092336173,147387617838,35569088025425112076848,139865002547,1484759985806680735895459857299617038740705919328588343,232140323415797669238149689,262368339729504516140962362,212692057929625910616795628322530791998,2206991148294064896001969964121238533673771585601999573567,3169281252668872079474821173830,25962752094399687139706233443357263,1644360053834124851057981014944967000494790,186104252075675106644611919399380095688,196739374185455023761037313553412002506,24016036828635119678110564402598605,265862232723678548598829126245079847631,3169205088866370713557492831043,34401264525765547754731697400451921,186104252075671479867369263687937561435,43162096766047774152942870219264860,24990355211791360284353322327610206,43242750948432238402841872903017355,40242836255903469238386607994999699,285803329997958015855437189731939980181,285804709538530755002259443106014761878,4199373111202938668743448073111,34401432955729768821830085427598233,112105111241187537302554702538423470526994805605571010973542762905978266339114707832968221177101259674,105543359066838501529437174144618162909372231239147970921610658292828095439070989514022431052347315099,1043790776849769422408405039317544456997933293316906573539649535225186944195104609403237375846852975498140,1043790776849769422408405039317544236142050196018865375627461942360372465759617499950867610646077813920669,285803329829594543882776625237187826590,297767842154862020708585894520412967841,25962722349988821341376621411570596,329669314667782341886507307093751010216,32454242362093741088905258800255915,2911758290802637286683556647852,4912455596463784758257670165422,148459852719,334986145461866096401557601740264313777,37321971159045143031472553543996339,40891863459700451058728490971698101,36348603640774365979220955191317431,904032306555553959086944797447808493758212629883982778,24015016763624158979734246875468734,4912455596463820795857493038015,329669314529129430118844100839923422145,334986145461851585601670849906387719106,152295843309075381412899409249257319593796227824490386750211505004840840796957649872925025211215090627,329669314529127012267078770800868201412,44542568424457712653901311507502022,291381969176502838781285319,40242836246231324181125711494943689,41945152189828673927506035142104012,32453915510860388548708134814192589,30830530399281991810323858977592272,30830976061325863755319076650914771,4912454387537965143628763894742,150108592584292369488526907022139698228443058393597174313785734398430887797758273949701512034192036825,305741993383089884747231710163694392283,305741587804222453912633502745214981085,4679299418448537588340784567942884146965338205619692239035180293132741085208815952549204289652979859510629344,3941850149484205748954369037281,1383005856507937219655295756560047774142849795557299172,24502874109260193320881697697502182,314022468287948720070096247572585894995809790599269843435040110174613776400801401369962019132915096245471592621118443,1644360053834124834132871930343378427253740,297767842768886324675532517439380132846,200734117808355358642840545602935657456,256314707251108159758799857,147101122837715728092514738172305412372645516499862409956355092608537514326304722604544432009470120946,10073617124970685160243301763689424330566542357009225827944041609630034151711402626883940142070339249295692787,24503042583951422942627205405414388,265862475865002157194043504385235358710,220046931581730594809975799,314022468287942000015049946008493348387399201823809609797249124714133375411091399632435388337877037492353484497982459,1644360053834124834132871930343372253205500,281815158995077412869076046160164295677,34401264537855543892709534203122687]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 58564364150062740864811455287624190713188360748595198983557130976666319793252035647060305850568607597216181231263841764369904667050517209504292378071133399631157938445490067457512742968721779897963637665780663913192052590961515777739386334128412590637137038310955420995021471191557120876887241309115755610025758576123154907796762834292387668861815475654974777848150359230944666929358217180458813480061338922049341558435585807973897553815880130388195712886711710895599924852856091369263819676246879901497146189163194353962553971606006003817777769321075304379548174681111760587131601083063342650084987703417151166154761829736449273153013336184493918827407176518434928684790887724259033930146940076601360042350035401323326429587513264606348409380163353873056709568291911132024257576512124213368933544820061932280390115409138212993970348671594562896117792458377194216373773110637837390654577464620594969327287701847705466891205816230813137684218696559392572721985933395939480644943514496765888892552030565615146383432442190314172595938416822455467322286840022664989981834358209865163167644865006620041431432842797651413436239241851378820695674330872028383681815780276306181654551783919746970810752504163113199000148566130895484668016790819813529912430656750598659072834171260090363594571718956595165572899692192097555965530631591833392473845392699169638991065770644691876480163006936693052487568088323606968234903102612112547093395135049144193431158242947625541060581776875788536285648128990088494000329003408848383222132058290895437314532889120740291923576941899403451577484559878769122442628047011713916458076343892113059249165796634297797905631319774475672281050053168962086810257093830780537684335159572473858862779686916681515602030585948441441632915697042453252973124894279903100341109628502949280258775667782444564279038728209133351592080030887134447142218547434908424551941921602548768436627701800777972705195768383937842212328096058553366969464872361222709448851757166625036343197241969567382099093155548872665909825770092689318651414376054543656471785449861871421126134594397649556731907428085772561617664253303520179032224558763586364887238113625733709906512911520388155261451895860262040663548792920908499315063393946018388926240284468261621004049563373473079556040573258547048074634472477455469299195333632777905783470043835846344667573852377897347060545541973184938774321750961103467370795649984881180879070852890651747282747653972756269641468561348942206571968913328991017291431183534423559414906766734100830937710727688286717765853914079853428346439462681786940001750176682809683905893610668843700823868016130312387539345183004407882702607009728485544496580411652764317556023054899750839707510392876871634453305046941453193967155919275235445942726140197724889971480769849999435460162702378867194449035217727968144449022968261758103325437606703121345245442371657211881141050676385383005458723254780651705180788846242249257205543257645022722085705926378848217539397490191118365396141455500580733875019297238223419868477915116097823459605217414712709490795017100526670740400189876975952485621686445318814716048174390337212476660186286228686073637435406279606294807143473557439630899432290833336607113842636473402462490131603677833182551213299033458889001027509)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4199373112531194322840518398976,42837340469862738669863241236419589,150928811606085998960166617069761249762013563003925531720100191169754932074903630470185580069260465161,138791064588,138791326733,138790016014,41944676733798531495709248820712463,41944914447302065171209562179834896,139867362321,139866051603,139867100180,42269195287456958222492404841288725,145237447702,145239020567,145240331288,145236661273,145237971994,145238627355,145238758428,145238889501,147921341859509357564154404795022076863089888962703961877359963792020934798558898026477998857168983070,147921341859509357564154426507474520384652955036447364620014756585941246701004488575753249450853766175,146312434722,146312959011,140937827365,140938351654,140940448807,142011307049,142013404202,142014190635,42918232394773811676058716882441260,143087670317,143085311022,143085048879,143087277104,144159052849,147384931379,147386438708,147384996917,147386045494,147386569783,148461098041,149531694138,149532218427,150606156860,150607008829,150605435966,150606222399,153389468671466887375085660362816130276472812539936992968424390308045817296557337834536781799726617666,153389468671466887375085682075268573798035878613680395711079183101966129199002928383812032393411400771,42269848960903835281478738002482244,42918886068220688735045050043634757,44217594224227918884573400583509062,44542112777886345611356556604085319,45515668438861625791706024665814088,44217990394058842542234905365320777,34401264526974030852492955592594506,25963197756440607443559670334100555,40242836246231619887554211526120524,37159692081219635016118158491751501,127415866314669118946338505776067438598376310315615064207228984159538407697088006301389967359612130382,127415866314669118946338505776067411638429643164975269540213897139907734059943583760817486256001881167,30830976061325863755319075576124496,2931508511770125558515583161425,2931520601028285667213412930642,37322020676646271670718814619046995,3169281252668872081673844429908,4437086614293784211702045217877,4437086614293820249297304687702,3763492480381300689683561190487,3327718237245794467389037352024,2674044787859293618926168249433,4912455596463784758257938601050,3941850147122770305940413682779,3307908778618033211142551573596,4674761435005335321266384278621,2931567749578026538715247285342,2931509719957967308410813944927,3684254645279851767947855533152,4714380351965818014969986159713,5051104882929962842485103203426,3565412400770423373424914338915,3565412400770423369019350586468,4199315081582879438439014732901,4199373110022220940639400629350,4199373111202938668743985861735,4912455596463820795851050587240,4912437462133768681051288769641,4120135278462438790265752261738,4120135278462438794664872776811,4120135273887592216790255015021,3565412400770423373417397097582,4120135278462438794663798772847,4437086614293820240499064181872,4437086614293820249297305212017,4437086614293820249295157204082,2931567749577900431328611144820,2931567749578026538715785073781,2931567749578026538715784156278,24014927634359034497631122274653306,34401432955729768767786889899152507,36348613544294680262278551577203836,40242836263157023597555461481075837,4437085405367964597072870511742,40242836246231324739633639013782655,4199373111055364716153771660416,34401264525766285732600836907078786,36348613619248818930118715507741827,40891863459698679883016460899718276,38332820835930419923712151612364910691821191628883009008355176592913967879632316400481088253139249708353714230405,181245115454917082018488752111769658049384592708742,168823957093254055133703095283208956804547094123655,4549711394572603867728902718383357571207632011,34888101768912445249870628528559244,354244615838900883189965544579389297806,28559851377683448706738262461387920,34238985495089327314007140776121490,1481023850745019859579198114395175669470356,108163253709872121097190598311940256327146248869014,1211771632513100657165552935974675186516678228723990754186874168704649831801768417658925029822618994316440,5457542365090772855765147690603683439796692266296627403005458014254151457466137187673433017188171908208320025754169611420,265862395022569459364706811967606887583,303081428020921273522829946884962129058,2232718262727476552098696309997943864129720088455201496770030530816071772025930865728716641444,571203542291081248576391522652153766450477569355141617746999640767732060363384588584961377414286913148069,305740289611161949215212099532488086695,372203474579307724337596985681841820841,1341079759840499971006083916684386130050996685400183979,36348613544294975356125141701792941,329669314667782341296265610299314705582,1229689590450523090850012474219222740647280060232166056644746111043141638464968010017629189575653898425519,36348613619248818930129712503493812,1256566527356656741376701781586044071984739806198981851063545980254707140919129941362199719494913183814839,904041075565377921909525143115272847847696676619228345,25962752094399687139712835882325178,4679299418448537588340287244773181461220148127427026408856259869697037188443563682273578901634077982701229245,38332820835931240242931670846262926635230687329012432059941419699049533252050952315669191788685924810460621804734,334986226650931676194563843172215821509,1256566527356656741376701729692190512314820873531418556619000216377947946981976377742739043671982534137032,5538277075787185143671107443768888647051688622879473711929420716605079580155461606388652811016442558982558701073467544777,28559851265248772599960081387230412,22068687921332918247471179847046358,204715715834672574343773432228915320023,36997412994932088985341109347816674,32453885830526723783090145503745252,34238985495089327422093531833013477,285803329859305104825625751834766808295,233962301564951795799709984695933474026,303084186616800300898129499820508058862,25962752021863400093087530986476783,24014927625896553688260121381278960,34401264547527393225536329593558257,180786690887019922300633359198328100086,303082807254493345407687254275701085431,24014927634359181999515117696554233,36348613619248819020208301852235002,36348613619248819020188510105638139,3666789717468756055520180534594975302442822852179804280407148453795072,7405832655303098032860191660972618321080153553078332101889,41378651200962255191273814338540803,305741587804222453913786439643521488132,2482843722555726864727908406820889285629191,45369565804848620696953712179354735796647797486099409528362165777548758427030361057362945864864836335986394074503057095365897,10073617124970685160243302553054289983706719050821011988046191927384090148564968173331526461579725731969209610,233962301564917944548577176378059789579,2901980534962489597410538748409165874566412,36997412993724048717548217946084622,36348613544294532688325962169226512,40242836246231619437187652528805138,329669314608361220295993045049566205204,4199393671353677495840956224790,36348613611995264138558121526695191,2931567749430542671314674816282,297767842768954025997386648549674226997,36348613619257083251634114519373111,329669314529129430118501833881687594298,4912455596463820727671933408576,2931567750906282192812317611329,13471261792859106092296916727057369904702592322,36348613611995263976402144514282822,36348613619257083251623117523522888,697754600885477211883748728502318361937412927596475701243161384282,93181479558717746395061100722526625803639060174246,40242836263157024156074383580239271,334986226591506929154738201590283113896,697754600885498181509999437526495852248624412398916120463947634090,334985658634503496390561780943600489899,1030085803425866628615685379502,52093929536524157818290,147926214596236314033259754563519343716377032143069140847916091995471807017383018970580953675461662131,4679299418448771224156991490410156652894290392681258647483030174133227243165814955983885129939300461221877172,19148843016445345784024781799429559,41378651200962255605622572242146744,41378651200962698327495732555650490,2814898825899734948486219871193763530479035,128983942544662694295178733459481759675131256477120,24014917722375353907459193165092290,269408099157023010857464874322448136472502234062624196,362234832558000212017263669949102101958,285803329829580036330057194135986017736,303083537579696609788990885333387449801,4437085413632196007489959269834,676054403537718355360389879483400758662492950498690367699935341885985733967385254354105811934859915719856564306286035,186104251986539796595883853344057595349,5538237673780988749191895164728781042739293756103891263181367053124282655330226421076314033270134531539320385583850821079,200727545634048443732645679314963469785,329669314529129430118718000059215418842,36348613619255902660002401454822875,4679299418722411200561127527958547334618815976930737653709257939572808397752432091527779940308837324915054045,303083537579696611560004540344373089758,40242687689799242252957645939316192,3774812185477708043986095776640772860101706019114703235921855337731555,24015403000916416018380011912566244,329669314667782341296247521126498342374,22068687852419423748623281525495273,34401432955731096933360196986869226,24014917728420868575359661779752427,17789907900507634261896427586473743235192933859995489768963299394635768122038707042583959465727472,354244615769565360657607717522465986034,17789907900507634261896427586473743235192933859995489768963299394635768122038707042599353165387252,308697191981911122353110750354666126830701740909003611224894316586624417259607439191800296678948272056576605741685810574485722617,6147249643372434630562796017347520655217910535110949030515590614488575]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 49471589701506453059305660161194018708643792787721530289363529008240781854316713697020274806202134840566920507864536924152144553755164381105024930210311574244646102853534175071817392778771777837793136737390539565679986407313113798115845105615363470547813518893790002295651055320678373033318564743260794777880376063040415540231502914331788680321703997424674127432289693536307675355553062947375071386848750175783703401979455436932675664133444012199146521063758523033032131599110704030352852442411367808312620618988915543159520922258132118470980383943979325334285534821320514958451344569470747269062537219938818719741426830178571766274685502216215418969157558524837253454802563873626626119624316522536947521503936231336054150289562098341954216709363900741434245416720390858894481225169505475931790378243984348216601986911856952624490367115142450104513140894526612576259757037439430890015216791746617973423070276559845544184228081288689282887839868516878503807109091603539466545740758503124078284525229205211167974877198338096939908625612883776068373523623559275574137156395449862328474014040529364243765092328213927772882576308820231998477306329731936260343555700830421686567031602408334325040054661897609430785690545144097743360933025343712859828795783850340155604281766218896082333110977821030260677833920012012706430180571543195935671089610096633606019550798379166139627894121667074999383210845989949239280010954044617925992948110234074464272686351699257352314529676518697312212502539083396574753793398306683948563447750494209795217956451782143676966086700893733838363711658377513471457413626620276378328816037822040922464389636367255027600329093903082959572169846434595807581601666356321516060225995710761619234616272332528481744575940100063202972526927811506100003677804358337955659131758113090844426942477395808290483600751820517869680495941459768534486879137921978124622787472321634846561861348369666651302438084246838729505303386517219096995365260042076288674481071453684092433381612710513511403116205477581614965816342235722162547857135888301944610760732169779474431184365619148407783136414012122969737211146419136932981505424926501945195368623792135705003356802897953367980824389357050082010416952549501091340736651774236479999032211957905020030353560830774373486410579518232028929616219994372494162854692779693091709155923686960056552072478429639480417675534012756222197238173486790746200496378355035721671952895379672153463518025006721043433945327760713983654683255951697542293046151860705337552922113480911453907244211787882842789025759111448196568754165234118432242139646191317645798723115261421208020388457799596765203865766770180685989799679666330498342805345550830766102697173522404051528617977651310303199686795344342733948166070992732561432059766909304401157826745136922685922929751965923277232345348338221476703274251725974486137035885606847697134782806649143981232031075403224481963658848539663948090150298617753689555343070220047754510484523486733801540810146395187823192112402065537927336344806848691080357339041760878344027141287112242148228303260798513822517326032275093852378361156706268522726213233589967453775468251625089431258656816946615756828282739898857805978704485160681481004018323712232054914119380917679798393219614783773177957432806081108926555879835484873061620073614882706401134404870882180119776053370719644680029750242364169906726416552277814422126946612693235794798287086739759007831725735216529120421717867923719024230572950183965876322247787620380354776384174605575018010412839713578049035045899408056209747848967324657263039652185967242611120308820722955054774423174808678156626925622795459807728949461284662290895423080272197539755479821409494986534199922527959779845299893326943573894651498259097401594948864331584379582693470686155613889519668332375358673182604907670359576021083385718638839461494804746417476857829041810093839188776974417615045373052198346399078942232)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1644360053833817841928238240636792017688071,3774812185477708043986095776640772860182835657529309917617644879746568,36348613544293647100473243922863626,24016086405474498940258565040117260,4437078158896686718790319642130,24014927634359181999515119844038164,25962752021862366931282223063635478,11280538132163766671033091220603819863560642821651993859609,34401432907372293315395946845312540,24014917718748576448615305640973856,196739779833647096794409754901029819938,40242766921589124199874298682840612,24014927625896258540359344638301734,4437085412451604391172205090344,40242836263157024156127160406873641,40242836263157024156127160138372650,40242836246231619959664587495085617,40242836263157024156133766066607666,15553694618489882683879212130867603959769243550412020207545641740711393310610061302126437457827379,24989711416483701102559725712348725,329669314667782341296247591502758712889,24014927634359919941346655232824894,40242836263157023633650230003930687,4437086614293820233901189404224,180789044280397931634582743388680099394,24014897915335315691232747059418694,4437085413632196022885269640775,41378651200962255605622568215615048,24014917721167018437698118224189001,37321971167507476194809173950993995,163707095806951563424863613256766459896982276576846,303082807254493345260005092149665470031,11280538133259982205459231384879482356524236259778277807696,305741993452420571576293064305409398356,571203542291093472783546230477254678259921631748709637580298158881517910604927808021529100606334923019861,34401432944848993723449451261204054,265862476172014913714006429475520648794,212686864563100137711684613937781184091,4199393661761154389335370634845,3774812185477708043986095776640772860101706019114703416094430956099167,200727544534682733232712511959215609440,180786691055417244786286724494137726561,359053624936848659371365988,41468604950067456087657,233962301564917944991317048532981880427,2703702151933648721566110946924,573444380992459056695557241066825628178446705210238457886931151484715486776648222505801563591601545123441,24015403004542750683273349849847410,4327491092154296276520061015325651734776177348311864025161474643334775,25962752021862366931282220647487097,196739779833645886687998519554443843197,3774812185477708043986095776640772860101795155635596425191770890966654,2931567749135250637747737106047,3774812185477708043986095776640772859939446742285047150692302728730241,30923261423433384296334096602241211269953175708586439983014380276904367746,204715715834672573900997489475398571651,40891804028902583452531050313160349,40242836246230734011416126783133355,22068687851210498055109441380161196,334986226591490000208712833665045632685,41378651200962697913131583367780017,329669314608361220295884897078341965490,233962301564951795799818071074105235136,334986226591490000208748882253810767554,223319390613647755483963414978244155075,1269244030291975666557491694302178089672386945078531782,2700778631646068291820592621434194481288903,6253303239026152126673422279158960046653891146107646809800,36348613544294975410161736666748618,28559851261621995177147189905331921,126832664879801548480253438034815045101793901103258934008923578512912323185274724083144573,2901971892952276043554826052449351789287294,8631748291071781521419139890824048646275752310714858772353,126832664879801548480253438036422081225767506795687831035474478735222277778361336668985262,8511596058176482028215319791263164553502618599360772960191745772057116047117593309711333551347677,69726994908581740775139899730027844022293451565963452089890824934792079279822735342116058845801453567]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 158191113878565656433750576045609431569194861640059584025175512362983729630271721595308685694086181759785854746591495315740064836479976522054961390541103611753183331486632095714978742495139718006055648964128902291542610891940434825875716186436790723684412328354413572621067657086709872627765942821409827603631060876603381743117493661690474044938160311081495477038774295459348268725855988254481726502132884535142845920577123927318531217780445553136777929619604904614707574040635754311414797335955372846988229114237732039347541997262984681138183939242551641967591982926131445916254707350991980725321163101256030658749701620939091136666358431468248635431671248061991463409533263254050577637514793028552416993365701575541465910559225317219094789941148859799231373696735260293279434316549163126224219592766931117316983561254648910940277930749739726192338386453367689484989565058306176738883746695934010985582398545128706347626788452859558405955642226342236453947539582181103581496876736534589602775343445346875210541220163782803724031906225937782013757343657570328084979975470628799008254396123681105268335275753124164894066551287020155624756886539176545604734117010260016635134198143635437096791063365591643784998383792207844136107404091853773823875216268484759721781585947439780839567358277662051592323033590820656594955593051533192816266594078663005692716866111574507174329120719727091641427457091629391030175813914939939449480903665326762097258721532587480827900175996981176255536573480856541091734674075329836193489115284095081315440346000607699642628958197177385951877574573444035992263994258032669437818667558458023173702356455139331380703358774972294495011757752352364922531665885334871956691891621110293760259158538776864001979932302609443829680715447800825877798096677253218652141693363196128629969411423800724967384955884100781510020981801743660106525571357845178915600718323897076775827633019809183814355019738915760981110893152972236966228619557576846722149924002624299863385041733147035178399414038870407538844575816075144962954271275586649890582822191161130175528838703387369292467552091920672428193345692692968080643051295927086118727539087783265288548080781314110115884884656278789333909192775518435049042692796982922204215785233828961074536447267721014459252397689339866202651872736972738339461793136778076051426566110338610195274090647281733912794557657136929893231254251824730841635696893880556890352708935304112932979529541938054274505469715333894772371505478565896477749464913610966962319965532653105094552769708086299340047400392633545778101609564673790240448672559552695075875043617426346626849413799586022442205585813557747300568352956266388181327116506057454395967382629032598687256423252425414596796037370292974470080516569245896437429314215916000864405829493607124130879925448291728260986509455848572460401164806125207592548582242278508612001797238188524148081866000301930057629348859993311896071429345325882214188219121145909979176626919222787564880214409466631695819088462770641964294828187100786577066355197034909862205145225680952814304499714773998719672856238742186915532831340278003755240779956596408716452)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [40891873363221060489669272447752214,24014927624687332720740317417150488,281815158925738261787795402014312208413,227315350190566762419493051415436924962,3169243775968373949579543353382,2896650335486922270927977336381814061733927,3050580465614582504431130122281,25962722349988821341376621411342380,3169277630613869768457377847342,4912447133983083493446827644976,265862475835275876673440246468148992050,29208918073457376189238369511020596,354244615838900884223001227105633671221,334985658634503496242735626774791329851,285803573386873259675482277098955413564,28559851265248772599962280142051466,334986226591506929155026502343768938653,25962128094038233131441306458691744,1236408824677056503481684927041817973696028797529068705967801495904198961771495746659839246212775240898722,359057019408000589192337587,303084186616802718602122595749840820404,268701994432597341360261940812026365474329799501685388531679051150091396159670,32800536429760417646516350196780562191690649353231869253114779803618220217,268701994432597341360261940812026365490663353113880528839755110035358727903424,303084186587093367470663023254363707586,3774812185477708043986095776640772860101706019114555661989060091844803,359054658098656165780101323,125775428271081362376280704907712458661098302010783808977149710154525608484894904637183296038393452748,2482854357028740152473468802026570443397325,37159692092101738334143883918809294,15553694618489882683879212130867607250778358192824104517484006855412403276081792569286164155046095,21905774902143333542426947486849232,32291636405231357677767748917237969,4199373111055454801342875605202,4437086614293658086721343985875,24016086405474351366305971874011348,3169281252668745956693143197909,2931508511770089520916028692694,3774812185477708043986095776640772860182835657529309917617644880140503,3774812185477708043986095776640772860182835657529309917617644342876376,3774812185477708043986095776640772860182835657529309917595654110320857,3774812185477708043986095776640772859209240363128335943577655417510106,3774812185477708043986095776640772860182835657528867195759875850508507,3774812185477708043986095776640772860101795155635596425191770890180828,5239044458524485725745940961501,5397655544949697129464526444767,5556111869978225804651614345440,22068687852418981315028874801879268,571203542291109768573851500294208575792760057700348944018228623335791475065807646887103003623468694608101,2931508511032147689380639906022,3774812185477708043986095776640772859939446742285490016674055926847720,3774812185477708043986095776640772860182835657529309917637436089342185,4679299418448637724967244976350454911527183500323203051636053911750948110110044505697875848512881521265318122,265862476172011286936547585587996530923,22068687872975737888951016173574380,22124647882680307863585052748018757086106523885,19983776343622017019636671540078572498660530415,163706025371154781616953599482190788302644208736498,110356576607101797108096330946540970069349691234547,666203901988619733369769005200644951147056256566555543737592564240952041779943736978522391889152960189183329109645556,676029001627728715772717894588170109592972807120782332288777939082269527592363884658233721147091919515562204756809973,154937015416500935859068806712253161830527730718966,690804753951376644110190642055399060477343227625648347874873980161279303005050825413333774435349782581676981115525367,904032306555553959089378864863612351303845885512194296,330041766593454182076881145,69726994908579253976647354904011792266276688107979423175092909131989898693497488299246136398723520762,4199335635830786269336103491835,82526172306850385175828842710376069171760762186481725861690812978068947455065850762510106518101016519055243319548,15745110173908939150254142969809128699843418365,2171607182830231910039273298777176116777302751185882990915391558717785209490210297307134531838,2171607182830231910039273298777176116777302751185882990915391558717785209490210312700834191615,125775428271081362376280704909037674801671871207298658556578563618833431730801944329625003348881152256,108524213413721982187621044777635611778373124200712,27586176845448406481615040281188617,388070205934956382462777614,25962445012733657300747364502116623,5457542365090772855765147690603686921666490456410689246323905189608608147631014411643605655412215273178745699579157649683,3495972896744041673226151106839,154937996649304294823732040184644721864048277297433,126832664879801548480320860938546380910181981163814370009230363402347566520981753436412188,2020866521188690003650238415610079092268010817345133556132621056655209718942890386039817476381,126832664879801548480374770963674593763009826154416804016992210952055041410730795374582046,15482503037085149960917418985361600475191353809716121012162510246838895534494200207647,126832664879801548480320860944171105432786240191828841145918547860886255564139164663388450,15482503037085149960976667595037400013449324419001938285546816337463081200334164564259,126832664879801548480482640372639104192415233555294092756678174424035191092658335761144100,1889953984019318149518646218798963812671249742420392670423882445161212559208061221,15482503037085149960976660765109344214947589748059232341490405907121792705828311111974,15482503037085149960976666389833866819206617762530369029674864445810835863239538088231,126832664879801548480320851065519036982945728233999274665127333505932372719502573344758056,15353445833872236551499370516307349132000391613886006298281437328054585114001422509639084051372329,125775428271081362376280704909037674839522091709890666103752160100288242318984886477491944000193665322,126832664879801548480455660677908593142824322836149429822372024233629509174990380923459883,126832664879808785817384217452737504725742314757405029990750950294116881352994797262051628,15482503037085149960917418985361588499646937520297609251168990969615832473782943062317,125775428271081362376280704909037674849395119053817902356681975195632345348881301671293423180285319470,15482503037086254388701483251347034204168996693637777702046877528547822076254878800175,126832664879801548480213004696832205138938507048862473204276153942800599046199737711696176,2020867018754834140043839861678342332058545572805533677498998508858623785886716211552525064497,895967623866030263476953574398241280631197344495612960394630756287442806235151509424821137530306324175154,13350957987696383349254032476013025170491732663179866951767643191222239116875082649061859036076339,1874199930892607000915450408109232266062934663277080493081733038518808309101767814332639451444,125775428271081362376280704908264679258554575909625209700106948344957821143998218377115220467219798325,69450147733567086636524959444515302460933931613016512698157255345713587877435017819388399776485236536183525316918,109371047835208772397089064802429067634698468551040595142871947956910796641348606405026261498276714807,1021393329428019898806802863568986819903024503430019674963712307287957173274141610797736282268729052600632,109371047835208772397089059374453974832511175728673169511858561984098017792373893210850798096925956409,124681802908689856171260842266710658002142366270164775303403697571342612531870746831901663060130109754,2020867018754834140045054609555927195319832877903410554453386089237596465147328950775410956603,16554938541577748554371438827886924801230806419587428456218466742817033878205883699613034573044028,2020867018754834140043839861730999080935958461068909637180431847069396990391678353363297212733,1039013190695400984109722711076142044373071850803678708840552301673574150784301556963450394942,124681802908689856171260842266821085933812363222313887596863616417569473102779645522302832630544046399,8441100779662375505639986696342789515889810766919371266139719294847349706751960156632387786267837874837756224,2020867018754834140044392041906642131124294939842366630952656726832678538379321842955779676481,125775428271081362376280704909037661359548758134570768770244616590472905500412675207205703448388540738,8441100779662375505641478787468824639924343837902658118523924675303188606956355958336120798767778381428791619,15353445833872236551499370516374747348543322647224241575229059018413215160359596135218814023473476,125775428271081362376280704909037674847749614496496693756899140683994887987450108552164558919054760261,124681802908689856171260842266820924169195846646511501468308186752113379764964902681967206418836724038,246687807762291259659030558577552130752376038792209735503291960812950534207897292339517767,1021393329427987299268170445893261133248070951421837277462067101337281292035450296972512281189208251537736,40242836263158204837828681222592842,329669314667792014030970073047151057227,34401264526974473574346326309706069,1229689590450523090850012563128549141319782268729526707324229679844172252635527505426774822398171570870619,150108592584292369488526913354519605354119163015980484858044916192178064025166525851428143733607078236,36997412991305459100454209546623326,24015403004543193477223899436587360,36348603698803543262541502466759009,33752148201164298551842643976755555,960911027232220818239393647272359377425656651473590634,303082807224774321836418643356385810795,2020866521188690003650238415568940875291846371376842380729089171979315665497363303272485591416,16554942617639601275243659607299161327528947189806476160069996202378492087441575224362260628609402,36997412993723310739679069849524604,303082807244587407241656753489784871293,180786690877116401986188154424785017223,334986226591489999765774803113902610853,40242836263157024138059985339193770,34238985495091836323404952289515947,690830155861366285064994523595026566508359169753640288625851314235670102472207965544604656686325659463331720313543085,334986145461851585159093107324897466799,1021393329428019898806802863568986819808618612351703261592420259935836716309327256378202733072095027239348,1530005232583052626827539876662878144666040,3416560508131216871493937579015936983300379746592743377823824395742005590694664661,94766930391,135618089923703613646825706801299899283253758293758808986761476100093367668070785150741831021582457304,2020866521188749297341559196000934366075514199331658477967261886397380439931625601553360067036,40891873363220765341770689896258018,1481023850745019897055898432343699773168099,12177148849113675749581782675576498405100329446,34753566459996380427636555832741417969961038425321494710163950,42269215117469833962630544577698287,138253991913213185178547718289151760881,301058098604288299313404402,4922357907851473458932661787124,40242766921589124758353643195341304,9119521700718815431785053825705579128477156848186292260173178587754980555618033668348676243944882904710093310,2171631055195623248078173331906177986644084744572948969239559755973104219524577754706704701951]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 144775732786046377155358295831265345222313154326892416429027374742919193932567873287202791667619670801374429085259606808340055657750709916073451259851949337725089144948810334312324879471817045765466221700083670139198790832915368434626002602894458768157557813127195552113883239045344023199956948249355029639023770790145923612536003227963115297848869216897866808352209495497091320373425551894181687231594260454716376603230878288162604033655695195789900921739564773158177922572604742693490480510194274240565639814105821586524444310751688057908494877177443732378824217875471888581657315093816620646813885692877527849539799913066556500408043918666126556164545800278990022399398703932628344814278579662593547066646230444949529442537747763999300128716524085419297238536328770925757580199489614070011829133156694118543218121594219532355715780830574242672314959646199126996523266420327836836343440563668003002560337460791757755488845390117938089292520612303280298083846614847605564200763267671420435034269009942500428738372397309236284670315399079324810041957796509577914985148912546040171084229876186952416670672733122308267801928352634228817169378783686174739932756824409367259142219748074963825026028508567157888262175879823715275651404373211352313257905802164277963488954773240216448050308101495156328777422636294555965538939150643532889767121500953955872388631544953537132145275181985854130663089670070270469041435702063900447512730896365143796936668717205134676984666730059647397212649242210682953773105973684776282901479148458133228874991288759069912008756332835719783105104072822473293862882854359115640528264421155528764605466477818001799402554108193127358463116758202659255261159079023277341465840219930775449784532284619036188518399442590717875710107909776963759621958426026325382060428529518247134388119063856929148183567268559137739732841096401774323594566033292737518599595953650778871372714712647646272468049416089304003465946347646934294467292024241601181510744118921991426399838180844112403013239882434349043957813507593695397359439026801697787438935903539862993439246263660922244603203592024999133246275695022615967657703783023620130201062310455024336066244075313717775855780109543944306766582534739083664539056966916431205389262845567847818146319610933707931615587374020097205223718745271523239278245872095603394226778658514318989950550210207733558356545631330317405713313830109474906103091990306689631471878469944534785224865137259381601450668678186270035937050328997295390772647694942694360212878754541442107484289882288744667568733092164221577310549375452259723200842708503156620123588617556441849513654968589518976661711556181589665398119017710940153736536278520351670691776130458101734976280817534030060713057317210809544941214560183012525821044134699684157437819266611217328439908286717988288947160608259197551599368655533325594908760296557724712870005083598894044287029178281397090602556798189197412942023879134651561045560911862015910862148691761273386192609779751762577368137432951916519195554966468020877570252722393462704097175342762955781361232196646989037838072142916864257813843784645245146406949359546765689213843995730175503360058478511283078977419358454991192943265323127890733843937542549331097115341156472235179673784022551403510342679717207678600432680696619226128660395298048046992751495651321594637705498819666051695261334224146211617059951110263541368290473369775067648521686217856284864670764798148774677526698863497130999488590250570173496979019795569805294941811668205120231584037214290781444251382158896223785104965965)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [73348596419514594499075,2204199759058793746890938070360212569874999530943878389261124564525110433829244151842149079557,126832664879801548480374772604357895583741104419142496483825112777513319498044643913865738,8511596058176724861826849001450750747333633265494605625138476385523690034102791763212788394203659,8477342088241595432982931782510068880802751935137453582055700870661613612292778810676912541245286946256820749,1025872818912342912165801631109573758451606780096730785392365903473522746336062934719510822575348316740110,8511596058176724861826849774432851741515858211053675762806721900608046448559621853695769562946063,1025872818912342913657892757144697792984677763383583169597746359312422950731864638452523322515854907775504,1039013190695334285152003281091524836383892785799791234697462191010881311242181928774023617041,8511596058176724861826849774446339942372220136978662417330815422590533485992966812551240229165586,196739779833645886687998519554444139028,1486468370563103889895195782924636499581462,690804904331516298622410251355476851589554757020311269432200634786311389439737658722250746047510580297997429204163103,19554550621165237809230871253260834,8511596058176178463964306253099020695606151638506560026679958801079585433436440948704996795456035,8511596058176724861826848449230161518582521030121535814880869659956699396011126503903278428953125,851172729022474183741896152158504256224267352042064546245910183264087547080656366558599264140661413222952,8511596058176724861826848338721294052188759322724975693932907031429162825395114669459542456244778,82523071487759852832713131530681325089615613962407586958750350769693221791137884775340724843788045530495509961259,124681802908689855867696587633454714689844175418466254649876640764961398973938775443742898716374309420,16227710442316818661999646230485550,253323357580766284155568919365560002723456415404750029533164938997991829838383,40288013329350044785200,16227710467706179821688084836948531,170161873974571343774956152075113404982,281815159004983350592168292084633475640,10293792992105732045729794124152123404094256101196807938897148733848952720093009440180076255792433067219589698,34401264525765547826800286557706832,84326752191330156918618473465054194918197962566797714207501514247856733686752210649584742609813476927452649462359,14185331999664841711880373722797757958396813586225223288549672827806025896985911727777059539360346,16554942617639601275243659607299202465745923354252444451245399734263167981495020751445027960494685,1350361405726991632593307064793224102287966,4741423215598239571598935373226803579856045074001991517759445662507350890117630902570079109709976873205780336906906737247,297767842709465203822978041957615835744,36348603708474949729382141777058402,2020866521188690003650238415610082507011354867699469082802067281625740078624252174474592492131,2783106833409340887774589131365,3774812185477708043986095776640772859939446742285489872530277864315496,45600675622578395650669,42269215117471162128203851665414766,666203901988619735557320103160583678532830536953907944365816656459186695380555775596789698544397171047140393381632630,5457542365090772873685566451977722330154558983691265616791756625782944344586542672311054668804774236259807989645132798583,150108592584292369488526907022139698228443058393591187637436197853938378822693324377044970939971902072,40242826342711010456573848172534393,350923493178663382704348382329758358139,47371563053654512605829,117293223019939310667490138593108784160215018871430,571203542291130143409706142517769162334536644601537111889574425020243883098362187968236668664843251849863,1021393329427987301754968819849798556825673976815236565107156107814707918828792719339289190405329484094088,388068877769407265973050000,388071239078751689385286292,35569520371000612756117,30923261423433384296334096602241211270618519912859263999052719274399537816,25963316598693233331240442138237593,281815158925745516376199193853140671130,877118412492851883641872908759770636015395602715381948600855665312,30923261423433384296334096602241211270618519912859263556330861505370692260,246687807762291259659030568454596917869974382827766671012457634835458987093137274269964965,426754503997075399563647654,52912646604147363795867970747881913674786844041373149859436209186603758827671262540932199455539369343347083811495,2187903470640907798729420864284451142065741438195159064842197781920163589042242573290302446249,2616205586218378664821344229403257447845682817071236914056960747592812192075979439,4922357907851473454532463893168,44708509836058372098001796871321952534603534796218610698403386526005386326983687715920252837582424924851004282457796636678834,233962301564917944548577174166419577523,4721249388425685595998675973608663987377139778410688373648049900868197253034626865974601329198679514858424892324516567742,2020867018754834140044392041906635301196239141340631960009950782776268108038033348449926224577,186768216868048416360783676347496110786,246687807762291260211210744087402434806604300214562831085168371176216952086343926123961027,10073617124970952215663282481225464829576713028167165643174991152638071515056977777648529406893495011730627268,1922010519275993548615007686744275989666501,36997581370494353021875997641022150,82523071487759852999599352366719984081173438369236124546798314781719997155464191365004621779053974563524123400905,84326752191330156751732256110278205624675686966021526840194571668268313743733347909409845729838719445804628679370,44785779060609656085343989492357835,676029001627728715772717894595630808227228526509340192966064384081265106062621766981313959148754279210097738019609294,666203901988619733369769005200645376179991510792320464639148411067409390664077100880689641058677025319684390502111951,666203901988619735557320103160583678532829632438638719381688930409822408802708079164252241782216797667365719141096144,666203901988619733369769005200645376179999652423554516930714104869050028398991557420275450986051848668458894353341137,4277165383049730313777521809894009016270956177901988323498038257076945660154437782435387067837386487010113819820372892370,2060145019191591904061881326292,135891462873202792283669916178258621370404011382454804719347139046035623957583067192361475243604286165,2245670900658966839465917077375456142715169862820596418291880808916477528374352599,135891462873202791980105662452058140462453412488562448936828364553101539184860861765975684498568878808,14318200083846341834907335207573727594965736153,4549891071638355204385111628441567045143861978,5457581767096969250245453595006186031880363163273494724973093024911341865919141380578340852260734467231003190489493117659,28337225423931683936989,612000741558587687052764454432400416106989269853074719970496804526331534060566545867684100065176507308135084491643620,676071989424578163636049201656390038186930576352097104096893034414906292023045918261153673727872982726708854480018149,4179560028158991884237173529318,364891909048585995331683781792820894439,676029001627728715772717894595630808182759843432765633674493126474948631056051986385597201200234447113071066383227624,1039013190695371341334877742414335557050544412369936539283081621448212337564726957246878161642,1028112563654520711899842794948952655830715766286246299222102509514566317751740778739417639338515779132139,126832664879806071940292706329848904498669871952880479414258339355076907339207458922011372,16588313339014012692883989568588264769152196796133452086334459402746395057466979099163731460987629,24015393153007870083274670648597232,1021393329427987301754968819849798336064196775617634563515450170364779095044196495607635220737340725107441,35537307324328882912408855878769395,15482503037085149960919068105603101998356642476178151042972044301967187797891814103806,1039013190695334285151230123694926547046687230068107787685679987223181587088606657183177874175,5538208122276341453331118823552065020588115204942938844556084241609972428641496500895079844504166057374997067018723760900,82523071487759852832713137498560162007055319826994564720600431975167031359310494060908447561702009680896016358150,334986226650931677818183599426451020555,4437086614293820216304707607310,40242826352383154955397185897143055,4679299418448938098144171354330791711454613593589319179571126206730845338209831263521160231086379674389027600,460792503110071782713146457109469343274134035536444782957648452374,329669314667782341148691644515498760983,334986226591503298392764623382986365720,24015403000916268444427422236154649,34014232647260450506971616765847073281657789413167633436292456676602256156,2020866521188749297342111376186447028864433864003709760165384644220028043431708781891159169821,36348603708481443163462066356263711,22124647882016342932517726162787234240634723105,16554942617639601334537350928079550533883797315915243841226647718917136474990243929823292600458020,5716005690453829319751669583890992020991286682318737621145256043420457,334986145461851585454241032296264899370,343615579333458902830439810956124035883,1633829685685137642735773277600649367222709966991680768679285587281549601121154076109231463213,2201206739275490196288098216574735443438551550008879406668414664167365319791319859,233962301564917945138836955728106527540,1269252068551100783196012873197446002658504953189997365,99641144941346393351976879833341968007327471194589858247383872,204715715834672573900997509266607872833,84776730046938696971980846140639459486599932549958,2020866521188689999126778228030812199104569877812692865002179950866345668906896589831329127255,30113569036238296945335987692284907801659778463295704759420758028547011370062725618522,24487568622627189143082147351732081937617263480,147720483716743717870109491196334783572385264783537539732639629411211794302403150608440295,225985960004830868458990729612585245673,147720483716743717870109491200151359507214982104836634636159628211989778011941103342820335,147720483716743717870109491196334440284396971613456379279324407715438562117051242969668603,30174277461736435119726792151064852490331427194668803899446326373430656922446303697919]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 98766035887355127686244726267792302243276455986823793623865158432887647082785109810176982650403033775016122843794905657717614240125064933553760546433963820844670787580834081307947213589921865479791148259134654158375278085311145579852425772514108441731155678046993706288621464945018566624795332195260397296578461902693960901043586911358318864012956779499766633591885289963008036404547137734102392651787371310773400033632829983116952784468426137278605785554942561720133610294084806810904928055835299475182376037525377069959887349814361458246961783906679180633352677993812209916350564549497834106545470244282083252829426948199053539766777260871038249959746729190296546446346633310979848192782801885584458933369106670838372515237940928836696678475322984161633841403756171335227265678084822876766239135055811784398300298377039246458073979192940520847088864309398861178030895572084114186365006322632315647889557558125112391198693202093465505936649439754929447354712320697665190389573754679134883414269878014531800385856880249236850038193233449270714789276413894439833128790453903182493744299578991997440386335843682161175934435997613492896860453035837142066934259763472136242925802693605441981969191073098225153213990659247381146176681379551751479371903619581136496887437524978447301197288242656408600244951852215276199832193617989222724340743925643037301655678017961280919376232428835077153397619822096488191460078362497859165980881086951159327965385419506837310749737045167097419269392436747523539417280430268655786841596962301230970388516092046022344956118973431684833109901610894838421506389908735720951370892728829781855135892623082817744261410415647260718711553090970526016280020958320393173318096643841004513694964314323236056842878368545584591044480126824662653011335104252553437703888638846868334386341655119221000869334734885550942845701346345543066240245099596265798216451181916806198472898503709901564109955348797940666050731486732718480947743590492420750048969665901611665478358915891050262458466990131104416075302053051036789222249764518918461890967866181858760092549153941479679444974955960554281532763362749331816324325130669554390416152051482687056064621076269683093884034440779332509199069433366751131014984051265877782125859685182450830371604109422388304221649503415210291239521380397961148878644399351493785485761191933020581425225105172671112105967904381718371807983918217828489183120154575170975743074059998961667269742233025316300473147074797735704166110844576180626651157074509152720456625882342770181171822347530900346621252679088573543971953695760149224408825902637865686078110931901615821255374569071033881917432806947277382852910183476113764310942926957768729692493572569190587384867467636456063124829209180191186275729967347957024549744778920209631885329266119107655838939794399736502271890525512927820559550201611601188432993655384984153426908108633591763736917571451940800649604628896116446595984249707054562190278090901429165680332981839505779509924764401086597766264949977684953512976380405860927321252081177772079126936436810416376386695944455314757470714757773605002462194556331272146216659791539751740256587888817986084095670300311715798449012503097186907123941200588142025238039200600456339470445829433132363994086496753253842817811844891118421883725060693351959341149775172968720506250742383855161436201248875221161258518738349045170707064826653017455917803980524280891482349641224094463561679012285785422093580354579283375841728866780072786928270432316260702860699711503993617)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5659424725803378146284036392027425885181478891323732144207799698108415482795346937395536611981045434621785166061915708475,16714607192427304960334382330846271,353595011656118440685056017081438379072,329669233478722805689761647648499473475,460792503110071782713146457109469343165190474014689424246736952390,69726994908579253976454652440197093678638985268400407427931873058388791413813367284443176897576279111,69726994908579253976454652440197093678638985268379447667397008167721770661654627174255518537851444296,69726994908579253976454652440197093678638985268400407427931873058388791413813367579753231457408097353,8511596058176178463922687065453746786943235506396534109854964972947820798984425549496991206186058,8511596058176178463922687065453746786943235506393975545336548184390519069213383467059081623215179,45397310339271097166236208827633092432752617906262814943329080006475632121778199517487715337677588742184995232846,5541663859774303853300318460404430228607497303010597527261850586727982436741233116763387042570028789178408015,8511596058176178463922687065453746786943235506396534109854964972866770395986921319716071554522193,69726994908579253976454652440197093678638985268379447667397002721209733384695199401489347925499812946,69726994908579253976454652440197093678638985268379447667397002726527132214996037362274119440876543059,8511596058176178463922687065453746786943235506396534109854964972866691160568195518293918473100372,69726994908579253976454652440197093678638985268379447667397002722539285928744334643969064736963796053,69726994908579253976454652440197093678638985268379447667396991834168158456608379604072759708870614102,8511596058176178463922687065453746786943235506393975545336548184390499257334985425048125191593047,69726994908579253976454652440197093678638985268379447667397008167721770661654625846053916432939457624,69726994908579253976454652440197093678638985268379447667397002723203899926636792580420968266835532889,69726994908579253976454652440197093678638985268400407427931873057724096286282493413107975474324282458,8511596058176178463922687065453746786943235506396534109854964972704431883738982154902343147166811,69726994908579253976454652440197093678638985268379447667397008167057156663759750057962783644986743900,69726994908579253976454652440197093678638985268400407427931873057724096286282493413107975476740201565,69726994908579253976454652440197093678638985268400407427931873058388791413813365956241574792664292446,571203542291081248575116512790094591415410567318711623714947818469032030324544173991772638654743963606111,69726994908579253976454652440197093678638985268400407427931873056394949420135992146885864203049081952,69726994908579253976454652440197093678638985268400407427931873056394868290497577540204168414043937889,297767274722768139061941833841035877474,2020866521188749297341559195958147230141972480144523537380605710623703214166068764304457440355,25962752060549764136460023461878889,40242826342709977006577748664556656,184171330031448275549305191555588928492453888793763,15482503037085149960917418985361597478381978842866273418375691826602226454526395784427,1021393329428019898806802863568986819903024508452142430974138360658187056900348384264210839551818814561516,353589251451745057640261645543064509677,199442100303361528654269198925860518447830110559071575341779647042097761693957303612579054,74375036238680581607128998409064580190187468383633334783082087067065620359301902457272790757415165167,1629755613732468670563236386232058736632264644635499652811067836536484383024356014237635681520,74375036238680581607128998409064580190187468383633334783082087067065620359312783527681223750242639089,13350957987696383349254035568170651224671774380936433489327555543168621096695635933245911425195250,40242826352383154432911458860178675,609280296867271324525600754967057040918015740998724278543008457253401562226918851983841762233545931201780,895967623866030263476953626273097258948852894255291644643544203443727268679952174367129273945613714693365,895967623866030263476953626273097258881448089065070526215012356391177904517891111950427199774773599116534,609280296867271324525600754967057040918015740998724278543008278825645951519526571992101700146293830163704,609280296867271324525600754967057040918015740998724278543008457269737776242246612769792164683634253602041,895967623866030263476953626301140655682335170336615618658182020764840254641382610968920359482146573884666,109371047835208772397089059374785312577050457091722688729098750042488687978490290318025263318256688379,16588313339014012692883991998542253470202272091370483918855732370348839450345016388413105209711868,34888101789465955160890588653886718,609280296867271324525600754967057040918015740998724278543008457253401562226918845938917516259619825097983,609280296867271324525600754967057040918015740998724278543008412651911165165672562867480970962895739395328,4991224191936686690513721384690131279200384950261549289845283580853027833947046056272181057749957805269425409,10293792992105732025357941419711695022543418819094424663082748699025209692914779491461278636508854860675915010,3774812185477708043986095776640772859939446742285489872550071757872387,67344752702306895531310799454690775813747916251685894186222492774578187239497235600747005464897229759167514909956,63737391292925448991947720531286504491478234166072285930159991291665259925081512210162068089248160928689528347909,371897321587053242903252129351187152850780232108074135033604271415978029911614659885671813523396540001772769068031240,676050796176311212564833840765632937083510156853386089423350127128700192112390441602626913051861572973311496714034442,9119521700718815431785053825861221791907985024658520392626531045278677730414140506718972632468869070538775821,506851563561863459750542385569008290795428885751933686323007823119,287039593912251325518785545292288336910927379219355383556679742331804574248089641501805341867018986550919475512244711740789595408,895967623866030263476953626273097258948852894255291641650388850190038092198805636964181649690263866678546,34401432955731096933360189470579987,233962301564951795799655930492403621140,629437999546871562420617735492173039421110550473836124357108359162075688824111779630411251624959937715480,3495992240590191189818653908249,3774812185477708043986095776640772859209240359501558646869952085269788,124681802908689856171260842266821085933812363222313887231488207084843743551858437343232077716560911651,37159741609703309695206128017841446,3327632183596958033408635062529264670069068398369531424641520971223928307131194695,5013591342087140797188072059755354379511313436654336962936933585039836140500583524775528325019721933249748526505102777687,48253138119924078538236051499098530877194903396069909781784295856812844324190392998056146775715062009129678773673,87771946927976529643910604404795760949519594764006863724821091075972969100415783236440711026740141486,5890275649404794743437018005261051132470080980965565158909215802833599160667772582770525729457405028531805615,5457542375011090139757439173226868338801219054255194784435398677013081742196992940937254640266686738935368633548967878065,1039013190695334285151561569325330240644784944602252235737384604414392329729617141040253345202,87771946927976529643910574550160011031582866650096542987530817333328200298289757402000972510063074748,10073764949217628062728055086278738901784797131271456612735694982244601185930800930636120694513743707915787756,10714348990231510003353865622870407088015561043407687972210894160513964834428052534212741879143926,4600125158752581692246546568744492746286482053329749404221339169565123228656345135389752705173900914391016143349476335096,528258189960241230441500193594320713869482642882280653764505476605,126832664879801548479835496328082206542905170680760511843333667443526324721345154085133822,379787896278458810201233858486372679459405531687474822158140251158248463924653276347037292436964957170431964022503098420415274495]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 222103554765174224353808365541214272047247445798393960825820886597886364338465038434407997575879523943119344124846452354287791728867708392501787029692474389542925961066610787118682728177029648892751680689743335503387907757420999867194192817844053114193163976970062532776951093744550979078408862282592173051154010608055143751174518240320634463846856939418220739349967938314657555616542284139794796293177661887703965248246892139996814900350450674604757318549430841851577935533673145757397047714239984149560167271321531821600250190781990005850901113716226368004493465287543438896240916938688895115072036433888746839597483640131858247784770564555723618516237802982346935578864194061423455606376453440835961309675250188085447233859318551051157422886426207540612238424458866644202424248443106502097978835129056842081090539356705536757619135487775915895782467104397697441412764888070570472344695136001279588021302845238703670169506117641988081812721788793687262375952105138676085781694331131962872707512150068632643443913205797423039024450440698218012784274330062666355723558322881866523927734309443737402572275418169951344699529359232200397912492152338183380057028441241137280955668822521700565224324203532661295082107232051982331208957775526608596507041846280979452043970863178590012914807267184738661060872134848079137777803720590764694302936698257545184759394144825363698556441321614509089676713330012376653386545789292726814218957393304897456502564689179904691247756504817280271879624712295238010471764317945183184565975382494486846069383151675077158568149074843397518473709933140358427109066742745146189472886823057698239248856418099319472558502840788143602991085854143882216022203375484331317086900492765730869023443530698446065054014022152965989612998092076223875775588943319421309707380719086741656475012163425760964702334663112295849956045909562608763477297934819421727304499548961685246007376714514792573316827371094159121710723744957724311402665474349144798981386391140196735328674495387240280410832838283286601085485421678714826324527560371046734747111042521815750820950908522953644086873041580181298350555268646283310353343371643165135556789244804225209287682510770969682049418946453855602059623227053738616332026813218359666548650221916972242746374209977910178542189714070483846552317387329197931643086204285251060888953532093493581253783800501704005799391343527785120062902431057160872849384757535564560707343432422631355778490698557423464828568472039315845276378219074687407078480395019949769151685262544598541381452052205887178135223425058866418270268452634997423538032491773845246023789513172093580831536762357075128396833780229092674589922409036153519674719755858252823195270734972156570385215275780235362024638533400628647481177066835757764914770239582827045683303388664502434024052364557431724971780167646666846823851248137191910350006279475354258711331016717151068426646390432454670621379751065268826285977729073471442134286627609995862818600481347162132427766064264121492779787170719522443024964154354748103147350322546615175889805287225042581519488070125218033900084444481644161041066079271273100105830348100561484375014134641893219032760320253)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [898207368608208070174309494388677166455321660164549844877574088650058083937783901038498228673417417170439,42269215117471162128214846781693449,8544987156874335663865235846094810809474061600881784018106104484207870024858666064600011360017932,70000534789114557758384012050987834284572273616638411425635644220036605445555388802279995569776729613,8511596058176178463940783223950581751917873537033917252432507957388998381267456246331749200666126,7339769015549221263611783546904564832346209386546853303046038806690071411182309755827783209141505835875278351,8511596062155614295119550200032678194795676815440811977645553567866566165904239069632180902796817,70000534789114557758384012050877406343023825463294987705623654558058930347325977892771618031300353554,70000534789118537194215190817963821998163747616384845526506505337756741692421047811962904978061893139,1039013191181105260634710717765906398537737777369520293553612454779284790897413572006707830292,126832664879801548480105141874707179494836416663017397493264424613539648293916633326525974,1039013191181105260634710717780717144757161825991621672668197865196081305340361127871471787543,7780120749819315026440599791272134198937425622094876819732712503146198180378776252183032590891695482136010264,16554938541577748509902753100569941301629576504928659427097399542839219267968455462360288952688153,1039013190695334285149021389627594855076980806126528508275406090809132690772589808289264541210,1039013191181105260634710717769197005599110052206156463889667888851335321885234548621006970395,8544987156874335663865235846094792705709932370472046803626106891357521924318952240475706740547100,1039013191181105269681299391154801115526833398289521412769103648611251937004155322046640922141,8511596062155614295119550200059638140859906929565857534521798877730620070070760821707323010555422,159656241390578597281838619074114851230811594450818199618546448407037626665904404177198733,159656241390578597281838619074114851230811594450818199618546448407040578469235162622303947,159656241390578597281838619074114851230811594450818199618546478122438257614488404635000607,5890275649404794723065165239949176465808866080186824378482448672927158364763881595946723133119584492585066495]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 27696198017495224361879907720351372790859232555507482650445749993700242408891011362711160665583928529052412166535492140790705140494740384506504696692865327825022828645387898289633872050048594358125646180287468169682379513136128794388473654858857771291122396385957465844434150445064384127745666846632821647910462660841335408355060648010234080049519536035873372391072840086158041128426088040514793809375527469232743949218183029221622317711557914988196207835777410084795831935545384549240346430637053480089856927125682983714311893010707004239327345635318624208942325621759100743452441904921712767100133929957492509169955669851588832905854147371131761683650250093344554452728303910896372633329238636299362133227526594427641285302631498676000454081750689949512124812369831717032651079032114334420835296102451103694224876768984103827420852100642967183287936947114899440116590030733669850047349394567434782097011502368096033040907433345636352573812194403841848172506552723505767886079952734310817993191914621642282340731251826299812461530245348856012716488500316441537237869945232965839071759274392370618154629347092480011544657064253365446628136850448574970659415831749037012530301827476978224489603419751906997034318525499478652300094195602192936221904733620987677676640739518372505798363917004750857254699848438835472913455740403303501914752956919776577983821778397160009455672588967641528062241929072696172687128364666558374296715428447407516841409585298484524881300698336841907276097384212429114535769563080671778680945798562018946784567343900434512020227380696549135084815138228504234857348589461785835150778756841329883512740798514232502236694612075934632154198165702853945634762544215468004678957688427437962950006847552696965966331322821857204528569291859290680117263336570169287640604892660174929117791555954084730185213831568679502140209676090275585818373646997489575065847735168055393177442091994503201614333640313880412301416649315259395913871676426195623310746882008566409965379646447044951226316266650964106085248406250317633907691617016372847005929978457423710428632180609911897326596995193861169621962341317243231857630231171823073989813592727984097134514593068873831628074803986097495485427613623178243891691996411641630872700025013822761860312888805190607912739199497780586381434674234457459282685010280079164784121536502425760833127923513969350681258966906338299921881872831801252491810362838051229616519733424845939008736449990700400523968732601534187181239547689126663974300558477978850742055452201334602978177236086719446379485020410688493821293317695877064229211518020280263486246407823528680515261686755777912693191515321610396877674549968036876377193380838260829836627549239425569626518568599247057564283586221719058186651474838922095385546528666684788444511519663042524616744302442227115497224230908335242774411319811664695968671723660136226148548154207342973180)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [42270492671591704640658542677893146,34401264526974473646414918148333596,1113222863857277274387823953352199925770017703205385790115543295853961006381176003995218378303325033570334,106066297377271340149598054896736849659158218935922277690449951,1021393329428019898806499299312543207894978607745758474225848744275738092405071275171643769366358423347232,40891804028902878600436230202859555,1631424597224032663705731253326396390288455329634230309,233962301564951795799655928293380366377,1021393329428019898806802863568987040664501712461959617695524495030777566637626975697695735903157416468523,13350957987696383349254035568170651223667364480630148244445829338756297250215051898439570246705223,1039013190695334285151892853159854839431743670217952631856703764481681538940143964977761460297,69726994908579253976454652440197093683575900748482767480867862077104715419584427444528429105355530314,4714346501600092891179363770443,8511596058176178463922687065453746786943235506394707232808301345030341885861961289511031858634828,144640465772334839677595632455218166530765271853320067065886889650201549603273464409478485615772278861,141359589685160321791036879114541734482735517706980248411248233740586620104474400524643215850237698126,142453215047551827753223130228100545165412102422426854629461119043791596604074088486254972438749225039,656327998529531474799446339355858052159341839578956443743604683147137737338515400545075685289191969292375211324317777,69726994908579253976454652440197093683575900748482767480867862077104715360150004718357147794056257618,69726994908579253976454652440197093683575900748482767480867862077104715330439445841669478032991166547,8511596058176178463922687065453746786943235506394707232808301345030331988386571486634338515263573,1039013190695334285146812385919646824578031678026697660254919597782010856771651242856108105814,8511596058176178463922687065453746786943235506394707232808301345030341885861961199434641264713815,571203542291081248575116512790094591415410567318613538006348633034660948515732744442455296000376606662744,661253249304080784700981219368376003884976806987764624577098219849608312954502377562829662421986100271051987451224153,69726994908579253976543597048325468428274253170932978620443279843281227584469152712524063187954409562,571203542291081248575116512790094591415410567318687103786293964247296967381854704880568504691400569364571,1193853674575678223481093190195420997332515689011336587543345356418306262402713668650964219309895838703708,3107083407041599838929791935931833850358947284768075875776390283079812289335624560163977903846797425860364180536755855453,17756431249283260394193764744920321599459559373767702981665858317566228835131647941506265876897886,69726994908579253976454652440197093683575900748482767480867862077104715330443073209334055888627015776,281816538684205373991343146058984628321,70000534789118537194215190817963902889522883890078341444094761448871025721973722511935813293835395174,1039013190695334285149021335720865557234270865129738087696603547574705732616513484988832915563,126832664879801548480105132000072456155638264870692244669295272799041267605892750207197292,676059213352927873983289482881944414871424263771043870063409925772612801173252531433722590235567223228488404349067373,1039013191181105260634710717765905996484467640121846525524553187841369850153967388894309752947,1021393329427987301754968819848893710272624346740448745813351695362325082697975050815068851882555116462197,24345959509687686603304345572004457817242198060864992311252876777159470999378304540876,9927211736424155470519346723901151351613647782739573237443010681216133593357948311369935358889878307146408144,77713256278239042381995461341038360016699459221645962566741586908851093351472103388865203558334719000372022714577,330042799737249488999391452,1112348475743509204651051181367848557821867615949172811214063022212441306932858768255336161781,2387030105122709719901128139254,153390069434122002024026220090993458310853601185843235383384464905198912514846513898876780159860580859,40292031039427079053821,611520041609449128736158338067089591713293044155380724458758968708498869606472914526815637723571931947519]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 104180830422027807167747319328425322912220049067810364167560816241625198728732975809474844312539058351496981833679920244592627555786064843261386573464557883336726582082014568891950249439187065655861810839663557199052882297367932584105016537270307777049893477524873944576243937475509169974386342815726976335630824958246510963956610828264290264022024388924483547564787493480518258762659606851598753942969319692992814991100219895990628547958047738095036943681625257436431609167293622627419339238779548285538387329294039460573424486406888441531013529075612412521742212975944911291507645031322917821743293127754755610334144255193595608608521308359168117544308609004997248788356187694930223575034025980055949452339887231991538537342338761738107241480597033389367058925100216941315236092382032103251399691678104806687732397237542991612263692491528954862020925314519189181890233533412539268955763190353580105547498095700173234394596972810775291631788878670884575038255121015710830883587593987123738576338249346747238527290120609587712821237976599902874952441011625983377992181611364094907733875926570014179544722986015252050238479980686840813613687014312740341936013239271258613137408815102080107716968954407171840920697798694934485460679153606273836718622687928769289385066908400756022971934001066849395312538685220198212041751787654959508008474072447597492454392961669417961804809982992429732271959962502856628341005013699983093347838533395362432878840953156521315341946148945157112918684068988928809860867019487902930548032886687605063310206681847356013950556505294368514445347264833158197717783952899584785954712534089999406698648089686550816944745939230498229302352459579624206667602472237802729722921903417274165947210756747418536431988060162216865743625020211339366512409553214379965461839142903753377905219581153737367710651775070408293779749930498686587210269945445977464018044286122104938174519939489844613367309933357773806352454448856291439511757777435453982159731864904836018984737198723399002491053239060524666097543506265108137523433287803754514660096379492010787893619820731937990342841879063275813393812889127504262244378638496250115557510143145957926522780417191534359003641091679812487285006304329114956813593054305777910729487547832069259257887136870855453225176432911586195688093525381188058143173748809253880929673708301231904898000467712058550578039684596932607028260888695666816669548477743226094316695326959463721499421024246947664162637105352631923092397667590648288668621355549571157603923695550326346236294898738408101435257245826576357107317644488241131358342493948960878628112596540146854471210493498333490453934391312316925940724774097823920069495295502367722137947156794550680678279692377803043461795211967064980463373654690015052920931245480236586193184697476216932519137355893265119473764212455267452193000803332912512727687663999979149324153031401772086212488142548290012246929934481502368138569236634784910871745950694806782831278027523695774871611773680399442717590320219878393390289187767165)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [13470597561005256418572585732651558204579488347,1039013190695334285150457020264299335299932365588119159067306287204341166913117768315507417762,1677026496120563267219174400007322886513316,571203542291081248575116512790096027059533831369564577324489580815209695448344106608024199043858366046890,571203542291081248577241462534534759994944400849556959629828572860582873948584429811166184528369906983595,571203542291081248577241462534534207814780282558154793096937518376191658344361112187774577006143101575852,69726994908579253976454652440197268928165750899605050942930857033106652246682914984638810875861508781,571203542291081248575116512790096027059533831369564577324489402387454084740951826616284136956606265008814,571203542291081248575116512790096027059533831369564577324489580831545909463671867393974601493946688447151,571203542291081248575116512790096027059533831369564577324489536213719298387097817491663407773208174240432,1039013190695334285146812453324454224608704124933343659258998949764617954045005454214573433521,4679299418448537588327354472776466653671701146579473140047854437576200284082318181491203531477890296956691122,4697656369089957537027538435167205762674042538833568446501033180513957472836298828344038161111472888856289971,69726994908579253976454652440197268928165750899605050942930857033106652246693796055047243868688982708,371894766299308827985807022715970293209121206684762759118933295719252324382619419677549420465278740093028329941213877,571203542291081248577241692266040800681750059055552087542828067418163869986721071683738899805552402080438,63734730825569187176483507592830298557198003192121168877167453998269306992284793909551989904845066327668520231607,69726994908579253976662170863569382539145601532452108781319962551914379485918480435934257532058575544,8511596058176178463948018572906564852704183970641323282804690470625822000200927949310560160555705,4679299418448537588327354472776454892875043367474082103359983181351504299291962243201130850684338569140609722,287039593740768867798069826375398603573532943017769191971129743073226466889101885601369346233459749247580049911746030531044811452,571203542291081248575116512790096027059533831369564577324489580815209695448344100563099953069932259943101,4599946617810593878524165605810966207303675055459012799660853170602655350348821088395731573612922876655739174463863890622,571203542291081248577241462534534759994944400849532439701174718638849140396150024864228284702414969348799,8511596058176178463948018572906556624578280661552597211714525586897325528571392002770375909941952,15482503037085149960971724251437380591705601490019986259151303729836229663765641142984,2024940593141358971299314849775249974144591898575540528801424553557590810675714723696443761356,44375954377105652025511429317146511145580380183296145854755541950529464727333138243540591923103269865499277070700525400466140,135891462873202791980105648878586471631957636441287921551653274874667956402214453794002830052680639202,16588313339014498463859475147798533832626935012602556261489201663598724650078044127018968145830633,16588313339014012692883990341583863837821072631472570704174172590389062015825182898447448316945131,319361033473923176858074246753327325160135417792903123209093252196902400795374,612026143468577324452885325062946389332296678525769351575019055812085272212150861518898388495457083427254812505383663,40323955981118827727593615576736515,16588313339014012692883987249520612407521434910287372000116273860839627149295954843263455513912068,135891462873202791980105654309101353169870522436151746178809765677678931192984047765642090113128309514,74707121772288809723925455740508445715999736885391794226408033825291426754102082839157311056538843670484864836376,80122604105281717885177375318374215471668810031276708063125769803904970460676032423684522897377671852494113841953,69726994908579253976454652440197093683575900748482767480867862077104715330439445841579386248966021922,16588313339014012692883987249358847786786278903877277696323028967396641741571879823477141500175182,1113222863857277271901025475628759012460828014931723674797609990535042318685346192892847250032530565473117,5215546328604502247184361205543582579619459673518538022608448639286606308477294485235073105124671334187760089251985859462,16588313339014012692883990341718689902845770479958017871834765388215504394717493722694153628918669,135895668113981023164810243874616942105100065929411844440736673752498947007229798893492312705679336356,135891462873202791980105632594992396157032845722864461756819192045933813965089528773753050062544544681,74708901536176257645166543471922093547052797977628780656443731140484247941496078862936967251232631845992764908528,38984501156484762800057891449380776998416070988082661881075375901805487093,82523071487759852999599352367145039255746576177411731680139783001310107929220568351063207162678309698602222593023]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1405929322009859762847349337976369465015783459539674724876127696195503380248628505158121067439297542065737178152460341893159450721659719269696724411423142778121122670508424801496727288541015000173110022684995402675750438878783871157739520190308163652483344618521455908624844741136596341370357836798557090348897599971400085424194589811916046366157788893595697140073252299392264857861424036021145250926034037257436954795918776242188498346370153724849707271704503879187477883793058424522603335530364861585764898553497786534699346542994077816495097494579422205745462109015230495267184708572154058006804769558879332070907895104961304325274798328119113593108634012671910781795055792453036770157111859978893978677876185879881029717728966239555121976694463536171502619642724272160487129239257147561448686188993583894546271393866848798689972897736896396305408489739445504761579603306196875744070094539673856358791526519425361623972980591201902323276250665249128141188345222780535042469838343286843872711582558783326940711102480679824626900381204141314949743041212833217017636906700479512544376996570272524267425882843282594887151236047788082791803371185850743674806123001031428550080440721753886515980925723217819130870572244093041192505725981327979910027552388181622686469421474763383314858502461462259310514361678371319682012322282782146406445297598157055544228676011150426434200605101450733132432457776325080001886875840295569858297629631320049858566155252745060294101638535272398360650193640576789185012255705803376783548212735372702443512461634800773213987687607590994040396410819680028923736795212515281262350334002186817527527379719309240308782749987748488359060940808009857826940762725996774243153574842093969590114843751926439540787308963951497909874384389555955273659493201758655047468771529849848122559636334940178819021141318531086050820574652844223069847548608946011202883950960395775151130760916251550324326725304665080134486548337019079371101952205875041672798520106251685788604939944524934964728922350001169226319353867480983433708320263477490208654159902457423056314516499840022295429930108425096728531873647758661058050687485870243165069559764715654886754090704657255045143932508995396818980339948905294054458242786887087355433317741080741266930341514180084666643659380678070258197653142817016061338214219086113681814536319418734503404041545750947819576639031900319868931756855267684857819297429001350475852032170071843241816869516183937016552313576602979833491732911523928875084723058105209826747285906430711448050578884610736133900717564844498881324638703809587981090678516789467092297214478814192837142095683473817810294881808417780862951150272598495484669546200080694764545000685139648433149360961489031395859543589625927772728028102623129252271853887122604969195597557521605350863611863593336276344221941158756237053118289997832911315554409933835623246649336597033470014664584279122324184246659872438832196481947154423392752970810501251815265179983178432)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [16588313339014012692883989458160323220503298802806572624488933044706434612137701790380398525654114,247185130998701046301185894748558019006649207732346254155596958129200132653593501198558308,1039013191181105260634710717775781032819709272612725650611048898971783728294208833979634787496,16588313339014012692883991777147095742132437117793260931203842194794705221547074228473201904690569,16588313339014012692883987249358847786786278903877277696323028967396641727063589072201907196503492,9762243332517601663287093084838463490584761223904911161799951672165403672126007468020523920202153344410691035,1113222863857309871439354432779659315442874587271803623307115520004768927136656165688317377929502290716133,612000741558605607471358942246973290512398634324560391347237602089862810353453107993791657251252741336031800718370297,15219946644127665442325164367445457104325407158880630798603213537415408412172013336019444053419515,1113222863857277274387823953352199925675646371338457302395202036949108929135869410238878576354644805658111]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1731579104812718060448343893422039494790975514583720538493483773578927039129677352415133923417064560894221397715783333713754493237572496486805339248784356856704660348961084181828256809160081716232058702939182259219854056179137867675239505471405551701842764960923271046716889752325324756577148287015078600128364471319621469345935432934960628791187200903470470246992433988421466828636192205115345592497267335268261330948679660603626175730608385681287284021775484631405148583350149752302285133695846020513227187429537124073858033191202898646761452753311687092400036094856516047188131123472712210412434004118309157813631155568940408367111824221740754046244344860730199642954652114979147864936113871737189231484692154066937285639808833164399519499287700457391636342401713148814427579662012948757253834071315955604557497552648627195203681312258537929477448456362162739637573314591536821409174412990397377402941861833946335905592954418629720678197590187381299362999997051953090175242031255086399973080975264794497839658699528863146665548876655056243800493464007897481858429348512409346073138198473754949868881593519827465031134164872400478339153376430195451029514646575170181114817372301618696352881768835668430196733910649293152732765076185084594936728917292771672686771224001056396185557218182681499070761032487521808694233004990484626757733725999527815216548958659253855384038883378562969124704469905718681123201621496733075878146148275237955740852152871127511459717360742045250942639209587097836241799938235231390324015846204694738334473063466839492478218097737846533591170384273194906761391457319373568332442859718952005456529844211378119266827863481569301691233339472824129346158054939077772437371592920716469337324659370755945857371439250057357104292632193754651323301470635165544132350672281917281936227226643083213725921918280428829800675407728611539115255413020143717380042184968825945214477623438322396627508036250620883916260112219502511047219218388060183083496632428572868897564981753161430931375517335304583247210128026231048892032666499418361905435534059618263072775751743504099609762933316362386183335178555137577932860786672121615574238901747496607469123972899987947396217150071558340827059710228830134932712047917903368029322963726097019229151547926979749114465906857130538405076527562093811908682152017028908582616107529526447252853366455503723531433379627617246462126183007419902143454991155549653116768113294139614427409327688473265932014657688412514577441162595987187301570749719177877224993079600055515810837021392968726837332785596440187976850720880337373801126163060678009907271996395043666143214924399005518200304076911924075036410575414396063144331053022349992224345673153441000247326542230116285569839222886376040003180013898773485606681219317491518014722450809582511378163566308)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [69726994908579253976454652440197093683575900748482767480867862077104715330439443775508021196477277792,4679299418448537588327354472776466653671701146579473140047854437576200284082318181491203531477905692803835545,8511596058176178463940783223950576811788394742558237862801988829527458306229904250864283615864736,247185130998701046301185894747955319088492973206598724370047881713459517320834488004093885,314022468287942000013981866925571470699778237131383475225704364183590709612034659378080237103633818122607135020918730,16588313339014012692883990341691725016048920366329786779121624358640175369081598424925479989520356,612000741558587687052764454432897010649861102854616617524462579987621682467424956169300770873273669040120189006489584,16588313339014012692883987470457380281937422416202047686993219256026719627472644683677644519221239,74707121772288535850296936124827060535788785404844438684571654226601306458796860920676970656261715841882790143999]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 21370229778505060031298980560730006191334668060412678199904577315181173567836091877593106704448925199055314498195036399276224275839200034658042052381128847106546807935107511900113640741443884936721614842971757600752235214311843882526371624065102940017737151874641376396027781108883954590409612531138874843589369039377214194804399875757508336928731063825472839112431611351266891565132749243705803827112117337394854404800346010564468062060177407832118472687632157753294035415471734635039357956067795602825609483725321787125312966109336636153733520312807058791490893842418757745880376416368457180212105552938330057227290495715048337495314756030589916414856346162319811478130982314963331088639527963310262272701308169875445166938134438466561589438543650859744918699157703872202210802792010166845601137312217536379877816295974461786023391625520551338051416057399448165877043691762716357873215143841120229221585584143665761868170561395421598888908306428647697850304882408280019611963412022403604817178307892872538666448267631779386623819289128101351598427637793955800146079934187835719228409628488115111918544725548958112414973820688291034655286851562317366985208331741638377928147552523339965290537438567220505827644354454700978216391705295621370313640089297642428673028225800767877635432182638991458458514832309992326506184422464235555249704460861597180249199406658247056662676381171918027916057379162157445840230347953516154806466072239527337128696142870662644429681439869770683726376996803113446557876544519182693571543436284028305018253270185737813052499913929143796266899405884964560451766728798643377635504447791469820667979150929470933603154656264462744118388118784680386742809304972447799112547230774635240337519418602157595726493196010370890912080482038477547004647892182744923304670801136356232049683698405416237037301378402496853763259959921272787811105508015005148504286307000857080933736915416525631479840617877124170003608978353506922333950021676024713710524524328251275934463314846692949021996758722835720079913652352718880379408549418835950465875569787173621714942710421396743648142482118858572816269428135150589879196662378394386141192744301299870156839907399720515588657260851648392561792615383738989241844699006357747712555325686813696297952507410356744600833986378465515277033308727896397938918910937719155413082840552463699240467910448276004600902644345464060749490579859934918080536095350047527942698646504025749168326369471399976117289673434094292379177598594413199355719220223761964479282593790583426258906975644178880683517432185173414727803167524700025698537848699480305141711112094151984298324359572149833490711184543655177049362696569274221217933962089206171252519429641234638898480697227264090878963050987276230775413058634546731434633460785406482044746526886716)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [30173966186364873816062731292475014537169418578021410875008314006376183854993930037676,571203542291081248575116512790096027059533831369564577324489536213719298305968179077056726084016238864814,1043089252548136677717924405430805537818759680826132752937620489756843347846099735044677544369,1111029324920200450224097408899533697580266013786349331885999773668332993119888274817739181132311221611007]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 12989743062217662045143910165155740418278491344766278478519171339883993846698251860121274036719788500964331450093402258660705489310777588372645497672661135754702003900904715060440530431090775560280171580727989871028928980397655473215429902862424942278428635040340099758976538971832521455151136672829698312884826826870384225919190687326936483751259202059895423825208343451862164849356260593285131731166043070468279279331231028604802577011189698294873407904775462801601968479601815217778405770164660098900786153152262899922434739321613905753640877587519856548062073520964865993985849291582278206364767059848440230164302353436882747333484075163528015825067286047420887752010162205004462694652229761703334019185336338585177275783542160158274878307943542948291016871674729100735659754091634061842006260990534514580262459583730096975540634746485399627882321280118396797638870923369825197856426620180321994450315935842360156953317240157864855114251293544949726192081130558243418037581161277644852092869293120159564584046257471907320800310544548400659414481507217976161623556144547398732753274228976371967137269012352624827337333108505223489625500682830915022345204892148551213900092693989574526735487282451434979426253447051866921484697718973270666486169951430747775732037720758340623914815120360555728645173410923063166643508483791575572828368882931486357906221853929481138587894669745012277227300663477340000115331963987864570833444441761240323640491606366411277493202811487601832546385583024868759634753771141681974441909199600169763596413794974968853850978641411155207753657859509710295175644572498490425287423278192947409517390396178074817355318995027891776112692638622518972449680918657285725711518195089534361238214629018599023320126208799948454694271015204436139857490629761168888176154003209243555937643058937864345320634159525221907520646146731470421860616773309888576272596235562520572643358355618175562277414497943471337249745543649692359287118065666911534875511059895136923731273484654771387716804334333765809023043218240333905722864175815918587593834056860489830473837639970735986626234926790246727950186669033887351325103957776999237576975123790420843205432314367783592082556693676231634454465462422640480728614202866353909611637232070523373348683156027234282352276886234073188465032253993961888548218141719550015790231940390525187990816850032210725131163136060254082225301305613950795966881691139044133774318519543054107276880931657160991460168082006453353076477014724563027212826371695603684913065918871749295478459993809247396484016767566790689529229390395681494264274481917550885953981397401744532534450095287312205789702066196786425675083604776154599341210181275440538936256050326406920579663837566454162539771331349541471531524314913)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [69726994941178792973500746027045773295615630969765173839516715031194180924886188625950366295895681554,126832664879801548480105125414438542648586951808178101166358317442745596206009814836423296,15482503037085149960917418985361558565170044869582320157511824334461466828283282828051,8511596061658291058709763447247108719046756524569389398948043232678118447823239922618918265531164,1039013190695334285146812385919649637013878210679752339382165098793148086358595277528087243556,1256566527356656741376701729692189739224865281733332729804341279658108982869852551145444063379040562686757,126832664879801548480320804987775747808850655216101231341651872446737227252880692008299307,126832664939099763261073052749469236763206105992119810712833697070367628412570471411854129,15482503037085149960917418985361558565170044869582320157511824333428359088163000527789,15482503037085149960917420190638714403829074194052455343190413378150572047448561265632,69726994908579253976454656963657146448300519352281623073869223938912733022997793727376234981634452461,126832664879801548479835496328081887765873007571618366730580293501411929916937187901942776,1707332778124567848005324698906175564463384400837429887369586488403651713630802715212276084456586961022818837505710292485426930408894855615982591]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 354377082069575090077418863218209314224317230986440146337394264403744174851874026787723603338866899105423643920178316734998247777787729876517903263914852649413838805692391489064303640485928200289284157544844950874712679599827802367877466085433903030045476676639021240593713487475347997092211675898420285045829024753019827006652412110950776139506170550081676079080451029152232337941662214848891717117367195306230236459139433341450543196093078668438110614593439502187684316730049264086451376896962816156701848542402240105000128517868703115505046121564803982820523015605804619441983314298447475787042181393094273099825037379763812264845145897106034253481212018122063252470491123872531416833530183223511324620866221455505260546162413462535677928769322192257101760085427922755198250815089364596341461087415179834815579930845426210758959210991044568436590172759296777945138320945686986355671664352551617865815048954916949640111871663891729567481338253148028098231453407210453766504795831437007271117784073227693740717237884829621810940411287850868678708757259454112304981621742843168161591051805777206719473304230043233564467364402666497863071190376877824176882634567079422254455165485842692523186014611767584732052488032467204404232491058720094836704179428725232079687784926311655626924710009764536773420761538425427993737197567855458096538782813819624193029592956111749069060968876565684301642057264460610262236344232538373638305460784438287986237669551502819901519691208870791460546777448615591692554703614664314183496571030708187382606772157105712663570999130284184645743269309700155767675629487313615522022106199327494908716467245839740008573752365766216082478253880091246235832940012550148279716660460681015502225822096258034988513828424654951292055205124878872162529347905560804607098503944430018488636144262562925305122786348384576056716369773417222806171505259888724148306302927489693344823480765847836123359931912781978152559371314050018990429793111326065212439886973063457106160127177116499110190648799462023553398159763775268761429521259809570311747621134035122462135708627114730078154192177169642275303678618365916282334637582237099355942010429761533140089239367075022745453758059992994497308109305182372743212068867903782966229640469413141831547768647486249645194149419983490066318675108668795513673368466114806592546008646281345728161525915355520731629747240140004044481296084152196251192188316476108008047191916994173069252800424966936363274783217195948804196720059324194744815325746402125596488062933683081166195644909707618360682944557340028890028992476593403634569934873542947326509960576087873153446852236590956060031788858584526469455560460719689099705586799662135397088745092318251701751892283091459578025836426527472784002863490715473151443073346230884953462911300023392255473909639457105592838020487919794374363465864092263478712106021569562162679563987540798404944581526634522186180230959716634981025002810450563825406417492238298526255201038367884027002334683021726337871571864894355882251902103350330362217442808186826696472537254206988839468216060878713155591887970712306603448686505733954319570704660653089950625163438475132068161222387376)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1889953984019183344838552122236518379537358992868935566102517618826675400535551009]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 34 s14 11264 (Replay.Compact.unpack 34 11264 11994246331692230509188972997144404127457790147717730859086607955685872589491025596448173617976932073146565577149039992122886523841653229436493607676931097628273027882335195139665421184148)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61518081344093305591787022505542866601728888148440819557352842461677653065736 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11297
  rw [show get s15 11297 = 61518081344093305591787022505542866601728888148440819557352842461677653065736 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61518081344093305591787022505542866601728888148440819557352842461677653065736)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61518081344093305591787022505542866601728888148440819557352842461677653065736 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61518081344093305591787022505542866601728888148440819557352842461677653065736 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b48,b49,b60,b61,b62,b65,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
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
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b48 b49 b60 b61 b62 b65 b76 b77 b86 b112 b113 b120 b125 b127
